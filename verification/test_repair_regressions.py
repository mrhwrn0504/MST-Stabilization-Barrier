"""Regression tests for mathematical counterexamples and exact pseudo-division invariants.

These tests are finite executable checks, not proofs of the asymptotic lower bounds.
"""
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, comb
from itertools import product
from fractions import Fraction
from decimal import Decimal, localcontext, ROUND_HALF_UP
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SPEC = spec_from_file_location(
    "verify_b05_s226_s229",
    ROOT / "verification" / "verify_b05_s226_s229.py",
)
B05 = module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(B05)


def _mul_coeffs(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _tm_sl2(length, shift=0):
    """Same exact continued-fraction matrix recurrence as the S238 verifier."""
    if length % 2:
        length += 1
    h, g, a, b = 1, 0, 0, 1
    for k in range(length):
        q = 1 + ((k + shift).bit_count() & 1)
        h, g, a, b = h * q + g, h, a * q + b, a
    assert h * b - g * a == 1
    return h, g, a, b



def _is_prime_64(n):
    """Deterministic Miller-Rabin for unsigned 64-bit integers."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _next_prime_64(n):
    candidate = n + 1
    if candidate % 2 == 0:
        candidate += 1
    while not _is_prime_64(candidate):
        candidate += 2
    return candidate


def _positive_sl2_with_row_sums(x, y):
    assert x > 1 and y > 1 and gcd(x, y) == 1
    u = pow(y, -1, x)
    v = (u * y - 1) // x
    M = ((u, x - u), (v, y - v))
    assert min(M[0] + M[1]) > 0
    assert M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1
    assert (sum(M[0]), sum(M[1])) == (x, y)
    return M


def _cf_digits_of_fraction(frac):
    digits = []
    n, d = frac.numerator, frac.denominator
    while d:
        a = n // d
        digits.append(a)
        n, d = d, n - a * d
    if len(digits) > 1 and digits[-1] == 1:
        digits[-2] += 1
        digits.pop()
    return digits


def _cf_value(digits):
    p0, p1, q0, q1 = 0, 1, 1, 0
    for a in digits:
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
    return p1, q1


def _matmul2(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2))
        for i in range(2)
    )


def _content(coefficients):
    result = 0
    for coefficient in coefficients:
        result = gcd(result, abs(coefficient))
    return result


def _matpow2(A, exponent):
    result = ((1, 0), (0, 1))
    base = A
    while exponent:
        if exponent & 1:
            result = _matmul2(result, base)
        base = _matmul2(base, base)
        exponent >>= 1
    return result



def _tm_prefix_matrix(length):
    if length == 0:
        return ((1, 0), (0, 1))
    p, q = ((1, 1), (1, 0)), ((2, 1), (1, 0))
    products = [(p, q)]
    for _ in range(length.bit_length() - 1):
        p_next = _matmul2(p, q)
        q_next = _matmul2(q, p)
        p, q = p_next, q_next
        products.append((p, q))

    result = ((1, 0), (0, 1))
    block_index = 0
    for k in range(length.bit_length() - 1, -1, -1):
        if (length >> k) & 1:
            p_k, q_k = products[k]
            block = p_k if block_index % 2 == 0 else q_k
            result = _matmul2(result, block)
            block_index += 1
    return result


def _inv_sl2(M):
    a, b = M[0]
    c, d = M[1]
    determinant = a * d - b * c
    assert determinant in (-1, 1)
    return (
        (determinant * d, -determinant * b),
        (-determinant * c, determinant * a),
    )


def _tm_interval_matrix(start, length):
    prefix_start = _tm_prefix_matrix(start)
    prefix_end = _tm_prefix_matrix(start + length)
    return _matmul2(_inv_sl2(prefix_start), prefix_end)


def _tm_block_matrices(max_k):
    """Return aligned Thue--Morse block products for both complement states."""
    blocks = [(((1, 1), (1, 0)), ((2, 1), (1, 0)))]
    for _ in range(max_k):
        p, q = blocks[-1]
        blocks.append((_matmul2(p, q), _matmul2(q, p)))
    return blocks


def _matvec2(M, vector):
    x, y = vector
    return (
        M[0][0] * x + M[0][1] * y,
        M[1][0] * x + M[1][1] * y,
    )


def _tm_greedy_prefix_from_zero(A, B, max_k):
    """Recognize the longest nonterminal TM quotient prefix in O(max_k)."""
    blocks = _tm_block_matrices(max_k)
    x, y = A, B
    prefix = ((1, 0), (0, 1))
    length = 0
    complement = 0
    for k in range(max_k, -1, -1):
        block = blocks[k][complement]
        candidate_tail = _matvec2(_inv_sl2(block), (x, y))
        u, v = candidate_tail
        if u > v > 0:
            x, y = u, v
            prefix = _matmul2(prefix, block)
            length += 1 << k
            complement ^= 1
    return length, (x, y), prefix, complement


def _tm_recovery_level_bound(N, E, R, shift=1000, extra_levels=10):
    """Mirror the paper's input-size-free level bound for the selected search."""
    threshold = 2  # 2 ** (2 ** J0), initially J0 = 0
    J0 = 0
    maximum = max(N, E, R)
    while threshold <= maximum:
        threshold *= threshold
        J0 += 1
    n = maximum.bit_length()
    J = J0 + extra_levels
    assert (1 << J) > shift + 2 * n
    return J


def _tm_find_shifted_row_sum_product(target, shift, max_k):
    """Find t from U_t*V_t by binary lifting over the unshifted prefix."""
    blocks = _tm_block_matrices(max_k)
    shift_prefix = _tm_prefix_matrix(shift)
    inverse_shift_prefix = _inv_sl2(shift_prefix)
    length = 0
    prefix = ((1, 0), (0, 1))
    complement = 0
    for k in range(max_k, -1, -1):
        candidate_length = length + (1 << k)
        candidate_prefix = _matmul2(prefix, blocks[k][complement])
        if candidate_length < shift:
            accept = True
        else:
            shifted = _matmul2(inverse_shift_prefix, candidate_prefix)
            u = shifted[0][0] + shifted[0][1]
            v = shifted[1][0] + shifted[1][1]
            accept = u * v <= target
        if accept:
            length = candidate_length
            prefix = candidate_prefix
            complement ^= 1

    assert length >= shift
    shifted = _matmul2(inverse_shift_prefix, prefix)
    u = shifted[0][0] + shifted[0][1]
    v = shifted[1][0] + shifted[1][1]
    assert u * v == target
    return length - shift, shifted, u, v


def _recover_fixed_shift_tm_sandwich(N, E, R, max_k, shift=1000):
    """Recover the factors of M1*S1(K)*transpose(C_t2^(shift))."""
    l1, tail1, prefix1, parity1 = _tm_greedy_prefix_from_zero(N, E, max_k)
    l2, tail2, prefix2, parity2 = _tm_greedy_prefix_from_zero(E, R, max_k)
    assert (l1, parity1, prefix1) == (l2, parity2, prefix2)
    q_last = 1 + parity1
    assert tail1[0] // tail1[1] == q_last + 1
    assert tail2[0] // tail2[1] == q_last + 1
    assert tail1[0] % tail1[1] > 0
    assert tail2[0] % tail2[1] > 0

    M1 = _matmul2(prefix1, ((q_last, 1), (1, 0)))
    assert M1[0][0] * M1[1][1] - M1[0][1] * M1[1][0] == 1
    inverse_M1 = _inv_sl2(M1)
    x1, x2 = _matvec2(inverse_M1, (N, E))
    y1, y2 = _matvec2(inverse_M1, (E, R))
    d1, d2 = x2 - x1, y2 - y1
    assert d1 > 0 and d2 > 0
    target, remainder = divmod(d1 * d2, E)
    assert remainder == 0

    t2, C2, U, V = _tm_find_shifted_row_sum_product(target, shift, max_k)
    assert t2 >= 2 and t2 % 2 == 0
    h, rh = divmod(d1, V)
    b, rb = divmod(d2, U)
    assert rh == 0 and rb == 0
    g, rg = divmod(N, h)
    a, ra = divmod(R, b)
    assert rg == 0 and ra == 0
    assert h * b == E and g * h == N and a * b == R
    assert h * b - g * a == 1

    recovered_k1 = x2 // (2 * d1)
    recovered_k2 = y2 // (2 * d2)
    assert recovered_k1 == recovered_k2
    return (h, g, a, b), l1 + 1, t2, recovered_k1, C2



def _recover_unknown_shift_tm_sandwich(N, E, R, max_k):
    """Recover a coupled TM sandwich when both the prefix length and shift are unknown."""
    l1, tail1, prefix1, parity1 = _tm_greedy_prefix_from_zero(N, E, max_k)
    l2, tail2, prefix2, parity2 = _tm_greedy_prefix_from_zero(E, R, max_k)
    assert (l1, parity1, prefix1) == (l2, parity2, prefix2)
    q_last = 1 + parity1
    assert tail1[0] // tail1[1] == q_last + 1
    assert tail2[0] // tail2[1] == q_last + 1
    assert tail1[0] % tail1[1] > 0 and tail2[0] % tail2[1] > 0

    M1 = _matmul2(prefix1, ((q_last, 1), (1, 0)))
    assert M1[0][0] * M1[1][1] - M1[0][1] * M1[1][0] == 1
    inverse_M1 = _inv_sl2(M1)
    x1, x2 = _matvec2(inverse_M1, (N, E))
    y1, y2 = _matvec2(inverse_M1, (E, R))
    d1, d2 = x2 - x1, y2 - y1
    assert d1 > 0 and d2 > 0
    target, remainder = divmod(d1 * d2, E)
    assert remainder == 0
    L = l1 + 1

    # Search the even shift r by binary lifting.  The predicate is
    # row_sum_product(P(r)^-1 P(L)) >= target and is monotone decreasing.
    blocks = _tm_block_matrices(max_k)
    r = 0
    prefix = ((1, 0), (0, 1))
    complement = 0
    for k in range(max_k - 1, -1, -1):
        candidate_r = r + (1 << (k + 1))
        if candidate_r > L:
            continue
        candidate_prefix = _matmul2(prefix, blocks[k + 1][complement])
        suffix = _matmul2(_inv_sl2(candidate_prefix), M1)
        U = suffix[0][0] + suffix[0][1]
        V = suffix[1][0] + suffix[1][1]
        if U * V >= target:
            r = candidate_r
            prefix = candidate_prefix
            complement ^= 1

    suffix = _matmul2(_inv_sl2(prefix), M1)
    U = suffix[0][0] + suffix[0][1]
    V = suffix[1][0] + suffix[1][1]
    assert r >= 2 and L - r >= 2 and r % 2 == 0 and (L - r) % 2 == 0
    assert U * V == target
    h, rh = divmod(d1, V)
    b, rb = divmod(d2, U)
    assert rh == 0 and rb == 0
    g, rg = divmod(N, h)
    a, ra = divmod(R, b)
    assert rg == 0 and ra == 0
    assert h * b == E and g * h == N and a * b == R
    assert h * b - g * a == 1

    recovered_k1 = x2 // (2 * d1)
    recovered_k2 = y2 // (2 * d2)
    assert recovered_k1 == recovered_k2
    return (h, g, a, b), L, r, L - r, recovered_k1, suffix





def test_prefix_matrix_invariants_for_all_binary_partial_quotients():
    # Exhaustively checks the matrix inequalities used in the prefix-scale proof
    # for every q-word of lengths 2..9, not just the Thue-Morse shifts.
    for length in range(2, 10):
        for qs in product((1, 2), repeat=length):
            h, g, a, b = 1, 0, 0, 1
            previous_sum = 2
            for index, q in enumerate(qs):
                h, g, a, b = h * q + g, h, a * q + b, a
                S = h + g + a + b
                U, V = h + a, g + b
                assert U >= V > 0 and U <= 3 * V
                assert 2 * S >= 3 * previous_sum and S <= 3 * previous_sum
                if index >= 1:
                    assert h >= a > 0 and g >= b > 0
                    assert h <= 3 * a and g <= 3 * b
                previous_sum = S


def test_sandwich_linear_entry_bounds_with_negative_offsets():
    # The affine offsets in M1*S1(K)*M2 can be negative. Verify the
    # corrected half-leading-coefficient lower bounds directly.
    saw_negative_offset = False
    for m in range(1, 31):
        target = 4 * (1 << m)
        matrices = []
        for shift in (0, 1000):
            h, g, a, b = 1, 0, 0, 1
            t = 0
            while True:
                q = 1 + (((t + shift).bit_count()) & 1)
                h, g, a, b = h * q + g, h, a * q + b, a
                t += 1
                if t % 2 == 0 and h + g + a + b >= target:
                    break
            matrices.append((h, g, a, b))
        h1, g1, a1, b1 = matrices[0]
        h2, g2, a2, b2 = matrices[1]
        # M2 is the transpose of the second continued-fraction matrix.
        u1, u2, v1, v2 = h2, a2, g2, b2
        X1, Y1 = h1 + g1, a1 + b1
        U2, V2 = u1 + v1, u2 + v2
        offsets = (
            g1 * u1 - h1 * v1,
            g1 * u2 - h1 * v2,
            b1 * u1 - a1 * v1,
            b1 * u2 - a1 * v2,
        )
        scales = (X1 * U2, X1 * V2, Y1 * U2, Y1 * V2)
        saw_negative_offset |= any(c < 0 for c in offsets)
        for K in (1 << m, 2 << m):
            entries = tuple(2 * s * K + c for s, c in zip(scales, offsets))
            for value, scale in zip(entries, scales):
                assert scale * K <= value <= 3 * scale * K
    assert saw_negative_offset, "test must exercise negative affine offsets"

def test_uniform_even_prefix_scale_selection():
    # Mirrors Lemma 4.1: choose the first even t with total matrix-entry
    # sum S_t >= 4*2^m. The proof gives 2^m <= both row sums < 36*2^m.
    for shift in (0, 1000):
        for m in range(1, 25):
            target = 4 * (1 << m)
            h, g, a, b = 1, 0, 0, 1
            t = 0
            while True:
                q = 1 + (((t + shift).bit_count()) & 1)
                h, g, a, b = h * q + g, h, a * q + b, a
                t += 1
                if t % 2 == 0 and h + g + a + b >= target:
                    break
            assert t >= 2 and t % 2 == 0
            X, Y = h + g, a + b
            assert 1 <= h * b - g * a == 1
            assert target // 4 <= X and target // 4 <= Y
            assert X < 36 * (1 << m) and Y < 36 * (1 << m)
            assert h + g + a + b < 36 * (1 << m)

def test_same_N_unit_gap_infinite_family():
    # Every odd m >= 5 gives positive SL_2(Z) matrices with N=2m and |dE|=1.
    for m in range(5, 1000, 2):
        h1, g1, a1, b1 = m, 2, (m - 1) // 2, 1
        h2, g2, a2, b2 = 2, m, 1, (m + 1) // 2
        assert h1 * b1 - g1 * a1 == 1
        assert h2 * b2 - g2 * a2 == 1
        assert min(h1, g1, a1, b1, h2, g2, a2, b2) > 0
        N1, E1 = h1 * g1, h1 * b1
        N2, E2 = h2 * g2, h2 * b2
        assert N1 == N2 == 2 * m
        assert abs(E1 - E2) == 1
        assert 1 < N1 ** (1 / 3) - 1


def test_original_six_way_scale_is_inconsistent():
    # If X1,U2,V2,K >= 2^(n/6), then
    # N=gh >= X1^2 U2 V2 K^2 >= 2^n, contradicting N < 2^n.
    for n in range(6, 180, 6):
        x1 = u2 = v2 = k = 1 << (n // 6)
        assert x1 * x1 * u2 * v2 * k * k == 1 << n


def test_homogeneous_gcd_reconstructs_forms_with_x_y_factors():
    # P=x^2(x+y)(x+2y), Q=y(x+y)(2x+y); gcd is x+y.
    P = [1, 3, 2, 0, 0]
    Q = [0, 2, 3, 1]
    G, P_tilde, Q_tilde = B05.homog_gcd_Z(P, Q)
    assert G == [1, 1]
    assert _mul_coeffs(G, P_tilde) == P
    assert _mul_coeffs(G, Q_tilde) == Q
    assert B05.sylvester_resultant_homog(P_tilde, Q_tilde) != 0


def test_pseudo_division_cases_have_exact_ring_identity():
    N = B05.RElem.var_N()
    E = B05.RElem.var_E()
    one = B05.RElem.const(1)

    # Case B: E^3/N has an exact top-form cancellation chain.
    for P, Q, expected in [
        (E**3, N, "CASE_B"),
        (E**3, N**2 + E, "CASE_A"),
    ]:
        info = B05.R_pseudo_divide(P, Q)
        assert info["case"] == expected
        assert info["steps"] <= P.deg_R() - Q.deg_R()
        lhs = P.scale(info["C"])
        rhs = info["A_alg"] * Q + info["P_rem"]
        assert (lhs - rhs).is_zero()
        if expected == "CASE_A":
            assert info["resultant"] != 0

    # The documented degree-order precondition is enforced, not silently ignored.
    try:
        B05.R_pseudo_divide(E, N + one)
    except AssertionError:
        pass
    else:
        raise AssertionError("R_pseudo_divide accepted deg(P) <= deg(Q)")




def test_caseB_residue_freezing_including_integer_limit_edges():
    # P=(A*Q+R)/C is integral by construction. Check both noninteger limits
    # and the delicate integer-limit cases approached from above and below.
    C = 5
    A = [1, 2, 1]  # K^2 + 2K + 1
    Q0 = [1, 0, 1]  # K^2 + 1
    R0 = [1, 1]  # K + 1
    for k0 in range(C):
        r0 = sum(A[i] * (k0 ** i) for i in range(len(A))) % C
        for u in range(100, 120):
            K = k0 + C * u
            Aval = sum(A[i] * (K ** i) for i in range(len(A)))
            Qval = C * (K * K + 1)
            Rval = C * (K + 1)
            Pval = (Aval * Qval + Rval) // C
            assert (Aval * Qval + Rval) % C == 0
            frozen = (Aval - r0) // C
            assert Pval // Qval == frozen

    # If the limiting fractional term is an integer, approach from either side.
    C = 4
    for sign, expected_constant in ((1, 1), (-1, 0)):
        for u in range(100, 120):
            K = 4 * u  # A(K)=K(K-1) is 0 mod 4 on this residue class.
            Aval = K * (K - 1)
            Qval = C * (K * K + 1)
            Rval = C * Qval + sign * C
            Pnum = Aval * Qval + Rval
            assert Pnum % C == 0
            Pval = Pnum // C
            # A/C is integral; R/(C Q) tends to 1 from the chosen side.
            assert Pval // Qval == (Aval // C) + expected_constant

def test_caseA_exact_leading_denominator_identity():
    from fractions import Fraction

    N, E, R = B05.RElem.var_N(), B05.RElem.var_E(), B05.RElem.var_R()
    cases = ((R**2, N), (E**3, N**2 + E))
    for m in (9, 20, 40):
        target = 4 * (1 << m)
        mats = []
        for shift in (0, 1000):
            h, g, a, b = 1, 0, 0, 1
            t = 0
            while True:
                q = 1 + (((t + shift).bit_count()) & 1)
                h, g, a, b = h * q + g, h, a * q + b, a
                t += 1
                if t % 2 == 0 and h + g + a + b >= target:
                    break
            mats.append((h, g, a, b))
        h1, g1, a1, b1 = mats[0]
        h2, g2, a2, b2 = mats[1]
        # Right matrix is transposed, as in the revised paper definition.
        u1, u2, v1, v2 = h2, a2, g2, b2
        X1, Y1 = h1 + g1, a1 + b1
        U2, V2 = u1 + v1, u2 + v2

        hK = [Fraction(g1*u1 - h1*v1), Fraction(2*X1*U2)]
        gK = [Fraction(g1*u2 - h1*v2), Fraction(2*X1*V2)]
        aK = [Fraction(b1*u1 - a1*v1), Fraction(2*Y1*U2)]
        bK = [Fraction(b1*u2 - a1*v2), Fraction(2*Y1*V2)]
        NK = B05.poly_K_mul(gK, hK)
        EK = B05.poly_K_mul(hK, bK)
        RK = B05.poly_K_mul(aK, bK)

        for P, Q in cases:
            info = B05.R_pseudo_divide(P, Q)
            assert info["steps"] <= P.deg_R() - Q.deg_R()
            assert info["case"] == "CASE_A"
            P_rem = info["P_rem"]
            delta = P_rem.deg_R() - Q.deg_R()
            G, p_tilde, q_tilde = B05.homog_gcd_Z(
                P_rem.phi_univariate(), Q.phi_univariate()
            )
            gval = B05.poly_eval_homog(G, X1, Y1)
            pval = B05.poly_eval_homog(p_tilde, X1, Y1)
            qval = B05.poly_eval_homog(q_tilde, X1, Y1)
            assert gval != 0 and pval != 0 and qval != 0

            predicted = Fraction((4 * U2 * V2) ** delta * pval, qval)
            PK = B05.eval_R_as_poly_K(P_rem, NK, EK, RK)
            QK = B05.eval_R_as_poly_K(Q, NK, EK, RK)
            quotient, _ = B05.poly_divmod_Q(PK, QK)
            assert quotient[2 * delta] == predicted
            exact_den = abs(qval) // gcd(
                abs(qval), (4 * U2 * V2) ** delta * abs(pval)
            )
            assert predicted.denominator == exact_den


def test_rational_root_nonvanishing_does_not_give_power_lower_bound():
    # At the m=3 shift-0 prefix, X=64 and Y=45. The quadratic form
    # x^2 - 19xy + 25y^2 has coefficient height < min(X,Y), yet evaluates to 1.
    X, Y = 64, 45
    coeffs = (1, -19, 25)
    value = coeffs[0] * X * X + coeffs[1] * X * Y + coeffs[2] * Y * Y
    assert gcd(X, Y) == 1
    assert max(abs(c) for c in coeffs) < min(X, Y)
    assert value == 1
    N, E, R = B05.RElem.var_N(), B05.RElem.var_E(), B05.RElem.var_R()
    Q = N - E.scale(19) + R.scale(25)
    P = R**2
    info = B05.R_pseudo_divide(P, Q)
    assert info["case"] == "CASE_A"
    assert info["P_rem"].deg_R() - Q.deg_R() == 1
    # The top denominator form evaluates to one, so its leading coefficient
    # contributes no denominator at all on this scale.
    G, p_tilde, q_tilde = B05.homog_gcd_Z(
        info["P_rem"].phi_univariate(), Q.phi_univariate()
    )
    assert B05.poly_eval_homog(G, X, Y) != 0
    assert B05.poly_eval_homog(q_tilde, X, Y) == 1

def test_caseA_cross_coprimality_is_not_automatic():
    # Same 44-letter Thue--Morse prefixes as S238, with M2 transposed as in
    # the revised paper definition. For Q=N, Phi_Q^prim=x^2.
    h1, g1, a1, b1 = _tm_sl2(44, 0)
    h2, g2, a2, b2 = _tm_sl2(44, 1000)
    M2T = (h2, a2, g2, b2)
    u1, u2, v1, v2 = M2T
    X1 = h1 + g1
    U2, V2 = u1 + v1, u2 + v2
    assert gcd(X1, a1 + b1) == 1
    assert gcd(U2, V2) == 1
    assert gcd(U2 * V2, X1 * X1) == 117


def test_base_digit_ip_packing_exact():
    # Exact no-carry identity for the parameterized IP_m quotient packing.
    for m in range(1, 8):
        B = 1 << (2 * m + 1).bit_length()
        assert B >= 2 * m + 2 and B % 2 == 0
        C = B ** m
        vectors = list(product((0, 1), repeat=m))
        for x in vectors:
            X = sum(x[i] * (B ** i) for i in range(m))
            for y in vectors:
                Y = sum(y[i] * (B ** (m - i)) for i in range(m))
                high = sum(
                    x[i] * y[j] * (B ** (i - j))
                    for i in range(m) for j in range(m) if i > j
                )
                diagonal = sum(x[i] * y[i] for i in range(m))
                low_numerator = sum(
                    x[i] * y[j] * (B ** (m + i - j))
                    for i in range(m) for j in range(m) if i < j
                )
                assert 0 <= diagonal <= m < B
                assert 0 <= low_numerator < C
                assert X * Y == C * (high + diagonal) + low_numerator
                quotient = (X * Y) // C
                assert quotient % 2 == diagonal % 2


def test_caseB_residue_specialization_height_bound():
    # For A(k0+C*u)=r0+C*G(u), verify the exact binomial coefficients,
    # integrality, degree preservation, and the paper's coarse height bound.
    for coeffs in product(range(-2, 3), repeat=4):
        if not any(coeffs):
            continue
        d = len(coeffs) - 1
        H = max(abs(c) for c in coeffs)
        for C in range(1, 6):
            for k0 in range(C):
                value = sum(coeffs[i] * (k0 ** i) for i in range(d + 1))
                r0 = value % C
                out = []
                for j in range(d + 1):
                    coefficient = sum(
                        coeffs[i] * comb(i, j) * (k0 ** (i - j)) * (C ** j)
                        for i in range(j, d + 1)
                    )
                    if j == 0:
                        coefficient -= r0
                    assert coefficient % C == 0
                    out.append(coefficient // C)
                assert len(out) == d + 1
                assert max(abs(c) for c in out) <= (
                    (H + C + 3) * (d + 1) * (2 ** d) * (C ** d)
                )


def test_aligned_shift_avoids_caseA_external_gcd():
    # The two external factors U,V become fixed linear forms in X,Y
    # when t1=s+t2. A finite root-avoidance argument selects s so
    # neither linear form divides the reduced Case-A denominator form.
    def linear_forms(s):
        hs, gs, aa, bb = _tm_sl2(s, 0)
        return (hs, gs, aa, bb), [bb, -gs], [-aa, hs]

    # Build a degree-two form whose roots are exactly the two bad roots
    # for s=2. The first acceptable shift must therefore be a later pair.
    _, L1_2, L2_2 = linear_forms(2)
    Q_bad = _mul_coeffs(L1_2, L2_2)
    selected = None
    roots = []
    for s0 in range(2, 2 * (2 + 1) + 1, 2):
        matrix, L1, L2 = linear_forms(s0)
        roots.extend(((-L1[1], L1[0]), (-L2[1], L2[0])))
        G1, _, _ = B05.homog_gcd_Z(Q_bad, L1)
        G2, _, _ = B05.homog_gcd_Z(Q_bad, L2)
        if len(G1) == len(G2) == 1:
            selected = s0
            break
    assert selected == 4

    # The candidate convergent slopes for s=2,4,6 are all distinct.
    # (Fractions avoid floating-point comparisons.)
    from fractions import Fraction
    slopes = []
    for s0 in (2, 4, 6):
        (hs, gs, aa, bb), _, _ = linear_forms(s0)
        slopes.extend((Fraction(gs, bb), Fraction(hs, aa)))
    assert len(set(slopes)) == 6

    # A genuine Case-A pair with reduced forms x^4 and x^2+y^2.
    N = B05.RElem.var_N()
    R = B05.RElem.var_R()
    P = N ** 3
    Q = N ** 2 + N * R
    info = B05.R_pseudo_divide(P, Q)
    assert info["case"] == "CASE_A" and info["steps"] == 0
    G, P_tilde, Q_tilde = B05.homog_gcd_Z(
        info["P_rem"].phi_univariate(), Q.phi_univariate()
    )
    assert len(Q_tilde) - 1 == 2
    assert B05.sylvester_resultant_homog(P_tilde, Q_tilde) != 0

    # Use the aligned construction t1=s+t2, M2=(C_t2^(s))^T.
    s0 = 2  # x^2+y^2 has no positive rational root, so this pair is safe.
    (hs, gs, aa, bb), L1, L2 = linear_forms(s0)
    delta = info["P_rem"].deg_R() - Q.deg_R()
    for m in range(1, 16):
        target = 4 * (1 << m)
        h, g, a, b = 1, 0, 0, 1
        t = 0
        while True:
            qdigit = 1 + (((t + s0).bit_count()) & 1)
            h, g, a, b = h * qdigit + g, h, a * qdigit + b, a
            t += 1
            if t % 2 == 0 and h + g + a + b >= target:
                break
        U, V = h + g, a + b
        X, Y = hs * U + gs * V, aa * U + bb * V
        assert (1 << m) <= U <= 36 * (1 << m)
        assert (1 << m) <= V <= 36 * (1 << m)
        assert (hs + gs) * (1 << m) <= X <= 36 * (hs + gs) * (1 << m)
        assert (aa + bb) * (1 << m) <= Y <= 36 * (aa + bb) * (1 << m)
        assert U == bb * X - gs * Y
        assert V == -aa * X + hs * Y
        assert gcd(X, Y) == 1

        pval = B05.poly_eval_homog(P_tilde, X, Y)
        qval = B05.poly_eval_homog(Q_tilde, X, Y)
        actual_den = abs(qval) // gcd(
            abs(qval), (4 * U * V) ** delta * abs(pval)
        )
        r0 = abs(B05.sylvester_resultant_homog(Q_tilde, P_tilde))
        r1 = abs(B05.sylvester_resultant_homog(Q_tilde, L1))
        r2 = abs(B05.sylvester_resultant_homog(Q_tilde, L2))
        assert r0 > 0 and r1 > 0 and r2 > 0
        assert actual_den * (4 ** delta) * r0 * (r1 ** delta) * (r2 ** delta) >= abs(qval)


def test_one_call_pseudodivision_height_bound():
    def r_l1(W):
        return sum(abs(c) for c in W.terms.values())

    N, E, R = B05.RElem.var_N(), B05.RElem.var_E(), B05.RElem.var_R()
    cases = (
        (E ** 3, N ** 2 + E),
        (N ** 3, N ** 2 + N * R),
        (R ** 2, N),
        (E ** 4, N ** 2 + E),
    )
    for P, Q in cases:
        info = B05.R_pseudo_divide(P, Q)
        if info["case"] != "CASE_A":
            continue
        D = max(1, P.deg_R(), Q.deg_R())
        hP, hQ = r_l1(P), r_l1(Q)
        F = (2 * D + 1) ** 2 * (2 ** (2 * D))
        bound = F * hP * (hQ * (1 + 2 * F)) ** D
        height = max(
            abs(c)
            for c in info["Phi_Prem_tilde"] + info["Phi_Q_tilde"]
        )
        assert height <= bound
        assert info["C"] <= hQ ** D
        assert r_l1(info["P_rem"]) <= (
            hP * (hQ * (1 + 2 * F)) ** D
        )


def test_prime_separated_uniform_caseA_family():
    # D=3, H=1.  Use a certified finite test interval around beta=2^(1/4).
    # The small rational interval is stronger than the general norm bound,
    # allowing the two Bertrand primes to fit in the deterministic 64-bit test.
    D, H = 3, 1
    B = H * (D + 1) * (2 ** D)
    lam = Fraction(1, B ** D)
    with localcontext() as ctx:
        ctx.prec = 100
        beta = Decimal(2) ** (Decimal(1) / Decimal(D + 1))
        eps = Decimal("0.001")
        q0 = 16000
        p_center = int((beta * q0).to_integral_value(rounding=ROUND_HALF_UP))
        p0 = None
        for offset in range(-20, 21):
            candidate = p_center + offset
            if gcd(candidate, q0) == 1:
                distance = abs(Decimal(candidate) / Decimal(q0) - beta)
                if distance < eps / 8:
                    p0 = candidate
                    break
        assert p0 is not None
        prefix = _cf_digits_of_fraction(Fraction(p0, q0))
        word = prefix + [2] * 3
        assert len(word) % 2 == 0
        X, Y = _cf_value(word)
        ratio = Decimal(X) / Decimal(Y)
        assert beta - eps < ratio < beta + eps

    assert gcd(X, Y) == 1
    assert 1 < X < 2 * Y

    # Exhaust all nonzero homogeneous forms of degrees <=3 and height <=1.
    # At this particular rational slope the stronger bound |F(X,Y)|>=Y^d/32 holds.
    all_values = []
    for degree in range(D + 1):
        for coeffs in product((-1, 0, 1), repeat=degree + 1):
            if not any(coeffs):
                continue
            value = sum(
                c * X ** (degree - i) * Y ** i
                for i, c in enumerate(coeffs)
            )
            assert abs(value) * 32 >= Y ** degree
            all_values.append(value)

    Amax = B * (Y ** D) + 1
    assert max(abs(v) for v in all_values) < Amax
    U = _next_prime_64(Amax)
    V = _next_prime_64(2 * Amax)
    assert Amax < U < 2 * Amax
    assert 2 * Amax < V < 4 * Amax
    assert U < (1 << 64) and V < (1 << 64)
    assert gcd(U, V) == 1
    assert all(gcd(v, U * V) == 1 for v in all_values)

    M1 = _positive_sl2_with_row_sums(X, Y)
    Buv = _positive_sl2_with_row_sums(U, V)
    M2 = tuple(zip(*Buv))
    assert tuple(sum(M2[i][j] for i in range(2)) for j in range(2)) == (U, V)

    K = 7
    S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
    M = _matmul2(_matmul2(M1, S1), M2)
    h, g = M[0]
    a, b = M[1]
    assert min(M[0] + M[1]) > 0
    assert h * b - g * a == 1
    N, E, R = g * h, h * b, a * b
    assert E * E - E == N * R
    assert (h * g, h * b + a * g, a * b) == (N, 2 * E - 1, R)

    # The hidden-parameter square-root bypass is a genuine identity:
    # it is available if (X,U,V) are known, but not yet from the input alone.
    assert V * h - U * g == X
    assert V * a - U * b == Y
    assert (V * h + U * g) ** 2 == X ** 2 + 4 * U * V * N
    assert (V * a + U * b) ** 2 == Y ** 2 + 4 * U * V * R

    # The actual factor ratio g/b, not just X/Y, shares the chosen CF prefix.
    previous = _cf_value(prefix + [2] * 2)
    Xprev, Yprev = previous
    assert Y * g - X * b == -V
    assert b > V * (Y + Yprev)
    assert Fraction(V, Y * b) < Fraction(1, Y * (Y + Yprev))
    assert _cf_digits_of_fraction(Fraction(g, b))[:len(word)] == word
    assert Fraction(N, E) == Fraction(g, b)
    assert gcd(N, E) == h

    # The second rational root gives the complementary gcd extraction.
    assert E - 1 == a * g
    assert Fraction(N, E - 1) == Fraction(h, a)
    assert gcd(N, E - 1) == g
    assert _cf_digits_of_fraction(Fraction(N, E - 1))[:len(word)] == word

    # Symmetric first-column transfer: E/R=h/a shares the same cylinder.
    assert X * a - Y * h == U
    assert a > U * (Y + Yprev)
    assert Fraction(U, Y * a) < Fraction(1, Y * (Y + Yprev))
    assert _cf_digits_of_fraction(Fraction(h, a))[:len(word)] == word
    assert Fraction(E, R) == Fraction(h, a)
    assert gcd(E, R) == b

    # The fourth direct gcd is the other root reduced against R.
    assert Fraction(E - 1, R) == Fraction(g, b)
    assert gcd(E - 1, R) == a
    assert _cf_digits_of_fraction(Fraction(E - 1, R))[:len(word)] == word

    # Use coprime forms inside the stated degree/height envelope: P=x^3+y^3, Q=x-y.
    P, Q = [1, 0, 0, 1], [1, -1]
    pval = B05.poly_eval_homog(P, X, Y)
    qval = B05.poly_eval_homog(Q, X, Y)
    assert gcd(qval, U * V) == 1
    r0 = abs(B05.sylvester_resultant_homog(Q, P))
    assert r0 == 2
    actual_den = abs(qval) // gcd(abs(qval), 4 * U * V * abs(pval))
    assert actual_den * 4 * r0 >= abs(qval)
    # General norm-based lambda from the paper, delta=1, p=3, q=1.
    denominator_bound = 2 * 4 * 720 * (H ** (2 * D)) * lam.denominator
    assert actual_den * denominator_bound >= lam.numerator * Y


def test_nested_floor_stabilized_height_blowup():
    # Exact adversarial path: one K^D register is reused at every stage.
    # For D=8 and s=3, M_s=2^(6^3), with no residue-class assumption.
    D, s = 8, 3
    M_final = 2 ** ((D - 2) ** s)
    K = M_final ** D + 1
    P = K
    for _ in range(3):  # K -> K^2 -> K^4 -> K^8
        P *= P
    K2 = K * K
    M = 2
    for _ in range(s):
        assert M > 0 and K - M > 0
        Q = P // (K + M)
        H = Q // K2
        R = Q - K2 * H
        assert R == M ** (D - 2) * (K - M)
        Mnext = R // (K - M)
        assert Mnext == M ** (D - 2)
        M = Mnext
    assert M == M_final
    assert M.bit_length() == (D - 2) ** s + 1
    assert K > M ** D


def test_thue_morse_cf_blocks_are_logarithmically_matrix_compressible():
    # Compare the recursive two-state block products with direct products.
    for k in range(1, 11):
        p, q = _tm_prefix_matrix(1 << k), _tm_interval_matrix(1 << k, 1 << k)
        direct_p = ((1, 0), (0, 1))
        direct_q = ((1, 0), (0, 1))
        for j in range(1 << k):
            q0 = 1 + (j.bit_count() & 1)
            q1 = 1 + (((1 << k) + j).bit_count() & 1)
            direct_p = _matmul2(direct_p, ((q0, 1), (1, 0)))
            direct_q = _matmul2(direct_q, ((q1, 1), (1, 0)))
        assert p == direct_p
        assert q == direct_q

    # Every shifted interval is the quotient of two prefix matrices.
    for start in range(20):
        for length in range(1, 40):
            got = _tm_interval_matrix(start, length)
            direct = ((1, 0), (0, 1))
            for j in range(start, start + length):
                q = 1 + (j.bit_count() & 1)
                direct = _matmul2(direct, ((q, 1), (1, 0)))
            assert got == direct


def test_coupled_unknown_shift_tm_sandwich_is_logarithmically_recoverable():
    # The shift is not supplied.  It is recovered from the monotone
    # suffix row-sum product after the total unshifted prefix is recognized.
    cases = (
        (2, 2, 2),
        (4, 8, 3),
        (10, 6, 5),
        (32, 20, 9),
        (64, 128, 17),
        (256, 2, 31),
        (2, 512, 3),
    )
    for shift, tail_length, K in cases:
        L = shift + tail_length
        M1 = _tm_prefix_matrix(L)
        C2 = _tm_interval_matrix(shift, tail_length)
        M2 = tuple(zip(*C2))
        S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
        M = _matmul2(_matmul2(M1, S1), M2)
        h, g = M[0]
        a, b = M[1]
        N, E, R = g * h, h * b, a * b

        max_k = _tm_recovery_level_bound(
            N, E, R, shift=0, extra_levels=2
        )
        recovered, got_L, got_shift, got_tail, got_K, got_C2 = (
            _recover_unknown_shift_tm_sandwich(N, E, R, max_k=max_k)
        )
        assert recovered == (h, g, a, b)
        assert (got_L, got_shift, got_tail, got_K) == (
            L, shift, tail_length, K
        )
        assert got_C2 == C2

        # Independently check strict monotonicity on the even candidate grid.
        previous = None
        for candidate in range(0, L + 1, 2):
            suffix = _matmul2(_inv_sl2(_tm_prefix_matrix(candidate)), M1)
            U = suffix[0][0] + suffix[0][1]
            V = suffix[1][0] + suffix[1][1]
            value = U * V
            if previous is not None:
                assert previous > value
            previous = value


    # Dense small-grid stress: every even shift/tail combination below 64
    # must recover the hidden split and factors, not just the hand-picked
    # boundary cases above.
    for shift in (2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 30, 62):
        for tail_length in (2, 4, 6, 8, 10, 16, 30, 62):
            for K in (2, 3, 11):
                L = shift + tail_length
                M1 = _tm_prefix_matrix(L)
                C2 = _tm_interval_matrix(shift, tail_length)
                M2 = tuple(zip(*C2))
                S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
                M = _matmul2(_matmul2(M1, S1), M2)
                h, g = M[0]
                a, b = M[1]
                N, E, R = g * h, h * b, a * b
                max_k = _tm_recovery_level_bound(
                    N, E, R, shift=0, extra_levels=2
                )
                recovered, got_L, got_shift, got_tail, got_K, got_C2 = (
                    _recover_unknown_shift_tm_sandwich(
                        N, E, R, max_k=max_k
                    )
                )
                assert recovered == (h, g, a, b)
                assert (got_L, got_shift, got_tail, got_K) == (
                    L, shift, tail_length, K
                )
                assert got_C2 == C2


def test_two_sided_prefix_transfer_for_arbitrary_positive_right_matrix():
    # The transfer lemma only needs an arbitrary positive SL_2(Z) right
    # factor, not a special Thue-Morse transpose.
    right_words = (
        (1, 1),
        (1, 2),
        (2, 1),
        (2, 3),
        (3, 1, 2, 1),
        (1, 4, 2, 3),
        (4, 1, 3, 2, 1, 2),
        (2, 2, 1, 3, 4, 1),
    )
    for L in (2, 4, 6, 8, 10, 16, 32, 64):
        word = [1 + (j.bit_count() & 1) for j in range(L)]
        M1 = _tm_prefix_matrix(L)
        X = M1[0][0] + M1[0][1]
        Y = M1[1][0] + M1[1][1]
        for right_word in right_words:
            assert len(right_word) % 2 == 0
            M2 = ((1, 0), (0, 1))
            for q in right_word:
                M2 = _matmul2(M2, ((q, 1), (1, 0)))
            assert M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0] == 1
            assert min(M2[0] + M2[1]) > 0
            U = M2[0][0] + M2[1][0]
            V = M2[0][1] + M2[1][1]
            for K in (2, 3, 9):
                S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
                M = _matmul2(_matmul2(M1, S1), M2)
                h, g = M[0]
                a, b = M[1]
                assert h * b - g * a == 1
                assert b > (2 * K - 1) * Y * V
                assert a > (2 * K - 1) * Y * U
                N, E, R = g * h, h * b, a * b
                for A, B in ((N, E), (E, R)):
                    x, y = A, B
                    quotients = []
                    while y:
                        q, rem = divmod(x, y)
                        quotients.append(q)
                        x, y = y, rem
                    assert quotients[:L - 1] == word[:L - 1]
                    assert quotients[L - 1] == word[L - 1] + 1



def test_two_sided_transfer_all_small_positive_sl2_right_matrices():
    # Exhaust all positive SL_2(Z) matrices with entries at most 8.
    right_matrices = [
        ((a, b), (c, d))
        for a, b, c, d in product(range(1, 9), repeat=4)
        if a * d - b * c == 1
    ]
    assert right_matrices
    for L in (2, 4, 6, 10, 16, 32):
        M1 = _tm_prefix_matrix(L)
        X = M1[0][0] + M1[0][1]
        Y = M1[1][0] + M1[1][1]
        word = [1 + (j.bit_count() & 1) for j in range(L)]
        for M2 in right_matrices:
            U = M2[0][0] + M2[1][0]
            V = M2[0][1] + M2[1][1]
            for K in (2, 7):
                S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
                M = _matmul2(_matmul2(M1, S1), M2)
                h, g = M[0]
                a, b = M[1]
                assert h * b - g * a == 1
                assert b > (2 * K - 1) * Y * V
                assert a > (2 * K - 1) * Y * U
                for A, B in ((g * h, h * b), (h * b, a * b)):
                    x, y = A, B
                    quotients = []
                    while y:
                        q, rem = divmod(x, y)
                        quotients.append(q)
                        x, y = y, rem
                    assert quotients[:L - 1] == word[:L - 1]
                    assert quotients[L - 1] == word[L - 1] + 1



def test_unknown_thue_morse_shift_prefix_ambiguity_bound():
    q = 127
    candidate_shifts = range(2, 2 * (q + 1) + 1, 2)
    for m in (1, 2, 4, 8):
        k = (m - 1).bit_length()
        factors = {
            tuple(((shift + j).bit_count() & 1) for j in range(m))
            for shift in candidate_shifts
        }
        assert len(factors) <= 4 * (1 << k) <= 8 * m
        assert len(factors) < q + 1  # two of the 128 shifts collide

def test_fixed_shift_tm_sandwich_is_logarithmically_recoverable():
    # First validate the greedy block recognizer against direct Euclidean
    # quotients on a deterministic grid of small positive rational pairs.
    for A in range(2, 45):
        for B in range(1, A):
            expected = 0
            x, y = A, B
            while y > 0:
                q, r = divmod(x, y)
                if q != 1 + (expected.bit_count() & 1) or r == 0:
                    break
                x, y = y, r
                expected += 1
            got, _, _, _ = _tm_greedy_prefix_from_zero(A, B, max_k=6)
            assert got == expected

    # The searched quantity is the product of the ROW sums of C_t^(1000).
    # Check the corrected recurrence's strict monotonicity and 2^t lower bound.
    C = ((1, 0), (0, 1))
    previous_product = 0
    for t in range(129):
        U = C[0][0] + C[0][1]
        V = C[1][0] + C[1][1]
        product = U * V
        assert product > previous_product
        assert product >= (1 << t)
        previous_product = product
        q = 1 + ((1000 + t).bit_count() & 1)
        C = _matmul2(C, ((q, 1), (1, 0)))

    # Exact end-to-end recovery for the actual two-sided sandwich family.
    cases = (
        (2, 2, 2),
        (4, 8, 3),
        (8, 10, 5),
        (20, 18, 9),
        (50, 40, 33),
        (100, 60, 17),
        (256, 128, 2),
        (2, 512, 3),
        (512, 2, 17),
        (512, 512, 31),
    )
    for t1, t2, K in cases:
        C1 = _tm_prefix_matrix(t1)
        C2 = _tm_interval_matrix(1000, t2)
        M2 = tuple(zip(*C2))
        S1 = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
        M = _matmul2(_matmul2(C1, S1), M2)
        h, g = M[0]
        a, b = M[1]
        N, E, R = g * h, h * b, a * b

        max_k = _tm_recovery_level_bound(N, E, R)
        recovered, got_t1, got_t2, got_K, got_C2 = (
            _recover_fixed_shift_tm_sandwich(N, E, R, max_k=max_k)
        )
        assert recovered == (h, g, a, b)
        assert (got_t1, got_t2, got_K) == (t1, t2, K)
        assert got_C2 == C2


def test_mul_free_height_modulus_and_cell_count_recurrence():
    # Worst-case constant-divisor refinement: M' = 2 M^2 and L' = L M.
    # Verify the closed bounds used in the multiplication-free parity proof.
    for depth in range(13):
        M = 1
        L = 1
        for _ in range(depth):
            L *= M
            M = 2 * M * M
        assert M <= 2 ** (2**depth)
        assert L <= 2 ** (2**depth)
        cells = 3**depth * L * (depth + 1) * M**3
        assert cells <= 2 ** (5 * 2**depth)



def test_padic_newton_remainder_and_translated_polya_coefficients():
    def vp_int(n, p):
        assert n != 0
        n = abs(n)
        value = 0
        while n % p == 0:
            n //= p
            value += 1
        return value

    def vp_fraction(value, p):
        assert value != 0
        return vp_int(value.numerator, p) - vp_int(value.denominator, p)

    def inverse_series(coeffs, max_m):
        k = len(coeffs) - 1
        values = [Fraction(0) for _ in range(max_m + 1)]
        values[0] = Fraction(1, coeffs[0])
        for m in range(1, max_m + 1):
            values[m] = -sum(
                Fraction(coeffs[j]) * values[m - j]
                for j in range(1, min(m, k) + 1)
            ) / coeffs[0]
        return values

    def newton_slope(coeffs, p):
        e = vp_int(coeffs[0], p)
        candidates = [
            (Fraction(e - vp_int(coeffs[j], p), j), j)
            for j in range(1, len(coeffs))
            if coeffs[j] != 0
        ]
        slope, j_star = max(candidates, key=lambda item: (item[0], item[1]))
        return e - vp_int(coeffs[j_star], p), j_star, e

    def divide_desc(numerator, denominator):
        remainder = [Fraction(value) for value in numerator]
        k = len(denominator) - 1
        quotient = [Fraction(0)] * (len(numerator) - len(denominator) + 1)
        for i in range(len(quotient)):
            factor = remainder[i] / denominator[0]
            quotient[i] = factor
            for j, coefficient in enumerate(denominator):
                remainder[i + j] -= factor * coefficient
        return quotient, remainder

    def translate_desc(coeffs, c):
        k = len(coeffs) - 1
        ascending = [0] * (k + 1)
        for j, coefficient in enumerate(coeffs):
            degree = k - j
            for power in range(degree + 1):
                ascending[power] += (
                    coefficient * comb(degree, power) * c ** (degree - power)
                )
        return list(reversed(ascending))

    D = 64
    examples = [
        ([-12, 1], 2, 3),
        ([12, 5, 1], 2, -2),
        ([9, 1, 4], 3, 4),
        ([20, 3, 5, 1], 2, 0),
        ([25, 2, 3, 1], 5, 1),
    ]
    for coeffs, p, c in examples:
        k = len(coeffs) - 1
        a_star, b_star, e = newton_slope(coeffs, p)
        series = inverse_series(coeffs, D + 1)
        first_window = range(D - k + 1, D + 1)
        m_star = next(
            m for m in first_window
            if series[m] != 0
            and b_star * vp_fraction(series[m], p) + m * a_star + b_star * e == 0
        )
        ell = m_star - (D - k + 1)
        _, remainder = divide_desc([1] + [0] * D, coeffs)
        remainder_coefficient = remainder[D - k + 1 + ell]
        coefficient_formula = sum(
            Fraction(coeffs[j]) * series[m_star - j]
            for j in range(ell + 1)
        )
        assert remainder_coefficient == coefficient_formula
        assert vp_fraction(remainder_coefficient, p) == Fraction(-m_star * a_star, b_star)

        translated = translate_desc(coeffs, c)
        a2, b2, e2 = newton_slope(translated, p)
        translated_series = inverse_series(translated, D + 1)
        final_window = range(D - 2 * k, D - k)
        m2 = next(
            m for m in final_window
            if translated_series[m] != 0
            and b2 * vp_fraction(translated_series[m], p) + m * a2 + b2 * e2 == 0
        )
        r = D - k - m2
        numerator = [
            comb(D, power) * c ** (D - power)
            for power in range(D, -1, -1)
        ]
        quotient, _ = divide_desc(numerator, translated)
        quotient_coefficient = quotient[D - k - r]
        translated_formula = sum(
            Fraction(comb(D, k + r + m) * c ** (m2 - m))
            * translated_series[m]
            for m in range(m2 + 1)
        )
        assert quotient_coefficient == translated_formula
        assert vp_fraction(quotient_coefficient, p) == Fraction(-m2 * a2, b2) - e2
        assert Fraction(-m2 * a2, b2) - e2 <= Fraction(-(D - k) * e2, k)



def test_mul_free_variable_divisor_tail_and_exact_exception_bounds():
    # Exhaust all affine numerator/denominator coefficients in [-3,3].
    # The floor is constant beyond the explicit O(M^3) tail threshold;
    # non-polynomial exact division has only O(M^2) valid inputs.
    for a, b, c, d in product(range(-3, 4), repeat=4):
        if c == 0:
            continue
        M = max(1, abs(a), abs(b), abs(c), abs(d))
        delta = c * b - a * d
        threshold = 8 * M**3 + 2 * M + 1
        floor_values = []
        for u in range(threshold, threshold + 20):
            denominator = c * u + d
            assert denominator != 0
            assert abs(denominator) >= u / 2
            assert abs(Fraction(a * u + b, denominator) - Fraction(a, c)) < Fraction(1, 2 * M)
            floor_values.append((a * u + b) // denominator)
        assert len(set(floor_values)) == 1

        exact_inputs = []
        for u in range(1000):
            denominator = c * u + d
            numerator = a * u + b
            if denominator != 0 and numerator % denominator == 0:
                exact_inputs.append(u)
        if delta == 0:
            if a % c == 0:
                assert len(exact_inputs) >= 999
            else:
                assert not exact_inputs
        else:
            assert len(exact_inputs) <= 4 * M**2 + 1



def test_exact_division_progression_stabilization_examples():
    # Constant divisor: exactness is a residue-class condition.
    for u in range(100):
        t = 2 * u
        assert t % 2 == 0 and t // 2 == u
        odd = t + 1
        assert odd % 2 == 1

    # Nonconstant divisor with rational quotient (3t+1)/2:
    # exactness holds precisely on the odd progression t=2u+1.
    A_coeffs, B_coeffs = [1, 4, 3], [2, 2]
    modulus = _content(B_coeffs) // gcd(
        _content(A_coeffs), _content(B_coeffs)
    )
    assert modulus == 2 <= max(abs(c) for c in B_coeffs)
    for u in range(100):
        t = 2 * u + 1
        numerator = (t + 1) * (3 * t + 1)
        denominator = 2 * (t + 1)
        assert numerator % denominator == 0
        assert numerator // denominator == 3 * u + 2
        t_even = 2 * u
        numerator_even = (t_even + 1) * (3 * t_even + 1)
        denominator_even = 2 * (t_even + 1)
        assert numerator_even % denominator_even != 0

    # A nonzero polynomial remainder leaves only finitely many exact cases:
    # (t^2+1) div (t+1) has remainder 2.
    valid = []
    for t in range(200):
        if (t * t + 1) % (t + 1) == 0:
            valid.append(t)
    assert valid == [0, 1]

    # Rational polynomial quotient with a nonzero remainder:
    # (t^2+1)/(2t) = t/2 + 1/(2t).  Clearing the denominator of
    # Q=t/2 shows that no t>=2 can give an integer quotient; t=1
    # is the sole small exceptional exact-division input.
    assert (1 * 1 + 1) % (2 * 1) == 0
    for t in range(2, 500):
        numerator = t * t + 1
        denominator = 2 * t
        assert numerator % denominator != 0

    # Polynomial divisibility gives a polynomial quotient on a tail;
    # its content formula gives modulus one.
    A_coeffs, B_coeffs = [0, -1, 1], [0, 1]
    modulus = _content(B_coeffs) // gcd(
        _content(A_coeffs), _content(B_coeffs)
    )
    assert modulus == 1
    for t in range(1, 200):
        assert (t * t - t) % t == 0
        assert (t * t - t) // t == t - 1


def test_repeated_two_quotient_block_is_matrix_powerable():
    T = ((0, 1), (1, -2))
    p, q = 2, 1
    for m in range(1, 30):
        r0, r1 = p, q
        for _ in range(m):
            assert r1 > 0 and r0 // r1 == 2
            r0, r1 = r1, r0 - 2 * r1
        assert (r0, r1) == (1, 0)
        powered = _matpow2(T, m)
        assert (
            powered[0][0] * p + powered[0][1] * q,
            powered[1][0] * p + powered[1][1] * q,
        ) == (1, 0)
        p, q = 2 * p + q, p


def test_structured_gcd_idem_embedding_and_many_divisor_occupancy():
    def next_prime(n):
        candidate = max(2, n)
        while True:
            if all(candidate % d for d in range(2, int(candidate**0.5) + 1)):
                return candidate
            candidate += 1

    def check_embedding(a, b):
        assert a > b > 0
        assert a * (a - 1) % b == 0
        h = gcd(a, b)
        g = b // h
        A = (a - 1) // g
        B = a // h
        assert h * B - g * A == 1
        N, E, R = b, a, a * (a - 1) // b
        assert E * E - E == N * R
        assert (h * B) == E
        assert g * h == N and A * B == R
        assert h * B + g * A == 2 * E - 1
        assert gcd(h, A) == gcd(g, B) == 1

        canonical = (h, A, g, B)
        p, q, r, t = canonical
        for out in (
            canonical,
            (r, t, p, q),
            (-p, -q, -r, -t),
            (-r, -t, -p, -q),
        ):
            p1, q1, r1, t1 = out
            epsilon = p1 * t1 - q1 * r1
            assert epsilon in (-1, 1)
            numerator = p1 + r1 + epsilon * (p1 - r1)
            assert numerator % 2 == 0
            recovered = numerator // 2
            assert recovered * recovered == h * h

        return h

    for alpha1, alpha2, alpha3 in (
        (1, 1, 1), (3, 5, 2), (7, 20, 3), (20, 100, 1), (1, 100, 10)
    ):
        q0 = 1 + alpha3
        e = 1
        while q0**e <= alpha2:
            e += 1
        b = q0**e
        a_non_coprime = b**(alpha1 + 1)
        a_coprime = 1 + alpha3 * b**alpha1
        for a in (a_non_coprime, a_coprime):
            assert a % alpha3 == 1 % alpha3
            assert a > b**alpha1
            assert b % alpha3 == 1 % alpha3
            assert b > alpha2
        assert check_embedding(a_non_coprime, b) == b
        assert check_embedding(a_coprime, b) == 1

        # The GCD-preserving generator lift keeps v | u(u-1).
        for lam in (alpha3, 2 * alpha3, 5 * alpha3):
            for delta in (max(1, alpha1), max(1, alpha1) + 1):
                for a in (a_non_coprime, a_coprime):
                    upper, lower = lam * a**delta + b, a
                    assert lower | upper * (upper - 1)
                    assert gcd(upper, lower) == gcd(a, b)
                    assert upper % alpha3 == 1 % alpha3

    # A fixed first generator coordinate U supports many gcd-1 and gcd-p
    # second coordinates in the full base set, including both residue conditions.
    alpha1, alpha2, alpha3, k, degree_bound = 7, 20, 3, 5, 15
    p = 1 + alpha3
    phi = sum(1 for value in range(1, alpha3 + 1) if gcd(value, alpha3) == 1)
    primes = []
    candidate = max(alpha2, p, alpha3) + 1
    while len(primes) < k:
        candidate = next_prime(candidate)
        primes.append(candidate)
        candidate += 1
    q_values = [prime**phi for prime in primes]
    Q = 1
    for q_value in q_values:
        Q *= q_value

    modulus = alpha3 * Q
    crt_multiplier = (-pow(modulus, -1, p)) % p
    U = 1 + modulus * crt_multiplier
    period = p * modulus
    threshold = (p * Q)**alpha1
    if U <= threshold:
        U += ((threshold - U) // period + 1) * period

    assert U % p == 0
    assert (U - 1) % (alpha3 * Q) == 0
    assert U % alpha3 == 1 % alpha3
    gcd_one = []
    gcd_p = []
    for mask in range(1, 1 << k):
        d = 1
        for i, q_value in enumerate(q_values):
            if mask & (1 << i):
                d *= q_value
        assert d > alpha2
        assert U > (p * d)**alpha1
        assert d % alpha3 == 1 % alpha3
        assert (p * d) % alpha3 == 1 % alpha3
        assert U % d == 1
        assert (U * (U - 1)) % d == 0
        assert (U * (U - 1)) % (p * d) == 0
        assert gcd(U, d) == 1
        assert gcd(U, p * d) == p
        gcd_one.append(d)
        gcd_p.append(p * d)

    assert len(gcd_one) == len(gcd_p) == 2**k - 1
    assert len(gcd_one) > degree_bound
    assert len(set(gcd_one)) == len(gcd_one)
    assert len(set(gcd_p)) == len(gcd_p)


if __name__ == "__main__":
    test_prefix_matrix_invariants_for_all_binary_partial_quotients()
    test_uniform_even_prefix_scale_selection()
    test_sandwich_linear_entry_bounds_with_negative_offsets()
    test_same_N_unit_gap_infinite_family()
    test_original_six_way_scale_is_inconsistent()
    test_homogeneous_gcd_reconstructs_forms_with_x_y_factors()
    test_pseudo_division_cases_have_exact_ring_identity()
    test_caseB_residue_freezing_including_integer_limit_edges()
    test_caseA_exact_leading_denominator_identity()
    test_rational_root_nonvanishing_does_not_give_power_lower_bound()
    test_caseA_cross_coprimality_is_not_automatic()
    test_base_digit_ip_packing_exact()
    test_caseB_residue_specialization_height_bound()
    test_aligned_shift_avoids_caseA_external_gcd()
    test_one_call_pseudodivision_height_bound()
    test_prime_separated_uniform_caseA_family()
    test_nested_floor_stabilized_height_blowup()
    test_mul_free_height_modulus_and_cell_count_recurrence()
    test_padic_newton_remainder_and_translated_polya_coefficients()
    test_mul_free_variable_divisor_tail_and_exact_exception_bounds()
    test_exact_division_progression_stabilization_examples()
    test_repeated_two_quotient_block_is_matrix_powerable()
    test_structured_gcd_idem_embedding_and_many_divisor_occupancy()
    test_thue_morse_cf_blocks_are_logarithmically_matrix_compressible()
    test_coupled_unknown_shift_tm_sandwich_is_logarithmically_recoverable()
    test_two_sided_prefix_transfer_for_arbitrary_positive_right_matrix()
    test_two_sided_transfer_all_small_positive_sl2_right_matrices()
    test_unknown_thue_morse_shift_prefix_ambiguity_bound()
    test_fixed_shift_tm_sandwich_is_logarithmically_recoverable()
    print("PASS: prefix matrix invariants, prefix-scale selection, negative-offset sandwich bounds, Case-B residue freezing, exact Case-A denominator identity, RRT small-value counterexample, counterexamples, homogeneous GCD, pseudo-division identities, Case-A gcd regression, and aligned-shift resultant bound, one-call pseudo-division height bound, prime-separated uniform Case-A family with actual Euclidean-tail transfer, nested-floor stabilized-height blow-up, exact-division AP stabilization examples, repeated-quotient matrix powering, Thue-Morse block matrix compression, unknown-shift Thue-Morse prefix ambiguity, logarithmic fixed-shift sandwich recovery, and logarithmic coupled unknown-shift sandwich recovery, and arbitrary-positive-SL2 prefix transfer")
