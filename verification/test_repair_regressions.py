"""Regression tests for mathematical counterexamples and exact pseudo-division invariants.

These tests are finite executable checks, not proofs of the asymptotic lower bounds.
"""
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from itertools import product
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


if __name__ == "__main__":
    test_prefix_matrix_invariants_for_all_binary_partial_quotients()
    test_uniform_even_prefix_scale_selection()
    test_sandwich_linear_entry_bounds_with_negative_offsets()
    test_same_N_unit_gap_infinite_family()
    test_original_six_way_scale_is_inconsistent()
    test_homogeneous_gcd_reconstructs_forms_with_x_y_factors()
    test_pseudo_division_cases_have_exact_ring_identity()
    test_caseA_cross_coprimality_is_not_automatic()
    print("PASS: prefix matrix invariants, prefix-scale selection, negative-offset sandwich bounds, counterexamples, homogeneous GCD, pseudo-division identities, and Case-A gcd regression")
