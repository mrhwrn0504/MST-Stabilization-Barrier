#!/usr/bin/env python3
"""
Exact-integer verifier for:
  (A) pure Case-B remainder powering;
  (B) dense IDEM family;
  (C) same-E, different-gcd CRT twins.

This is an independent arithmetic verifier. It does not claim Lean formalization.
Only Python's arbitrary-precision integers are used.
"""

from __future__ import annotations

import math
import random


def powers(D: int, s: int, M0: int = 2) -> list[int]:
    assert D >= 4 and D % 2 == 0 and s >= 1 and M0 >= 2
    out = [M0]
    for _ in range(s):
        out.append(out[-1] ** D)
    return out


def exact_threshold(D: int, s: int, M0: int = 2) -> tuple[int, list[int]]:
    ms = powers(D, s, M0)
    # Integer E must satisfy E > M_s - M_{s-1}.
    return ms[-1] - ms[-2] + 1, ms


def geometric_quotient(E: int, M: int, D: int) -> int:
    return sum(((-M) ** i) * (E ** (D - 1 - i)) for i in range(D))


def pseudo_quotient_before_freeze(E: int, M: int, D: int) -> int:
    return sum(((-M) ** i) * (E ** (D - 1 - i)) for i in range(D - 1))


def verify_caseb_chain(E: int, D: int, s: int, M0: int = 2):
    """
    Verify every exact quotient, remainder, pseudo-division identity,
    Case-B freeze correction, and recurrence value.
    Requires E above the exact tail threshold.
    """
    threshold, expected_M = exact_threshold(D, s, M0)
    assert E >= threshold, (E, threshold)

    P = E ** D  # Computation-tree implementation: r repeated squarings.
    M = M0
    stage_rows = []

    for j in range(s):
        denominator = E + M
        assert denominator > M ** D

        Q = P // denominator
        rem = P - Q * denominator

        Q_expected = geometric_quotient(E, M, D)
        assert Q == Q_expected
        assert rem == M ** D
        assert 0 <= rem < denominator

        # R-ring pseudo-division terminal decomposition:
        # E^D = A_alg(E) * (E+M) + (-M)^(D-1) E.
        A_alg = pseudo_quotient_before_freeze(E, M, D)
        P_rem = ((-M) ** (D - 1)) * E
        assert P == A_alg * denominator + P_rem

        # Since D is even, the Case-B freeze correction is -M^(D-1).
        freeze_constant = -(M ** (D - 1))
        assert P_rem // denominator == freeze_constant
        assert A_alg + freeze_constant == Q

        # Exact coefficient height of the frozen quotient polynomial.
        assert M ** (D - 1) >= max(M ** i for i in range(D))
        stage_rows.append({
            "j": j,
            "M_j": M,
            "denominator": denominator,
            "quotient": Q,
            "remainder": rem,
            "freeze_constant": freeze_constant,
            "coefficient_height": M ** (D - 1),
        })

        M = rem

    assert M == expected_M[-1]
    return M, stage_rows


def run_total_chain_for_any_positive_E(E: int, D: int, s: int, M0: int = 2):
    """
    The algorithm itself is defined for every E>0:
    each step is an ordinary Euclidean remainder, so 0 <= M_{j+1}<E+M_j.
    The power recurrence need not hold below the stabilization threshold.
    """
    assert E > 0 and D >= 4 and D % 2 == 0 and s >= 1
    P = E ** D
    M = M0
    rows = []
    for _ in range(s):
        den = E + M
        assert den > 0
        Q = P // den
        rem = P - Q * den
        assert 0 <= rem < den
        rows.append((M, Q, rem, den))
        M = rem
    return M, rows


def symmetric_idem(t: int):
    """Positive SL2 matrix [[t,t-1],[t+1,t]], determinant exactly 1."""
    assert t >= 2
    h, g, a, b = t, t - 1, t + 1, t
    assert h * b - g * a == 1
    N, E, R = g * h, h * b, a * b
    assert E * E - E == N * R
    assert 2 * E - 1 == h * b + g * a
    assert (h, a, g, b) == (t, t + 1, t - 1, t)
    return h, g, a, b, N, E, R


def verify_dense_idem_family(D: int, s: int):
    threshold, ms = exact_threshold(D, s)
    M_s = ms[-1]
    K = D ** s
    assert K % 2 == 0

    t0 = 1 << (K // 2)  # sqrt(M_s), an integer.
    assert t0 * t0 == M_s

    # Every t in [t0, 2*t0] has E=t^2 >= M_s > exact threshold.
    # The whole interval fits in K+3 input bits.
    t_hi = 2 * t0
    *_, N_hi, E_hi, R_hi = symmetric_idem(t_hi)
    B_hi = 2 * E_hi - 1
    assert max(N_hi, B_hi, R_hi) < (1 << (K + 3))

    # Check both endpoints and one interior point.
    for t in {t0, t0 + 1, t_hi}:
        h, g, a, b, N, E, R = symmetric_idem(t)
        assert E >= M_s
        out, rows = verify_caseb_chain(E, D, s)
        assert out == M_s
        assert R - N == 2 * t
        assert (h, g, a, b) == (t, t - 1, t + 1, t)

    return {
        "D": D,
        "s": s,
        "K_exponent": K,
        "M_s_bits": M_s.bit_length(),
        "input_bits_for_whole_interval": K + 3,
        "t_interval_low": t0,
        "t_interval_high": t_hi,
        "number_of_inputs": t0 + 1,
        "log2_number_of_inputs_approx": math.log2(t0 + 1),
        "factorization_shortcut": "t=(R-N)/2",
    }


def crt_same_E_twins(alpha1: int, alpha2: int, alpha3: int, H: int, q: int | None = None):
    """
    Construct y1,y2,x with:
      y_i > alpha2, y_i == 1 mod alpha3,
      x > max(y_i)^alpha1 and x > H,
      x == 0 mod y1, x == 1 mod y2, x == 1 mod alpha3.
    Thus gcd(x,y1)=y1>1 and gcd(x,y2)=1.
    """
    assert alpha1 >= 1 and alpha2 >= 1 and alpha3 >= 1

    if q is None:
        q = max(1, alpha2 + 1)
    assert q >= 1
    y1 = 1 + alpha3 * q
    y2 = 1 + alpha3 * (q + 1)

    assert y1 > alpha2 and y2 > alpha2
    assert y1 % alpha3 == 1 and y2 % alpha3 == 1
    assert math.gcd(y1, y2) == 1
    assert math.gcd(y1, alpha3) == 1
    assert math.gcd(y2, alpha3) == 1

    mod12 = y1 * y2
    # x12 == 0 (mod y1), x12 == 1 (mod y2).
    x12 = (y1 * pow(y1, -1, y2)) % mod12

    if alpha3 == 1:
        x0 = x12
        L = mod12
    else:
        # x12 + k*mod12 == 1 (mod alpha3).
        k = ((1 - x12) * pow(mod12, -1, alpha3)) % alpha3
        x0 = x12 + k * mod12
        L = mod12 * alpha3

    target = max(H + 1, max(y1, y2) ** alpha1 + 1)
    if x0 < target:
        k = (target - x0 + L - 1) // L
        x = x0 + k * L
    else:
        x = x0

    assert x > H
    assert x > max(y1, y2) ** alpha1
    assert x % y1 == 0
    assert x % y2 == 1
    assert x % alpha3 == 1

    assert math.gcd(x, y1) == y1
    assert math.gcd(x, y2) == 1
    assert (x * (x - 1)) % y1 == 0
    assert (x * (x - 1)) % y2 == 0

    return x, y1, y2


def idem_from_gcd_witness(x: int, y: int):
    """Build the positive SL2/IDEM matrix from y | x(x-1)."""
    assert x > 1 and y > 0 and (x * (x - 1)) % y == 0
    h = math.gcd(x, y)
    g = y // h
    assert (x - 1) % g == 0
    a = (x - 1) // g
    b = x // h
    assert h * b - g * a == 1
    N, E, R = g * h, h * b, a * b
    assert N == y and E == x
    assert R == x * (x - 1) // y
    assert E * E - E == N * R
    assert h * b + g * a == 2 * E - 1
    return {
        "N": N, "E": E, "R": R,
        "h": h, "g": g, "a": a, "b": b,
        "middle": 2 * E - 1,
    }


def verify_same_E_pair(D: int = 4, s: int = 2):
    threshold, ms = exact_threshold(D, s)
    x, y1, y2 = crt_same_E_twins(
        alpha1=2, alpha2=10, alpha3=2, H=ms[-1], q=5
    )
    left = idem_from_gcd_witness(x, y1)
    right = idem_from_gcd_witness(x, y2)

    assert left["E"] == right["E"] == x
    assert left["middle"] == right["middle"] == 2 * x - 1
    assert left["h"] == y1 > 1
    assert right["h"] == 1
    assert x >= threshold

    # The Case-B chain is a function of E alone, hence identical on both.
    out1, rows1 = verify_caseb_chain(left["E"], D, s)
    out2, rows2 = verify_caseb_chain(right["E"], D, s)
    assert out1 == out2 == ms[-1]
    assert rows1 == rows2

    return {
        "D": D,
        "s": s,
        "threshold": threshold,
        "M_sequence": ms,
        "x": x,
        "y1": y1,
        "y2": y2,
        "left": left,
        "right": right,
        "chain_output": out1,
    }


def main():
    print("=== Pure Case-B remainder powering: exact arithmetic tests ===")
    for D, s in [(4, 1), (4, 2), (4, 3), (8, 2), (8, 3), (16, 2), (32, 2)]:
        threshold, ms = exact_threshold(D, s)
        out, rows = verify_caseb_chain(threshold, D, s)
        assert out == ms[-1]
        # The immediately smaller E fails at the last stage.
        try:
            verify_caseb_chain(threshold - 1, D, s)
            boundary = "unexpectedly also works"
        except AssertionError:
            boundary = "fails as predicted"
        print(
            f"[PASS] D={D:2d}, s={s}, "
            f"threshold_bits={threshold.bit_length()}, "
            f"M_s_bits={ms[-1].bit_length()}, "
            f"E=threshold-1: {boundary}"
        )

    print("\n=== Totality below the stabilization tail ===")
    for E in range(1, 101):
        for D, s in [(4, 1), (4, 3), (8, 2)]:
            _, rows = run_total_chain_for_any_positive_E(E, D, s)
            assert len(rows) == s
    print("[PASS] For every tested E>0, every denominator E+M_j stays positive and each remainder is in range.")

    print("\n=== Dense positive IDEM family ===")
    for D, s in [(4, 2), (4, 3), (8, 2), (8, 3)]:
        row = verify_dense_idem_family(D, s)
        print(
            f"[PASS] D={D}, s={s}: M_s bits={row['M_s_bits']}, "
            f"common input window n={row['input_bits_for_whole_interval']}, "
            f"t-count={row['number_of_inputs']}, "
            f"shortcut={row['factorization_shortcut']}"
        )

    print("\n=== Same-E, different-gcd IDEM twins ===")
    twin = verify_same_E_pair(4, 2)
    print(
        f"[PASS] x={twin['x']}, y1={twin['y1']}, y2={twin['y2']}, "
        f"gcds=({twin['left']['h']},{twin['right']['h']}), "
        f"same E={twin['left']['E']}, same chain output={twin['chain_output']}"
    )
    print(
        f"       input 1: N={twin['left']['N']}, "
        f"middle={twin['left']['middle']}, R={twin['left']['R']}, "
        f"factors=({twin['left']['h']}X+{twin['left']['a']})"
        f"({twin['left']['g']}X+{twin['left']['b']})"
    )
    print(
        f"       input 2: N={twin['right']['N']}, "
        f"middle={twin['right']['middle']}, R={twin['right']['R']}, "
        f"factors=({twin['right']['h']}X+{twin['right']['a']})"
        f"({twin['right']['g']}X+{twin['right']['b']})"
    )

    print("\nALL EXACT-INTEGER CHECKS PASSED.")
    print("Note: analytic proof is in the companion report; this script is not Lean formalization.")


if __name__ == "__main__":
    main()
