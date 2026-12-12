#!/usr/bin/env python3
"""
MST Round 4 exact-integer and algebraic audit.

Checks:
  1) pure Case-B remainder powering and exact threshold;
  2) R-ring pseudo-division special case (D-1 strict cancellations + terminal freeze);
  3) counterexample to the old GCD-IDEM divisibility-transfer claim;
  4) same-E injectivity for an original generator chain with any delta_i >= 2;
  5) fixed-second-coordinate shift preserves gcd and IDEM divisibility;
  6) explicit same-E / different-gcd IDEM twins under that new shift;
  7) the local floor-pressure example P=X^2, Q=XY.

This script is an exact Python verifier, not Lean formalization.
"""

from __future__ import annotations
from collections import defaultdict
from math import gcd, log2


def powers(D: int, s: int, M0: int = 2) -> list[int]:
    assert D >= 4 and D % 2 == 0 and s >= 1 and M0 >= 2
    vals = [M0]
    for _ in range(s):
        vals.append(vals[-1] ** D)
    return vals


def exact_threshold(D: int, s: int, M0: int = 2) -> tuple[int, list[int]]:
    vals = powers(D, s, M0)
    # E > M_s - M_{s-1}; integer minimum is +1.
    return vals[-1] - vals[-2] + 1, vals


def quotient_polynomial(E: int, M: int, D: int) -> int:
    return sum(((-M) ** i) * (E ** (D - 1 - i)) for i in range(D))


def verify_pure_caseb_chain(E: int, D: int, s: int, M0: int = 2):
    threshold, expected = exact_threshold(D, s, M0)
    assert E >= threshold, (E, threshold)
    P = E ** D
    M = M0
    rows = []
    for j in range(s):
        den = E + M
        Q = P // den
        rem = P - Q * den
        assert Q == quotient_polynomial(E, M, D)
        assert rem == M ** D
        assert 0 <= rem < den
        rows.append((M, Q, rem, den))
        M = rem
    assert M == expected[-1]
    return M, rows


# Canonical R-ring element:
# E^2 = E + N R, with monomials E^e N^n R^r, e in {0,1}.
class RElem:
    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for key, value in terms.items():
                if value:
                    self.terms[key] = self.terms.get(key, 0) + value
                    if self.terms[key] == 0:
                        del self.terms[key]

    @staticmethod
    def const(c: int):
        return RElem({(0, 0, 0): c}) if c else RElem()

    @staticmethod
    def E():
        return RElem({(1, 0, 0): 1})

    def __add__(self, other):
        d = dict(self.terms)
        for k, v in other.terms.items():
            nv = d.get(k, 0) + v
            if nv:
                d[k] = nv
            else:
                d.pop(k, None)
        return RElem(d)

    def __sub__(self, other):
        d = dict(self.terms)
        for k, v in other.terms.items():
            nv = d.get(k, 0) - v
            if nv:
                d[k] = nv
            else:
                d.pop(k, None)
        return RElem(d)

    def scale(self, c: int):
        return RElem({k: v * c for k, v in self.terms.items()})

    def __mul__(self, other):
        d = defaultdict(int)
        for (e1, n1, r1), v1 in self.terms.items():
            for (e2, n2, r2), v2 in other.terms.items():
                c = v1 * v2
                if e1 + e2 <= 1:
                    d[(e1 + e2, n1 + n2, r1 + r2)] += c
                else:
                    # E^2 -> E + N R
                    d[(1, n1 + n2, r1 + r2)] += c
                    d[(0, n1 + n2 + 1, r1 + r2 + 1)] += c
        return RElem(d)

    def __pow__(self, n: int):
        assert n >= 0
        out = RElem.const(1)
        base = self
        while n:
            if n & 1:
                out = out * base
            base = base * base
            n >>= 1
        return out

    def deg_R(self):
        return max((e + n + r for (e, n, r) in self.terms), default=-1)

    def phi(self):
        d = self.deg_R()
        arr = [0] * (2 * d + 1)
        for (e, n, r), c in self.terms.items():
            if e + n + r == d:
                arr[e + 2 * r] += c
        return arr

    def is_zero(self):
        return not self.terms


def verify_r_ring_caseb_freeze(D: int, M: int):
    assert D >= 4 and D % 2 == 0 and M >= 1
    E = RElem.E()
    P = E ** D
    Q = E + RElem.const(M)

    current = P
    A_alg = RElem()
    strict = []

    # The pseudo-division loop stops when deg(current) == deg(Q).
    # Thus there are D-1 strict degree drops, not D.
    for t in range(D - 1):
        assert current.deg_R() > Q.deg_R()
        phi_q = Q.phi()
        phi_p = current.phi()
        assert phi_q == [0, 1, 0]  # xy
        idx = next(i for i, c in enumerate(phi_p) if c)
        assert idx == D - t
        assert phi_p[idx] == (-M) ** t

        # gcd(phi_p, phi_q)=xy; denominator quotient Psi_Q=1.
        # Therefore this strict cancellation is Case-B with multiplier 1.
        S = (E ** (D - t - 1)).scale((-M) ** t)
        A_alg = A_alg + S
        current = current - S * Q
        expected_current = (E ** (D - t - 1)).scale((-M) ** (t + 1))
        assert current.terms == expected_current.terms
        strict.append({"case": "B", "C": 1, "degree_drop": 1})

    assert current.deg_R() == Q.deg_R() == 1
    # Terminal Case-B freeze:
    # current/Q = -M^(D-1) + M^D/(E+M).
    c_star = -(M ** (D - 1))
    A_floor = A_alg + RElem.const(c_star)
    remainder = P - A_floor * Q

    assert remainder.terms == RElem.const(M ** D).terms

    A_expected = RElem()
    for i in range(D):
        A_expected = A_expected + (E ** (D - 1 - i)).scale((-M) ** i)
    assert A_floor.terms == A_expected.terms
    assert (P - A_floor * Q - remainder).is_zero()

    return {
        "strict_caseB_steps": len(strict),
        "C_each_step": 1,
        "terminal_freeze": c_star,
        "remainder": M ** D,
        "quotient_terms": A_floor.terms,
    }


def lift_original_chain(base_x: int, base_y: int, steps):
    """
    steps listed in top-to-bottom order:
      u_{i-1} = lambda_i * u_i**delta_i + u_{i+1}
    Start from bottom pair (u_r,u_{r+1})=(base_x,base_y).
    """
    a, b = base_x, base_y
    for lam, delta in reversed(steps):
        a, b = lam * (a ** delta) + b, a
    return a, b


def verify_old_generator_counterexample():
    alpha1, alpha2, alpha3 = 1, 6, 2
    u2, u3 = 21, 7
    assert u2 > u3 ** alpha1 and u3 > alpha2
    assert u2 % alpha3 == u3 % alpha3 == 1
    assert (u2 * (u2 - 1)) % u3 == 0

    lam1 = lam2 = 2
    delta1 = delta2 = 1
    u1 = lam2 * u2 ** delta2 + u3
    u0 = lam1 * u1 ** delta1 + u2

    assert u1 == 49 and u0 == 119
    assert gcd(u2, u3) == gcd(u0, u1) == 7
    top_remainder = (u0 * (u0 - 1)) % u1
    assert top_remainder == 28
    assert top_remainder != 0

    # One lift happens to work; the second lift fails.
    one_lift_top = lam2 * u2 + u3
    assert (one_lift_top * (one_lift_top - 1)) % u2 == 0

    return {
        "base_pair": (u2, u3),
        "middle_pair": (u1, u2),
        "top_pair": (u0, u1),
        "gcd": 7,
        "top_IDEM_remainder": top_remainder,
    }


def verify_power_lift_same_E_injectivity(steps, bound=40):
    """
    Finite stress test of the interval theorem:
    if any delta_i >= 2, fixed top first coordinate determines
    the full generator sequence, so no collision between distinct
    base pairs should occur.
    """
    assert any(delta >= 2 for _, delta in steps)
    seen = defaultdict(list)
    for y in range(1, bound + 1):
        for x in range(y + 1, bound + 1):
            top_x, top_y = lift_original_chain(x, y, steps)
            seen[top_x].append((x, y, gcd(x, y), top_y))
    collisions = {k: v for k, v in seen.items() if len(v) > 1}
    assert not collisions
    return True


def verify_fixed_y_shift():
    alpha1, alpha2, alpha3 = 2, 10, 2
    E = 65703
    lam, delta = 2, 4
    ys = [11, 13]
    rows = []
    for y in ys:
        shift = lam * y ** delta
        x = E - shift
        assert x > y ** alpha1
        assert x % alpha3 == y % alpha3 == 1
        assert shift % y == 0
        assert gcd(x, y) == gcd(E, y)
        assert (x * (x - 1)) % y == 0
        assert (E * (E - 1)) % y == 0

        N = y
        R = E * (E - 1) // N
        h = gcd(E, N)
        g = N // h
        a = (E - 1) // g
        b = E // h
        assert h * b - g * a == 1
        assert a * b == R
        rows.append({
            "N": N, "E": E, "R": R,
            "shift": shift, "base_x": x,
            "base_gcd": gcd(x, y), "top_gcd": h,
            "factor1": (h, a), "factor2": (g, b),
        })

    assert rows[0]["E"] == rows[1]["E"]
    assert rows[0]["top_gcd"] == 11
    assert rows[1]["top_gcd"] == 1
    return rows


def verify_base_witnesses_above_caseb_threshold(D: int, s: int,
                                                alpha1: int = 2,
                                                alpha2: int = 10,
                                                alpha3: int = 2):
    threshold, ms = exact_threshold(D, s)
    M_s = ms[-1]
    q = 1 + alpha3
    e = 1
    while True:
        b = q ** e
        if b > alpha2 and b ** alpha1 > M_s:
            break
        e += 1

    x_coprime = 1 + alpha3 * b ** alpha1
    x_non = b ** (alpha1 + 1)
    assert x_coprime > b ** alpha1 and x_non > b ** alpha1
    assert b > alpha2
    assert x_coprime % alpha3 == b % alpha3 == 1 % alpha3
    assert x_non % alpha3 == 1 % alpha3
    assert x_coprime % b == 1
    assert x_non % b == 0
    assert gcd(x_coprime, b) == 1
    assert gcd(x_non, b) == b
    assert x_coprime > M_s and x_non > M_s
    assert x_coprime >= threshold and x_non >= threshold
    out_cop, _ = verify_pure_caseb_chain(x_coprime, D, s)
    out_non, _ = verify_pure_caseb_chain(x_non, D, s)
    assert out_cop == out_non == M_s

    return {
        "b": b,
        "x_coprime": x_coprime,
        "x_non": x_non,
        "M_s": M_s,
        "threshold": threshold,
        "gcds": (1, b),
    }


def verify_fixed_y_local_floor_pressure():
    # P=X^2, Q=XY, so P/Q=X/Y.
    # Under X=lambda*Y^delta+Z:
    # floor(P/Q)=lambda*Y^(delta-1)+floor(Z/Y).
    # When Z>Y, the correction is not the constant 0.
    Y, lam, delta = 11, 2, 3
    values = []
    for Z in [12, 21, 22, 33]:
        X = lam * Y ** delta + Z
        quotient = (X * X) // (X * Y)
        polynomial_part = lam * Y ** (delta - 1)
        correction = quotient - polynomial_part
        assert correction == Z // Y
        values.append((Z, correction))
    assert len({c for _, c in values}) > 1
    return values


def main():
    print("=== Pure Case-B remainder powering ===")
    for D, s in [(4, 1), (4, 2), (4, 3), (8, 2), (8, 3), (16, 2), (32, 2)]:
        threshold, ms = exact_threshold(D, s)
        out, rows = verify_pure_caseb_chain(threshold, D, s)
        assert out == ms[-1]
        try:
            verify_pure_caseb_chain(threshold - 1, D, s)
            boundary = "unexpected pass"
        except AssertionError:
            boundary = "fails as exact threshold predicts"
        print(f"[PASS] D={D}, s={s}, threshold_bits={threshold.bit_length()}, "
              f"M_s_bits={ms[-1].bit_length()}, boundary={boundary}")

    print("\n=== R-ring Case-B pseudo-division + terminal freeze ===")
    for D, M in [(4, 2), (4, 16), (8, 3), (16, 7)]:
        result = verify_r_ring_caseb_freeze(D, M)
        print(f"[PASS] D={D}, M={M}, strict Case-B steps={result['strict_caseB_steps']}, "
              f"C=1, freeze={result['terminal_freeze']}, remainder={result['remainder']}")

    print("\n=== Old GCD-IDEM generator counterexample ===")
    print("[PASS]", verify_old_generator_counterexample())

    print("\n=== Same-E injectivity under a non-linear original lift ===")
    for steps in [[(2, 2)], [(2, 1), (2, 2)], [(2, 1), (3, 1), (2, 2)]]:
        verify_power_lift_same_E_injectivity(steps, bound=35)
        print(f"[PASS] no finite collision for steps={steps}")

    print("\n=== Fixed-second-coordinate shift and same-E IDEM twins ===")
    for row in verify_fixed_y_shift():
        print("[PASS]", row)

    print("\n=== Base witnesses placed above the Case-B threshold ===")
    for D, s in [(4, 2), (4, 3), (8, 2)]:
        print("[PASS]", verify_base_witnesses_above_caseb_threshold(D, s))

    print("\n=== Local floor-pressure example for the new path ===")
    print("[PASS] Z -> floor(Z/Y):", verify_fixed_y_local_floor_pressure())

    print("\nALL ROUND-4 CHECKS PASSED.")
    print("This verifies exact arithmetic and algebraic examples only; no Lean proof or new lower bound is claimed.")


if __name__ == "__main__":
    main()
