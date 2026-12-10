"""Regression tests for mathematical counterexamples identified in repair/theorem-4-2.

These tests do not prove a lower bound. They prevent reintroducing two false claims:
(1) a universal N^(1/3)-1 separation for same-N IDEM pairs;
(2) the original six-factor scale assignment with each factor >= 2^(n/6)
    while also requiring N < 2^n.
"""
from math import gcd


def test_same_N_unit_gap_infinite_family():
    # Every odd m >= 3 gives two positive SL_2(Z) matrices with the same N=2m
    # and E-values differing by exactly one.
    for m in range(5, 1000, 2):
        M1 = (m, 2, (m - 1) // 2, 1)
        M2 = (2, m, 1, (m + 1) // 2)
        h1, g1, a1, b1 = M1
        h2, g2, a2, b2 = M2
        assert h1 * b1 - g1 * a1 == 1
        assert h2 * b2 - g2 * a2 == 1
        assert min(h1, g1, a1, b1, h2, g2, a2, b2) > 0
        N1, E1 = h1 * g1, h1 * b1
        N2, E2 = h2 * g2, h2 * b2
        assert N1 == N2 == 2 * m
        assert abs(E1 - E2) == 1
        assert 1 < N1 ** (1 / 3) - 1  # The claimed lower bound exceeds 1 for N1 > 8


def test_original_six_way_scale_is_inconsistent():
    # For positive M1,M2 and K>=1, N=gh >= X1^2 U2 V2 K^2.
    # If X1,U2,V2,K >= 2^(n/6), then N >= 2^n, contradicting N < 2^n.
    for n in range(6, 180, 6):
        x1 = u2 = v2 = k = 1 << (n // 6)
        lower_bound_N = x1 * x1 * u2 * v2 * k * k
        assert lower_bound_N == 1 << n


if __name__ == "__main__":
    test_same_N_unit_gap_infinite_family()
    test_original_six_way_scale_is_inconsistent()
    print("PASS: same-N unit-gap counterexample and scale contradiction regressions")
