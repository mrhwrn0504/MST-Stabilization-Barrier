#!/usr/bin/env python3
"""Exact-integer check for the 2026-12-13 nested CRT same-first-coordinate candidate.
This verifies the base construction only, not a common-path lemma or lower bound.
"""
from math import gcd


def idem_from_xy(x: int, y: int):
    assert x > y > 0
    assert x * (x - 1) % y == 0
    R = x * (x - 1) // y
    h = gcd(x, y)
    g = y // h
    B = x // h
    A = (x - 1) // g
    assert h * B - g * A == 1
    N, E = y, x
    assert E * E - E == N * R
    assert N * 1**2 + (2 * E - 1) * 1 + R == (h + A) * (g + B)
    return N, E, R, h, A, g, B


def main():
    a, t, alpha1, alpha2 = 2, 5, 2, 10
    p, q = 1 + t * a, 1 + (t + 1) * a
    assert gcd(p, q) == 1
    assert p % a == q % a == 1
    x = 20515
    assert x % p == 0 and x % q == 1 and x % a == 1
    assert x > (p * q) ** alpha1
    assert q > alpha2 and p * q > alpha2
    left = idem_from_xy(x, q)
    right = idem_from_xy(x, p * q)
    assert left[1] == right[1] == x
    assert left[4] == right[4] == (x - 1) // q
    assert left[3] == 1 and right[3] == p
    assert q * (x - 1) % q == 0
    assert (p * q) | (x * (x - 1))
    print("PASS: p,q coprime and both congruent 1 mod a")
    print("PASS: CRT conditions and power separation")
    print("PASS: same E, different gcd values")
    print("left IDEM:", left[:3], "factors:", (left[3], left[4]), (left[5], left[6]))
    print("right IDEM:", right[:3], "factors:", (right[3], right[4]), (right[5], right[6]))
    print("LIMIT: no common-path theorem; no lower bound")


if __name__ == "__main__":
    main()
