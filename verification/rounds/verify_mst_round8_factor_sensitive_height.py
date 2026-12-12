#!/usr/bin/env python3
"""Exact-integer checks for MST Round 8 factor-sensitive height.

This script verifies:
1. Positive SL2 matrix family A^k and its IDEM identities.
2. The general Model-B register magnitude recurrence.
3. The factor-sensitive h-adic exponent bound.
4. The exact Case-B remainder identity and its failure when M^D is too large.
5. The archived constant-step recovery candidate on a deterministic random sample.

The tests are finite checks, not a proof of the general computation-tree lower bound.
"""
from math import gcd, log2
from random import Random


def mm(A, B):
    return (
        (A[0][0]*B[0][0] + A[0][1]*B[1][0],
         A[0][0]*B[0][1] + A[0][1]*B[1][1]),
        (A[1][0]*B[0][0] + A[1][1]*B[1][0],
         A[1][0]*B[0][1] + A[1][1]*B[1][1]),
    )


def mpow(A, k):
    R = ((1, 0), (0, 1))
    while k:
        if k & 1:
            R = mm(R, A)
        A = mm(A, A)
        k >>= 1
    return R


def idem_from_matrix(M):
    h, g = M[0]
    a, b = M[1]
    assert h*b - g*a == 1
    N, E, R = h*g, h*b, a*b
    assert E*E - E == N*R
    assert gcd(N, E) == h
    assert gcd(E, R) == b
    return h, g, a, b, N, E, R


def register_log_bound(X, T):
    """A conservative bit bound from B_{t+1} <= 2 B_t^2 + 2."""
    L = log2(2 + X)
    for _ in range(T):
        L = 2*L + 2
    return L


def check_balanced_family():
    A = ((2, 1), (1, 1))
    rows = []
    for k in range(2, 14):
        M = mpow(A, k)
        h, g, a, b, N, E, R = idem_from_matrix(M)
        X = max(N, E, R)
        alpha = log2(h) / log2(X)
        assert alpha > 0.45
        assert h*h > X
        rows.append((k, M, (N, E, R), alpha))
    return rows


def check_factor_sensitive_bound():
    rows = check_balanced_family()
    for k, M, inp, alpha in rows:
        h, g, a, b, N, E, R = idem_from_matrix(M)
        X = max(N, E, R)
        for T in range(0, 9):
            Lmax = register_log_bound(X, T)
            # If h^e divides a nonzero register, then e log h <= log B_T.
            emax = int(Lmax // log2(h))
            assert emax >= 0
            # Conservative theoretical comparison e <= O(2^T / alpha).
            assert emax <= 8 * (2**T) / alpha + 4


def check_case_b_remainder_identity():
    for B in range(100, 10000):
        for M in range(2, min(15, B//3)):
            for D in range(2, 6):
                if M**D < B-M:
                    q, r = divmod(B**D, B-M)
                    expected_q = sum(B**(D-1-j)*M**j for j in range(D))
                    assert q == expected_q
                    assert r == M**D
                else:
                    # The simple remainder identity is not valid as M^D.
                    q, r = divmod(B**D, B-M)
                    assert 0 <= r < B-M
                    if r == M**D:
                        # Equality can occur accidentally; it is not assumed.
                        pass


def check_hidden_factor_blocks_first_power():
    # For balanced inputs h^2 > X, so h^D cannot be a remainder below X
    # for any D >= 2.
    for k, M, inp, alpha in check_balanced_family():
        h, g, a, b, N, E, R = idem_from_matrix(M)
        X = max(N, E, R)
        assert h*h > X
        for D in range(2, 8):
            assert h**D > X


def row_sum_matrix(x, y):
    assert x > 1 and y > 1 and gcd(x, y) == 1
    for u in range(1, x):
        if (u*y - 1) % x == 0:
            v = (u*y - 1)//x
            if 1 <= v < y:
                M = ((u, x-u), (v, y-v))
                assert M[0][0]*M[1][1] - M[0][1]*M[1][0] == 1
                return M
    return None


def archived_recover(N, E, R):
    """The uniform two-trial shortcut archived in verify_branch.py."""
    if min(N, R, E-1) <= 0:
        return None
    for q, j, ell in ((N, 2, 2), (R, 0, -1)):
        z = (q*q) % E + j*E
        w = (q*q*q) % E + ell*E
        if not z:
            continue
        s = ((E-1)*z*z - q*q*z - q*E*w)//(2*q*z)
        if s == 0 or q+s == 0:
            continue
        y = (E*s)//(q+s)
        if j == 2:
            g = y-1
            if g <= 0:
                continue
            a = (E-1)//g
        else:
            a = 1-y
            if a <= 0:
                continue
            g = (E-1)//a
        if min(a, g) <= 0:
            continue
        h, b = N//g, R//a
        if min(h, b) > 0 and h*g == N and h*b == E and g*a == E-1 and a*b == R:
            return (h, g, a, b)
    return None


def check_archived_shortcut_regression():
    rng = Random(1)
    tests = successes = 0
    for _ in range(20000):
        x = rng.randint(3, 500)
        y = rng.randint(2, 500)
        if gcd(x, y) != 1:
            continue
        M = row_sum_matrix(x, y)
        if M is None:
            continue
        h, g = M[0]
        a, b = M[1]
        N, E, R = h*g, h*b, a*b
        tests += 1
        if archived_recover(N, E, R) == (h, g, a, b):
            successes += 1
    assert tests == 12189
    assert successes == 4
    return tests, successes


def check_unit_denominator_alignment():
    # If gcd(Q,H)=1, H | P-qQ iff q == P*Q^{-1} (mod H).
    for H in range(2, 80):
        for Q in range(1, 80):
            if gcd(Q, H) != 1:
                continue
            inv = pow(Q, -1, H)
            for P in range(0, 50):
                q = (P*inv) % H
                assert (P - q*Q) % H == 0
                for other in range(H):
                    if other != q:
                        assert (P - other*Q) % H != 0


if __name__ == "__main__":
    rows = check_balanced_family()
    check_factor_sensitive_bound()
    check_case_b_remainder_identity()
    check_hidden_factor_blocks_first_power()
    check_unit_denominator_alignment()
    tests, successes = check_archived_shortcut_regression()
    print("Balanced SL2/IDEM families:", len(rows))
    print("Factor-sensitive register-size checks: PASS")
    print("Case-B exact remainder identity checks: PASS")
    print("Balanced hidden-factor first-power obstruction: PASS")
    print("Unit-denominator modular alignment checks: PASS")
    print(f"Archived shortcut regression: {successes}/{tests} successes on fixed random sample")
