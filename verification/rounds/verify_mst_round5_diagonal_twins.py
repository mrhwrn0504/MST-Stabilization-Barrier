#!/usr/bin/env python3
"""Exact-integer checks for the MST Round 5 diagonal-swap twin construction.

This script checks algebraic identities only. It does not prove the
synchronized-path lemma, Case-B height bounds, or the BHP prime selection.
"""
from fractions import Fraction
from math import gcd
import random


def matmul(A, B):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0],
         A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0],
         A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def det(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def row_sum_matrix(x, y):
    """Positive SL2(Z) matrix with row sums x,y, for coprime x,y>1."""
    assert x > 1 and y > 1 and gcd(x, y) == 1
    u = next(u for u in range(1, x) if (u * y - 1) % x == 0)
    v = (u * y - 1) // x
    M = ((u, x - u), (v, y - v))
    assert det(M) == 1
    assert sum(M[0]) == x and sum(M[1]) == y
    assert min(M[0] + M[1]) > 0
    return M


def column_sum_matrix_transpose(U, V):
    """Return positive SL2 matrix whose column sums are U,V."""
    return tuple(zip(*row_sum_matrix(U, V)))


def cf(n, d):
    out = []
    while d:
        q, n, d = n // d, d, n % d
        out.append(q)
    return out


def common_prefix_len(a, b):
    k = 0
    for x, y in zip(a, b):
        if x != y:
            break
        k += 1
    return k


def six_floors(N, E, R):
    return (N // E, E // N, E // R, R // E, N // R, R // N)


def build_family(X, Y, U, V, K):
    """Build M1*S(K)*M2 with row sums (X,Y), column sums (U,V)."""
    assert X > Y > 1 and U > 1 and V > 1
    assert gcd(X, Y) == gcd(U, V) == 1
    M1 = row_sum_matrix(X, Y)
    M2 = column_sum_matrix_matrix = column_sum_matrix_transpose(U, V)
    assert det(M1) == det(M2) == 1
    assert M2[0][0] + M2[1][0] == U
    assert M2[0][1] + M2[1][1] == V

    S = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
    assert det(S) == 1
    M = matmul(matmul(M1, S), M2)
    h, g = M[0]
    a, b = M[1]
    assert min(h, g, a, b) > 0
    assert det(M) == 1

    I1 = (h * g, h * b, a * b)
    I2 = (b * g, h * b, a * h)
    N1, E, R1 = I1
    N2, E2, R2 = I2
    assert E == E2
    assert E * E - E == N1 * R1 == N2 * R2

    # GCD outputs for the two twins.
    assert gcd(N1, E) == h
    assert gcd(N2, E) == b
    assert gcd(N1, E - 1) == g
    assert gcd(E, R1) == b
    assert gcd(E - 1, R1) == a
    assert gcd(N2, E - 1) == g
    assert gcd(E, R2) == h
    assert gcd(E - 1, R2) == a

    # Exact ratio identities.
    assert Fraction(g, b) == Fraction(X, Y) - Fraction(V, Y * b)
    assert Fraction(h, a) == Fraction(X, Y) - Fraction(U, Y * a)
    assert Fraction(g, h) == Fraction(V, U) - Fraction(X, h * U)
    assert Fraction(b, a) == Fraction(V, U) - Fraction(Y, a * U)

    # h-b leading-coefficient formula.
    h1, g1 = M1[0]
    a1, b1 = M1[1]
    u1, u2 = M2[0]
    v1, v2 = M2[1]
    C = g1 * u1 - h1 * v1 - b1 * u2 + a1 * v2
    assert h - b == 2 * K * (X * U - Y * V) + C

    return M1, M2, M, I1, I2


def check_explicit_14_prefix_example():
    M = ((4880, 7711), (3089, 4881))
    h, g = M[0]
    a, b = M[1]
    assert det(M) == 1
    I1 = (h * g, h * b, a * b)
    I2 = (b * g, h * b, a * h)
    assert I1 == (37629680, 23819280, 15077409)
    assert I2 == (37637391, 23819280, 15074320)
    assert gcd(I1[0], I1[1]) == 4880
    assert gcd(I2[0], I2[1]) == 4881
    assert six_floors(*I1) == six_floors(*I2) == (1, 0, 1, 0, 2, 0)

    fractions = [
        cf(g, b), cf(h, a), cf(g, h), cf(b, a)
    ]
    assert common_prefix_len(fractions[0], fractions[1]) >= 14
    assert common_prefix_len(fractions[2], fractions[3]) >= 14
    return fractions


def check_parameterized_sample():
    # X/Y = 30/23, preceding convergent V_-/U_- = 13/10.
    X, Y = 30, 23
    Uminus, Vminus = 10, 13
    assert X * Uminus - Y * Vminus == 1

    k = 2
    U = Uminus + (k + 1) * Y
    V = Vminus + (k + 1) * X
    assert (U, V) == (79, 103)
    assert X * U - Y * V == 1

    M1, M2, M, I1, I2 = build_family(X, Y, U, V, K=2)
    assert M1 == ((17, 13), (13, 10))
    assert M2 == ((56, 73), (23, 30))
    assert M == ((9817, 12799), (7529, 9816))
    assert M[0][0] - M[1][1] == 1
    assert six_floors(*I1) == six_floors(*I2) == (1, 0, 1, 0, 1, 0)

    words = [
        cf(M[0][1], M[1][1]),                      # g/b
        cf(M[0][0], M[1][0]),                      # h/a
        cf(M[0][1], M[0][0]),                      # g/h
        cf(M[1][1], M[1][0]),                      # b/a
    ]
    assert all(common_prefix_len(words[0], w) >= 4 for w in words[1:])
    return M, I1, I2, words


def check_shears():
    h, g, a, b = 14, 11, 19, 15
    assert h * b - g * a == 1
    N, E, R = h * g, h * b, a * b
    lam, delta = 2, 1

    # Top-row shear: changes gcd(N,E) from h to h+lambda*a.
    t = lam * (R ** (delta - 1))
    ht, gt, at, bt = h + t * a, g + t * b, a, b
    Nt, Et, Rt = ht * gt, ht * bt, at * bt
    assert Et == E + lam * (R ** delta)
    assert Nt == N + 2 * lam * (R ** (delta - 1)) * E \
        + lam**2 * (R ** (2 * delta - 1)) - lam * (R ** (delta - 1))
    assert Rt == R
    assert gcd(Nt, Et) == ht

    # Bottom-row shear: preserves gcd(N,E).
    s = lam * (N ** (delta - 1))
    hb, gb, ab, bb = h, g, a + s * h, b + s * g
    Nb, Eb, Rb = hb * gb, hb * bb, ab * bb
    assert Nb == N
    assert Eb == E + lam * (N ** delta)
    assert Rb == R + 2 * lam * (N ** (delta - 1)) * E \
        + lam**2 * (N ** (2 * delta - 1)) - lam * (N ** (delta - 1))
    assert gcd(Nb, Eb) == h


def randomized_identity_checks(trials=1000):
    for _ in range(trials):
        Y = random.randint(10, 500)
        X = random.randint(Y + 1, 2 * Y)
        if gcd(X, Y) != 1:
            continue

        Uminus = next(u for u in range(1, Y) if (X * u - 1) % Y == 0)
        Vminus = (X * Uminus - 1) // Y
        assert Vminus > 0

        k = random.randint(2, 10)
        U = Uminus + (k + 1) * Y
        V = Vminus + (k + 1) * X
        assert X * U - Y * V == 1

        K = random.randint(2, 100)
        build_family(X, Y, U, V, K)


if __name__ == "__main__":
    check_explicit_14_prefix_example()
    check_parameterized_sample()
    check_shears()
    randomized_identity_checks()
    print("PASS: exact algebraic, gcd, ratio, floor, CF-prefix, and shear checks.")
