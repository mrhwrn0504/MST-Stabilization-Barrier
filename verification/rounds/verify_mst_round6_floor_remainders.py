#!/usr/bin/env python3
"""Exact-integer verifier for MST Round 6.

Checks:
- M1, M2, S(K) determinant and row/column-sum identities.
- Four exact floor-remainder identities.
- The two diagonal-swap IDEM twins and their different gcds.
- The extracted external multiples Vh, Va, Ug, Ub.
- The shifted GCD relations and reconstruction of N,E,R.
- A sample with common four-route CF prefix.

This is a computational verifier, not a proof of any computation-tree lower bound.
"""
from math import gcd
from random import Random


def row_sum_matrix(x, y):
    """Positive SL2(Z) matrix with row sums x,y; assumes gcd(x,y)=1."""
    assert x > 1 and y > 1 and gcd(x, y) == 1
    u = next(u for u in range(1, x) if (u * y - 1) % x == 0)
    v = (u * y - 1) // x
    M = ((u, x - u), (v, y - v))
    assert M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1
    assert sum(M[0]) == x and sum(M[1]) == y
    assert min(M[0] + M[1]) > 0
    return M


def transpose(M):
    return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))


def matmul(A, B):
    return (
        (
            A[0][0] * B[0][0] + A[0][1] * B[1][0],
            A[0][0] * B[0][1] + A[0][1] * B[1][1],
        ),
        (
            A[1][0] * B[0][0] + A[1][1] * B[1][0],
            A[1][0] * B[0][1] + A[1][1] * B[1][1],
        ),
    )


def det(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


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
    M1 = row_sum_matrix(X, Y)
    M2 = transpose(row_sum_matrix(U, V))
    S = ((2 * K, 2 * K - 1), (2 * K + 1, 2 * K))
    assert det(M1) == det(M2) == det(S) == 1
    assert M1[0][0] + M1[0][1] == X
    assert M1[1][0] + M1[1][1] == Y
    assert M2[0][0] + M2[1][0] == U
    assert M2[0][1] + M2[1][1] == V

    M = matmul(matmul(M1, S), M2)
    h, g = M[0]
    a, b = M[1]
    assert det(M) == 1
    assert min(h, g, a, b) > 0

    N, E, R = h * g, h * b, a * b
    assert E * E - E == N * R

    # Four exact matrix identities.
    assert V * h - U * g == X
    assert V * a - U * b == Y
    assert X * b - Y * g == V
    assert X * a - Y * h == U

    return M1, M2, M, (h, g, a, b), (N, E, R)


def verify_floor_extraction(X, Y, U, V, K):
    _, _, M, (h, g, a, b), (N, E, R) = build_family(X, Y, U, V, K)

    assert X >= 2 and Y >= 2
    assert 0 < V * h < N
    assert 0 < U * b < R
    assert 0 < U * g < N
    assert 0 < V * a < R

    q1 = (X * E * E) // N
    q2 = (Y * E * E) // R
    q3 = (X * (E - 1) ** 2) // N
    q4 = (Y * (E - 1) ** 2) // R

    A = X * E * E - N * q1
    D = (q2 + 1) * R - Y * E * E
    C = (q3 + 1) * N - X * (E - 1) ** 2
    B = Y * (E - 1) ** 2 - R * q4

    assert (A, B, C, D) == (V * h, V * a, U * g, U * b)
    assert gcd(A, B) == V
    assert gcd(C, D) == U

    P = X * B - Y * A
    assert P == U * V
    assert A - C == X
    assert B - D == Y

    # Reconstruction from the extracted multiples.
    assert A * C % P == 0
    assert A * D % P == 0
    assert B * D % P == 0
    assert A * C // P == N
    assert A * D // P == E
    assert B * D // P == R

    # Diagonal-swap twin.
    N2, E2, R2 = b * g, h * b, a * h
    assert E2 == E
    assert E2 * E2 - E2 == N2 * R2
    assert gcd(N, E) == h
    assert gcd(N2, E2) == b

    return M, (A, B, C, D, P), (N, E, R), (N2, E2, R2)


def check_explicit_sample():
    X, Y, U, V, K = 30, 23, 79, 103, 2
    M1, M2, M, (h, g, a, b), (N, E, R) = build_family(X, Y, U, V, K)
    _, (A, B, C, D, P), I1, I2 = verify_floor_extraction(X, Y, U, V, K)

    assert M1 == ((17, 13), (13, 10))
    assert M2 == ((56, 73), (23, 30))
    assert M == ((9817, 12799), (7529, 9816))
    assert I1 == (125647783, 96363672, 73904664)
    assert I2 == (125634984, 96363672, 73912193)
    assert (A, B, C, D, P) == (1011151, 775487, 1011121, 775464, 8137)
    assert six_floors(*I1) == six_floors(*I2) == (1, 0, 1, 0, 1, 0)

    routes = [
        cf(h, a),
        cf(g, b),
        cf(g, h),
        cf(b, a),
    ]
    assert all(common_prefix_len(routes[0], r) >= 4 for r in routes[1:])
    assert [1, 3, 3, 2] == routes[0][:4]
    return routes


def check_randomized(trials=1000, seed=20261212):
    rng = Random(seed)
    # Distinct primes ensure gcd(XY,UV)=1 in the tested cases.
    primes = [
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
        113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    ]
    for _ in range(trials):
        X, Y, U, V = rng.sample(primes, 4)
        K = rng.randint(1, 40)
        verify_floor_extraction(X, Y, U, V, K)


def check_minimal_multiplier_sample():
    """Check the exact divisibility-triggered degree drop numerically."""
    X, Y, U, V = 30, 23, 79, 103
    for K in (100, 500, 2000):
        _, _, _, (h, g, a, b), (N, E, R) = build_family(X, Y, U, V, K)
        for t in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 30, 46, 60):
            remN = t * E * E - N * ((t * E * E) // N)
            remR = ((t * E * E) // R + 1) * R - t * E * E
            remN2 = (((t * (E - 1) ** 2) // N) + 1) * N - t * (E - 1) ** 2
            remR2 = t * (E - 1) ** 2 - R * ((t * (E - 1) ** 2) // R)

            if t % X == 0:
                assert remN == (t // X) * V * h
                assert remN2 == (t // X) * U * g
            if t % Y == 0:
                assert remR == (t // Y) * U * b
                assert remR2 == (t // Y) * V * a


if __name__ == "__main__":
    check_explicit_sample()
    check_randomized(1000)
    check_minimal_multiplier_sample()
    print("PASS: sample, 1,000 randomized exact checks, and minimal-multiplier tests.")
