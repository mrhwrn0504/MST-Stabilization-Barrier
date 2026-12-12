#!/usr/bin/env python3
"""Exact-integer sanity checks for the R-ring Case-B / exact-division chain.

This script checks the arithmetic identities on Fibonacci SL_2 IDEM inputs.
It is not a proof assistant and does not count Model-B operations.
"""

from math import log2


def fib(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def fibonacci_idem(m: int):
    assert m >= 2
    h = fib(2 * m + 1)
    g = fib(2 * m)
    a = fib(2 * m)
    b = fib(2 * m - 1)
    assert h * b - g * a == 1
    N, E, R = g * h, h * b, a * b
    assert E * E - E == N * R
    assert 0 < E < N
    return h, g, a, b, N, E, R


def run_chain(E: int, D: int, s: int):
    assert D >= 4 and D % 2 == 0 and s >= 1
    M = 2
    history = []

    for j in range(s):
        # The exact sufficient condition for this stage.
        assert E > M**D

        Q = E**D // (E + M)
        B = Q // (E * E)
        Rem = Q - E * E * B
        assert E > M

        # Closed forms for the two Case-B floors.
        Q_poly = sum(((-M) ** i) * E ** (D - 1 - i) for i in range(D))
        B_poly = sum(((-M) ** i) * E ** (D - 3 - i) for i in range(D - 2))
        Rem_poly = M ** (D - 2) * (E - M)

        assert Q == Q_poly
        assert B == B_poly
        assert Rem == Rem_poly
        assert 0 < Rem < E * E
        assert Rem % (E - M) == 0

        M_next = Rem // (E - M)
        assert M_next == M ** (D - 2)

        history.append({
            "stage": j,
            "M": M,
            "Q": Q,
            "B": B,
            "remainder": Rem,
            "M_next": M_next,
        })
        M = M_next

    return M, history


def main():
    # Small transparent example: D=4, s=2, M: 2 -> 4 -> 16.
    h, g, a, b, N, E, R = fibonacci_idem(4)
    M_s, hist = run_chain(E, D=4, s=2)
    assert (h, g, a, b) == (34, 21, 21, 13)
    assert (N, E, R) == (714, 442, 273)
    assert M_s == 16
    assert E > hist[-1]["M"] ** 4 == 256
    print("Small IDEM witness:", (N, E, R), "input_bits=", max(N, E, R).bit_length())
    for row in hist:
        print("  stage", row["stage"], "M:", row["M"], "->", row["M_next"])

    # Larger sanity check: D=8, s=3, output M_3=2^216 (217 bits).
    h, g, a, b, N, E, R = fibonacci_idem(105)
    M_s, hist = run_chain(E, D=8, s=3)
    assert M_s == 2 ** 216
    assert max(N, E, R).bit_length() == 290
    print("Large IDEM witness:", "m=105", "input_bits=", max(N, E, R).bit_length())
    print("  E_bits=", E.bit_length(), "M_s_bits=", M_s.bit_length())
    for row in hist:
        print("  stage", row["stage"], "M_bits:", row["M"].bit_length(),
              "->", row["M_next"].bit_length())

    # Verify the auxiliary primitive Case-B identity floor(E^3/N)=R(E+1).
    assert E < N
    assert E**3 // N == R * (E + 1)
    assert E**3 % N == E
    print("  auxiliary floor(E^3/N)=R(E+1): PASS")
    print("All exact-integer checks passed.")


if __name__ == "__main__":
    main()
