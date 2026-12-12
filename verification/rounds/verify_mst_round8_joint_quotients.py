#!/usr/bin/env python3
"""Exact verifier for MST Round 8 joint quotient identities.

Uses only the Python standard library.

Checks:
1. The two-step reversed-quotient identity on 1,000 random rational
   polynomial pairs, including arbitrary 0/1 floor corrections.
2. A high-weight divisor-dependency chain:
       q_0=(x+1)^d,
       q_{i+1}=floor(x^(2 deg(q_i)+1)/q_i)
   on one common sufficiently-large integer input.
3. The degree, next-to-leading coefficient, pseudo-division weight,
   and coefficient-height data of the chain.

This is not a proof of the MST factorization lower bound.
"""
from fractions import Fraction
from math import comb, log2
import random


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(a, b):
    n = max(len(a), len(b))
    c = [Fraction(0) for _ in range(n)]
    for i, v in enumerate(a):
        c[i] += v
    for i, v in enumerate(b):
        c[i] += v
    return trim(c)


def sub(a, b):
    return add(a, [-v for v in b])


def mul(a, b):
    c = [Fraction(0) for _ in range(len(a) + len(b) - 1)]
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            c[i + j] += av * bv
    return trim(c)


def divmod_poly(a, b):
    a = [Fraction(v) for v in trim(a)]
    b = [Fraction(v) for v in trim(b)]
    if b == [0]:
        raise ZeroDivisionError
    r = a[:]
    q = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    while r != [0] and len(r) >= len(b):
        k = len(r) - len(b)
        c = r[-1] / b[-1]
        q[k] += c
        for j, bj in enumerate(b):
            r[k + j] -= c * bj
        r = trim(r)
    return trim(q), trim(r)


def reverse_normalized(p):
    p = trim(p)
    lc = p[-1]
    return [Fraction(v) / lc for v in reversed(p)]


def trunc_series(a, m):
    return list(a[:m]) + [Fraction(0)] * max(0, m - len(a))


def inverse_series(a, m):
    a = trunc_series(a, m)
    assert a[0] == 1
    b = [Fraction(0)] * m
    b[0] = Fraction(1)
    for n in range(1, m):
        b[n] = -sum(a[j] * b[n - j] for j in range(1, n + 1))
    return b


def multiply_series(a, b, m):
    c = [Fraction(0)] * m
    for i in range(min(len(a), m)):
        for j in range(min(len(b), m - i)):
            c[i + j] += a[i] * b[j]
    return c


def divide_series(a, b, m):
    return multiply_series(trunc_series(a, m), inverse_series(b, m), m)


def check_joint_identity(P, Q, eps, P_next, eps_next):
    S, _ = divmod_poly(P, Q)
    q = sub(S, [Fraction(eps)])
    e = (len(P) - 1) - (len(Q) - 1)
    assert len(q) - 1 == e

    T, _ = divmod_poly(P_next, q)
    q_next = sub(T, [Fraction(eps_next)])
    e_next = (len(P_next) - 1) - (len(q) - 1)
    assert len(q_next) - 1 == e_next

    m = min(e, e_next)
    Q_star = reverse_normalized(Q)
    Q_next2_star = reverse_normalized(q_next)
    P_star = reverse_normalized(P)
    P_next_star = reverse_normalized(P_next)

    rhs = multiply_series(
        trunc_series(Q_star, m),
        divide_series(P_next_star, P_star, m),
        m,
    )
    return trunc_series(Q_next2_star, m) == rhs


def weighted_norm(p, rho):
    p = trim_series(p)
    return sum(abs(Fraction(c)) * (rho ** j) for j, c in enumerate(p))


def trim_series(p):
    # Keep the constant coefficient even when all higher coefficients vanish.
    return trim([Fraction(c) for c in p])


def random_innovation_tests(trials=1000, seed=20261213):
    rng = random.Random(seed)
    rho = Fraction(1, 1000)
    rho_next = rho / 2
    checked = 0

    for _ in range(trials):
        d = rng.randint(1, 7)
        e = rng.randint(1, 9)
        Q = [rng.randint(-5, 5) for _ in range(d)] + [1]
        P = [rng.randint(-5, 5) for _ in range(d + e)] + [1]
        S, _ = divmod_poly(P, Q)
        if len(S) - 1 != e:
            continue

        eps = rng.randint(0, 1)
        q = sub(S, [Fraction(eps)])

        P_star = reverse_normalized(P)
        Q_star = reverse_normalized(Q)
        q_star = reverse_normalized(q)

        eta = weighted_norm(sub(P_star, [Fraction(1)]), rho)
        delta = weighted_norm(sub(Q_star, [Fraction(1)]), rho)
        delta_next = weighted_norm(sub(q_star, [Fraction(1)]), rho_next)

        assert delta < 1
        bound = (delta + eta) / (1 - delta) + rho_next ** e
        assert delta_next <= bound
        checked += 1

    assert checked >= 900
    return checked


def random_identity_tests(trials=1000, seed=20261212):
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        d = rng.randint(1, 7)
        e = rng.randint(1, 9)
        Q = [rng.randint(-5, 5) for _ in range(d)] + [1]
        P = [rng.randint(-5, 5) for _ in range(d + e)] + [1]
        S, _ = divmod_poly(P, Q)
        if len(S) - 1 != e:
            continue

        eps = rng.randint(0, 1)
        q = sub(S, [Fraction(eps)])
        e_next = rng.randint(1, 9)
        P_next = [rng.randint(-5, 5) for _ in range((len(q) - 1) + e_next)] + [1]
        eps_next = rng.randint(0, 1)

        assert check_joint_identity(P, Q, eps, P_next, eps_next)
        checked += 1

    assert checked >= 900
    return checked


def to_int_poly(p):
    out = []
    for c in p:
        c = Fraction(c)
        assert c.denominator == 1
        out.append(int(c))
    return trim(out)


def eval_poly(p, x):
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def analytic_coefficient_height_bound(d, r):
    # From the weighted-norm proof in the report:
    # H <= (d+r) * (r + log2(1000*d*(r+1))) + O(1).
    return int((d + r) * (r + log2(1000 * d * (r + 1))) + 4)


def high_weight_chain(d, r):
    assert d >= 2
    q = [comb(d, k) for k in range(d + 1)]
    rows = []
    thresholds = []

    for i in range(r):
        di = len(q) - 1
        dividend_degree = 2 * di + 1
        P = [0] * dividend_degree + [1]  # x^(2*di+1)

        S, R = divmod_poly(P, q)
        S = to_int_poly(S)
        R = to_int_poly(R)

        # For large positive x, R/Q is in (-1,1).
        # Its eventual sign is the sign of the leading coefficient of R.
        eps = 1 if R != [0] and R[-1] < 0 else 0
        q_next = S[:]
        q_next[0] -= eps
        q_next = trim(q_next)

        assert len(q_next) - 1 == di + 1
        assert q[di - 1] != 0
        assert q_next[di] == -q[di - 1]

        # Leading-term gap ell=1, hence w=1+(2*di+1-di)=di+2.
        w = di + 2
        A = sum(abs(v) for v in q[:-1])
        B = sum(abs(v) for v in R)
        thresholds.append(2 * (A + B + 1))

        rows.append({
            "index": i,
            "divisor_degree": di,
            "dividend_degree": dividend_degree,
            "ell": 1,
            "weight": w,
            "floor_correction": eps,
            "quotient_coefficient_bits": max(abs(v).bit_length() for v in q_next),
        })
        q = q_next

    # One common integer input makes every floor gate agree with its
    # stabilized polynomial quotient (or quotient minus one).
    x0 = max(thresholds, default=3) + 3
    q = [comb(d, k) for k in range(d + 1)]
    for row in rows:
        di = len(q) - 1
        P_value = x0 ** (2 * di + 1)
        Q_value = eval_poly(q, x0)
        assert Q_value > 0
        actual_floor = P_value // Q_value

        S, R = divmod_poly([0] * (2 * di + 1) + [1], q)
        S = to_int_poly(S)
        R = to_int_poly(R)
        eps = 1 if R != [0] and R[-1] < 0 else 0
        q_next = S[:]
        q_next[0] -= eps
        q_next = trim(q_next)

        assert actual_floor == eval_poly(q_next, x0)
        q = q_next

    log2_weight_product = sum(log2(row["weight"]) for row in rows)
    return rows, x0, log2_weight_product


def main():
    checked = random_identity_tests()
    print(f"PASS: {checked} random formal joint-identity tests.")

    innovation_checked = random_innovation_tests()
    print(f"PASS: {innovation_checked} random weighted-norm innovation tests.")

    for d in (4, 8, 16, 32):
        rows, x0, logw = high_weight_chain(d, 8)
        max_bits = max(row["quotient_coefficient_bits"] for row in rows)
        m = d.bit_length() - 1
        gate_upper_bound = 2 * m + 2 * len(rows) + 3
        analytic_bound = analytic_coefficient_height_bound(d, len(rows))
        assert max_bits <= analytic_bound
        print(
            f"d={d:2d}, r=8, gate_bound={gate_upper_bound:2d}, "
            f"log2(W)={logw:6.2f}, max_coeff_bits={max_bits:3d}, "
            f"analytic_bound={analytic_bound:4d}, "
            f"common_input_bits={x0.bit_length():3d}"
        )

    print("PASS: all high-weight chain floor checks on common inputs.")


if __name__ == "__main__":
    main()
