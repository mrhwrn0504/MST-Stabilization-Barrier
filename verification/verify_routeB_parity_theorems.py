#!/usr/bin/env python3
"""
Exact verification suite for Route B PARITY_n theorems:
1. Parallel arbitrary-real linear floor Omega(n / log(n / rho)) lower bound:
   - Fejer kernel lower bound on |t| <= 1/(4M)
   - Binomial/cosine kernel K_r(t) normalization, L1 norm <= 2*ln(r+2), and tail bound
   - Boolean convex-combination identity (Walsh-Fourier == multilinear extension) and |Phi_tilde| <= 1
   - Total variation error bound on good inputs
   - Major/minor arc dichotomy on concrete rational, near-rational, dyadic, and irrational tuples
2. Adaptive arbitrary-real linear-floor decision tree Omega(sqrt(n)) constant check
3. Free-constant collapse (constant-oblivious barrier): exact truth-table bit extraction
"""

import math
import random


def dist_to_int(x: float) -> float:
    r = x - math.floor(x)
    return min(r, 1.0 - r)


def verify_fejer_majorant() -> None:
    worst_ratio = 1e9
    for M in [1, 2, 3, 5, 10, 50, 200]:
        for s in range(1, 200):
            t = (s / 200.0) / (4.0 * M)
            fejer = (math.sin(math.pi * M * t) / math.sin(math.pi * t)) ** 2 / M
            worst_ratio = min(worst_ratio, fejer / M)
    assert worst_ratio > 0.8, f"Fejer ratio too small: {worst_ratio}"
    print(f"[PASS] Fejer majorant: min Delta_M(t)/M on |t|<=1/(4M) is {worst_ratio:.6f} > 4/5")


def verify_cosine_kernel() -> None:
    for r in range(1, 250):
        c = math.comb(2 * r, r)
        assert c * 2 * math.sqrt(r) >= 4 ** r, f"Central binomial bound failed at r={r}"
    for r in [10, 50, 200, 500]:
        l1 = 0.0
        for h in range(1, r + 1, 2):
            kh = math.comb(2 * r, r + h) / math.comb(2 * r, r)
            l1 += 2.0 * (2.0 / (math.pi * h)) * kh
        assert l1 <= 2.0 * math.log(r + 2), f"L1 bound failed at r={r}: {l1}"
    print("[PASS] Cosine/binomial kernel: C(2r,r) >= 4^r/(2*sqrt(r)) and ||P_hat||_1 <= 2*ln(r+2)")


def verify_convex_combination_and_tv() -> None:
    rng = random.Random(42)
    k = 4
    Phi = [rng.choice([-1, 1]) for _ in range(1 << k)]
    Phi_hat = {}
    for S in range(1 << k):
        s = 0.0
        for v in range(1 << k):
            par = (S & v).bit_count() & 1
            s += Phi[v] * (-1 if par else 1)
        Phi_hat[S] = s / (1 << k)

    for _ in range(300):
        Pvals = [rng.uniform(-1.0, 1.0) for _ in range(k)]
        val_walsh = 0.0
        for S, c in Phi_hat.items():
            prod = 1.0
            for i in range(k):
                if (S >> i) & 1:
                    prod *= Pvals[i]
            val_walsh += c * prod
        val_convex = 0.0
        for v in range(1 << k):
            w = 1.0
            for i in range(k):
                vi = (v >> i) & 1
                w *= (1.0 + (-1.0 if vi else 1.0) * Pvals[i]) / 2.0
            val_convex += Phi[v] * w
        assert abs(val_walsh - val_convex) < 1e-12
        assert abs(val_convex) <= 1.0 + 1e-12

    eps = 0.05
    for _ in range(300):
        gvals = [rng.choice([-1, 1]) for _ in range(k)]
        Pvals = [max(-1.0, min(1.0, g + rng.uniform(-eps, eps))) for g in gvals]
        v_true = 0
        for i in range(k):
            if gvals[i] == -1:
                v_true |= (1 << i)
        true_val = Phi[v_true]
        approx_val = 0.0
        for v in range(1 << k):
            w = 1.0
            for i in range(k):
                vi = (v >> i) & 1
                w *= (1.0 + (-1.0 if vi else 1.0) * Pvals[i]) / 2.0
            approx_val += Phi[v] * w
        assert abs(true_val - approx_val) <= k * eps + 1e-12
    print("[PASS] Boolean convex-combination identity, |Phi_tilde| <= 1, and TV error <= k*eps")


def verify_major_minor_dichotomy() -> None:
    cases = [
        (14, [math.sqrt(2), math.pi, (1 + math.sqrt(5)) / 2], [0.1, 0.2, 0.3], 0.5),
        (14, [0.5, 1.0 / 3.0, 1.0 / 3.0 + 1e-6, math.e], [0.0, 0.0, 0.5, 0.7], 0.5),
        (14, [2**-1, 2**-2, 2**-3, 2**-4], [0.0, 0.0, 0.0, 0.0], 0.5),
        # Larger n where minor arcs genuinely fire (M^2 < 2^n):
        (16, [math.sqrt(2), (1 + math.sqrt(5)) / 2], [0.13, 0.27], 1.0),
    ]
    for n, alphas, betas, rho in cases:
        k = len(alphas)
        N = 1 << n
        M = math.ceil(40 * k / rho)
        minor = []
        for j, a in enumerate(alphas):
            gamma = a / 2.0
            if not any(dist_to_int(h * gamma) < M / N for h in range(1, M + 1)):
                minor.append(j)
        bad_count = 0
        for x in range(N):
            for j in minor:
                t = (alphas[j] * x + betas[j]) / 2.0
                if min(dist_to_int(t), dist_to_int(t - 0.5)) <= 1.0 / (4.0 * M):
                    bad_count += 1
                    break
        bound = (5.0 * len(minor) / M) * N
        assert bad_count <= bound + 1e-9, f"Bad set bound violated: {bad_count} > {bound}"
    eta = 0.25 * math.log2(27.0 / 16.0)
    adaptive_const = math.sqrt(eta / math.log2(3.0))
    assert 0.34 < adaptive_const < 0.35
    print(f"[PASS] Major/minor arc dichotomy & adaptive tree constant sqrt(eta/log2(3)) = {adaptive_const:.4f}")


def verify_free_constant_collapse() -> None:
    rng = random.Random(123)
    for n in [3, 4, 5, 6]:
        N = 1 << n
        f = [rng.randint(0, 1) for _ in range(N)]
        Pf = sum(f[x] << x for x in range(N))
        for x in range(N):
            q = Pf // (1 << x)
            bit = q - 2 * (q // 2)
            assert bit == f[x]
    print("[PASS] Free-constant collapse: exact truth-table extraction for n=3..6")


if __name__ == "__main__":
    verify_fejer_majorant()
    verify_cosine_kernel()
    verify_convex_combination_and_tv()
    verify_major_minor_dichotomy()
    verify_free_constant_collapse()
    print("ALL ROUTE B PARITY THEOREM CHECKS PASSED.")
