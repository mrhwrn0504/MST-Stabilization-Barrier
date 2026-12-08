"""
Round-2 Step 1 Diagnostic Probe:
Testing Anti-Entanglement / Rank-1 & Dyadic-Shift Rigidity on f=1,2,3 balanced huge Model B floors.
Checks:
  1. Full singular-value spectrum & stable rank ||M||_F^2 / ||M||_2^2 of balanced floors vs PARITY_n.
  2. Multi-scale dyadic autocorrelation vector (Delta_0, ..., Delta_{n-1}) for balanced floors & rational combinations.
  3. Can ANY post-floor polynomial/mod-2 combination of (x, r_1, r_2) recover nontrivial correlation
     with ANY rank-1 function u(x_H)*v(x_L) or with PARITY_n? (Operator norm ||M||_2 / sqrt(N) test!)
"""
import math
import numpy as np


def parity_sign_arr(xs: np.ndarray) -> np.ndarray:
    return np.array([1.0 - 2.0 * (int(x).bit_count() & 1) for x in xs], dtype=np.float64)


def dyadic_deltas(arr: np.ndarray, n_bits: int) -> np.ndarray:
    N = len(arr)
    idx = np.arange(N)
    out = np.empty(n_bits, dtype=np.float64)
    for k in range(n_bits):
        idx0 = idx[(idx & (1 << k)) == 0]
        out[k] = float(np.mean(arr[idx0] * arr[idx0 | (1 << k)]))
    return out


def svd_profile(arr: np.ndarray, n_bits: int):
    half = 1 << (n_bits // 2)
    mat = arr.reshape(half, half)
    sv = np.linalg.svd(mat, compute_uv=False)
    # Max correlation with ANY rank-1 +-1 matrix u(x_H)*v(x_L) is bounded by ||M||_2 / half!
    # (Indeed, <u v^T, M> / half^2 <= ||u||_2 ||v||_2 ||M||_2 / half^2 = ||M||_2 / half.)
    op_norm_bound = float(sv[0] / half)
    stable_rank = float(np.sum(sv ** 2) / (sv[0] ** 2))
    eff_rank = int(np.sum(sv > 1e-6))
    return op_norm_bound, stable_rank, eff_rank, sv[:5]


n = 12
N = 1 << n
base = 1 << n
xs = np.arange(base, base + N, dtype=np.int64)

f_par = parity_sign_arr(xs)
f_fl3 = np.array([1.0 - 2.0 * ((int(x) // 3) & 1) for x in xs])

# Construct balanced huge floors:
# 1) y1 = floor(x^2 / (3x+1)), r1 = x^2 mod (3x+1)
# 2) r1_4 = x^4 mod (3x+1), r2 = x^3 mod r1_4
# 3) r2_quad = floor(x^3 / (3x+1)) mod (x^2 + 1) ... wait, let's test several natural 1-floor & 2-floor gadgets!
y1_sq_mod2 = np.empty(N)
r1_sq_msb = np.empty(N)
y1_4_mod2 = np.empty(N)
r2_msb = np.empty(N)
r2_lsb = np.empty(N)
y2_lsb = np.empty(N)
# Also test a 2-floor gadget with SMALL intermediate quotient? No, balanced huge:
# y1 = floor((x^2 + x) / (2x + 3)), y2 = floor((y1^2 + x) / (r1 + 1))
y2_bal_lsb = np.empty(N)
y2_bal_msb = np.empty(N)

for i, xv in enumerate(xs):
    x = int(xv)
    q0 = 3 * x + 1
    y1, r1 = divmod(x * x, q0)
    y1_sq_mod2[i] = 1.0 - 2.0 * (y1 & 1)
    r1_sq_msb[i] = 1.0 - 2.0 * (1 if 2 * r1 >= q0 else 0)

    y1_4, r1_4 = divmod(x ** 4, q0)
    y1_4_mod2[i] = 1.0 - 2.0 * (y1_4 & 1)
    v1 = r1_4 if r1_4 > 0 else 1
    y2, r2 = divmod(x ** 3, v1)
    r2_msb[i] = 1.0 - 2.0 * (1 if 2 * r2 >= v1 else 0)
    r2_lsb[i] = 1.0 - 2.0 * (r2 & 1)
    y2_lsb[i] = 1.0 - 2.0 * (y2 & 1)

    yy1, rr1 = divmod(x * x + x, 2 * x + 3)
    yy2, rr2 = divmod(yy1 * yy1 + x, rr1 + 1)
    y2_bal_lsb[i] = 1.0 - 2.0 * (yy2 & 1)
    y2_bal_msb[i] = 1.0 - 2.0 * (1 if 2 * rr2 >= (rr1 + 1) else 0)

print(f"=== RANK-1 CORRELATION CEILING (||M||_2 / 2^(n/2)) & STABLE RANK (n={n}, half=64) ===")
print(f"{'Function':<18} | {'max rank-1 corr':>15} | {'stable_rank':>11} | {'eff_rank':>8} | {'top 3 SVs'}")
print("-" * 82)
for name, arr in [
    ("PARITY_n", f_par),
    ("floor(x/3)%2", f_fl3),
    ("fl(x^2/(3x+1))%2", y1_sq_mod2),
    ("x^2 mod(3x+1) MSB", r1_sq_msb),
    ("fl(x^4/(3x+1))%2", y1_4_mod2),
    ("y2 LSB (x^3/r1)", y2_lsb),
    ("r2 MSB (x^3%r1)", r2_msb),
    ("r2 LSB (x^3%r1)", r2_lsb),
    ("y2_bal LSB", y2_bal_lsb),
    ("r2_bal MSB", y2_bal_msb),
]:
    op_b, sr, er, sv5 = svd_profile(arr, n)
    sv_str = ", ".join(f"{v:.1f}" for v in sv5[:3])
    print(f"{name:<18} | {op_b:15.4f} | {sr:11.2f} | {er:8d} | [{sv_str}]")

print("\n=== MULTI-SCALE DYADIC AUTOCORRELATION Delta_k (k=0..11) ===")
print(f"{'Function':<18} | " + " ".join(f"k={k:<4}" for k in range(n)))
print("-" * 98)
for name, arr in [
    ("PARITY_n", f_par),
    ("fl(x^2/(3x+1))%2", y1_sq_mod2),
    ("fl(x^4/(3x+1))%2", y1_4_mod2),
    ("y2 LSB (x^3/r1)", y2_lsb),
    ("r2 MSB (x^3%r1)", r2_msb),
    ("y2_bal LSB", y2_bal_lsb),
]:
    d = dyadic_deltas(arr, n)
    print(f"{name:<18} | " + " ".join(f"{v:6.2f}" for v in d))
