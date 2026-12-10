<div align="center">

# The MST (1991) Stabilization Barrier & Quadratic Factorization

### *Proof-Theoretic Barriers, Restricted $\Omega(\log n)$ Bounds, and Lean 4 Formalization*

[![CI](https://github.com/mrhwrn0504/quadratic-floor-complexity/actions/workflows/ci.yml/badge.svg)](https://github.com/mrhwrn0504/quadratic-floor-complexity/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://leanprover-community.github.io/)
[![Dependencies](https://img.shields.io/badge/dependencies-zero-brightgreen.svg)](#lean-4-formalization)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#lean-4-formalization)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)

[**Paper (PDF)**](paper/main.pdf) &bull; [**LaTeX Source**](paper/main.tex) &bull; [**Lean 4 Modules**](B05Lean/) &bull; [**Python Suites**](verification/) &bull; [**Citation**](CITATION.cff)

</div>

---

> **The 35-Year MST (1991) Open Problem:** Given a quadratic polynomial $aX^2 + bX + c$ with $n$-bit integer coefficients ($n$ unknown), how many basic arithmetic and floor operations ($\{+, -, \times, <, =, >, \lfloor u/v \rfloor, \mathrm{div}_{\mathrm{exact}}\}$, free constants $\{0,1\}$, model $\mathcal{M}_B$) are needed to factor it completely over $\mathbb{Z}[X]$? Since **Mansour–Schieber–Tiwari (MST, *JACM*/*SICOMP* 1991)**, the unrestricted complexity has been trapped in the exponential gap $\Omega(\sqrt{\log n}) \le T_B(n) \le O(\sqrt{n})$ for 35 years.

**Why did 35 years of lower bounds stall at $\Omega(\sqrt{\log n})$, and how do we move past it?**

This repository accompanies the paper ***The MST (1991) Stabilization Barrier, Nested Floor Lower Bounds, and Quadratic Integer Factorization Complexity*** by **Quanzhi Wang** (`mrhwrn120504@gmail.com`). It delivers four interlocking contributions:

1. **Proof-Theoretic Diagnosis (`S234` — Lean 4 Verified):** We prove unconditionally that *every* congruence-stabilization proof since MST (1991) hits a hard $2^{\Omega(T^2)}$ modulus wall (via a $p$-adic Newton polygon window lemma and Pólya's theorem), explaining why classical methods are permanently capped at $\Omega(\sqrt{\log n})$—and showing that every fixed $1$-parameter unimodular family $S(K)$ collapses to $O(\sqrt{\log n})$ via generalized Fermat (`B-02` filter).
2. **Lower Bounds Beyond Stabilization on Nested Subclasses (`S226, S230–S232`):** Constructing a two-sided **Thue–Morse sandwich hard core** that evades $9$ known algorithmic shortcuts, we introduce an $\mathcal{R}$-pseudo-division calculus and $3$D Heisenberg nilmanifold decoupling to prove **$\Omega(\log n)$** lower bounds on restricted $\mathcal{M}_B$ subclasses (parallel, $2$-layer adaptive bilinear, affine-denominator, and unbounded-depth Euclidean nested floors).
3. **Extension to $\mathrm{PARITY}_n$ & Pseudorandomness Obstruction (`S239–S242`):** On bit-parity, we establish non-stabilizing lower bounds of **$\Omega(n/\log n)$** (arbitrary-real linear floors) and **$\Omega(\log n)$** (small-divisor/quotient and multiplication-free $\mathcal{M}_B$), construct a zero-cheat **$O(\sqrt{n})$** $\mathcal{M}_B$ algorithm, and prove a **Razborov–Rudich-style obstruction** showing $2$–$3$ balanced floor layers already exceed $\mathrm{PARITY}_n$ in $L^\infty$ flatness, Gowers $U^2/U^3$, and matrix rank.
4. **Machine-checked algebraic components:** **8** standalone Lean 4.36.0 modules (zero external dependencies, no `sorry`) and exact-arithmetic Python experiments. CI audits a selected list of declarations; it does not formalize the nested-floor lower-bound conjecture.

---

## Complexity Landscape at a Glance

```mermaid
flowchart LR
    A["MST (1991) Congruence Stabilization<br/>Ω(√log n) — 35-Year Wall"] -->|"S234 Barrier: log₂L ≥ 2^Ω(T²)<br/>(Lean 4 Verified)"| B["Provably Capped at Ω(√log n)<br/>& S(K) Killed by B-02 Filter"]
    A -->|"Bypass on Restricted Subclasses:<br/>Thue–Morse Sandwich + 3D Heisenberg"| C["Restricted Nested Floors:<br/>Ω(log n) Lower Bounds"]
    A -->|"Non-Stabilizing PARITYₙ Attack"| D["Real Linear: Ω(n / log n)<br/>Small-Div/Quot & Mul-Free: Ω(log n)"]
    C --> E["Unrestricted Gap Still Open<br/>Ω(√log n) ≤ T_B(n) ≤ O(√n)"]
    D -->|"S241 Pseudorandomness Wall<br/>(2-3 floors beat PARITYₙ)"| E
    E -->|"CG-AK-Wall (TC Circuit Barrier)"| F["Conditional Closure:<br/>T_B(n) = Θ(√n)"]
```

---

## Core Results & Honest Status

| Theorem | Scope | Headline Result | Verification |
| :--- | :---: | :--- | :---: |
| **Theorem 3.1(1)** (`S234`) | **Unconditional Barrier** | Explicit $(7t+O(1))$-step gadget forces $\log_2 L \ge 2^{\Omega(T^2)}$ on *every* arithmetic progression | Lean 4 + Python |
| **Theorem 3.1(2)** (`B-02` Filter) | **Unconditional** | $T_B(X^2-N)=\Theta(\sqrt{\log n})$ and every fixed 1-parameter family $S(K)$ solves in $O(\sqrt{\log n})$ | Lean 4 + Python |
| **Conjecture 4.2** (`S226, S230–232`) | **Restricted $\mathcal{M}_B$** | Candidate $\Omega(\log n)$ lower bounds; quantitative denominator and equidistribution steps remain open | Not formalized |
| **Twin identities** (`S233, S237`) | **Algebraic examples** | Exact twin identity and Pell-6 example; universal $N^{1/3}-1$ separation withdrawn due to an infinite counterexample family | Lean 4 + Python |
| **Theorem 5.2** (`CG-AK-Wall`) | **Circuit Calibration** | Calibrates TC barrier to $\max(D_{\mathrm{TC}},\log S_{\mathrm{TC}})=\Omega(\sqrt{n})$ (AK88+HAB02 break $D\log S=\Omega(n)$) | Analytic |
| **Theorem 6.1** (`S227–238`) | **Upper Bounds** | Consecutive-remainder GCD, $p$-adic stripping, Shamir window, Thue–Morse hard core | Lean 4 + Python |
| **Theorem 7.1** (`S239–240`) | **Restricted $\mathcal{M}_B$** | `PARITY_n`: $\Omega(n/\log n)$ real-linear, $\Omega(\log n)$–$\Omega(n)$ hybrid, $\ge \log_2 n - O(1)$ mul-free | Lean 4 + Python |
| **Theorem 7.2** (`S242`) | **Upper Bound** | Zero-cheat $O(\sqrt{n})$ `PARITY_n` algorithm + Batch-Legendre exact carry cancellation | Lean 4 + Python |
| **Theorem 7.3** (`S241`) | **Obstruction Map** | 2–3 balanced floor layers beat `PARITY_n` in $L^\infty$, $U^2/U^3$, & rank; $U^{D+1}$ & cell walls | Python (FFT/SVD) |

> [!IMPORTANT]
> **Honest Scope:** The **unrestricted** global lower bound for both quadratic factorization (`B-05`) and `PARITY_n` remains $\Omega(\sqrt{\log n})$. This work explains *why* stabilization and standard pseudorandomness frameworks stall at $\Omega(\sqrt{\log n})$, breaks through to $\Omega(\log n)$–$\Omega(n/\log n)$ across major non-stabilizing subclasses, and isolates the exact remaining frontier.

---

## Lean 4 Formalization

All **8 Lean 4.36.0 modules** sit at the repository root and compile with **zero external dependencies** (no Mathlib required). CI checks the build output for `sorry` and runs `#print axioms` on a selected list of 11 declarations; it does not audit every theorem. The Lean files prove specific algebraic identities and helper lemmas, not the paper's nested-floor lower-bound argument.

<details>
<summary><b>Click to expand: Paper-to-Lean-4 Traceability Matrix (8 modules, 36 theorems)</b></summary>

| Paper Reference | Lean 4 Module | Key Audited Theorems |
| :--- | :--- | :--- |
| Lemma 2.2 | [`B05Lean/PrimitiveIdem.lean`](B05Lean/PrimitiveIdem.lean) | `idem_identity`, `primitive_content`, `unique_primitive_factorization` |
| Definition 2.3 | [`B05Lean/RRingNormalForm.lean`](B05Lean/RRingNormalForm.lean) | `RElemVal.eval_mul`, `even_odd_monomial_disjoint`, `even_degree_ne_linear` |
| Thm. 3.1(2), Def. 4.1 | [`B05Lean/SandwichAndB02Filter.lean`](B05Lean/SandwichAndB02Filter.lean) | `sandwich_det_one`, `sandwich_a11_decomp`, `b02_filter_S1`, `b02_filter_S2` |
| Lemma 3.2, Thm. 3.1(1) | [`B05Lean/PadicNewtonWindow.lean`](B05Lean/PadicNewtonWindow.lean) | `vpRat_normalize`, `vpRat_mul`, `vpRat_add_ge`, `newton_window_lemma`, `s234_ultrametric_Ck_dominance` |
| Lemmas 3.3–3.4 | [`B05Lean/PolyaAndS234Barrier.lean`](B05Lean/PolyaAndS234Barrier.lean) | `fwdDiff_evalPoly_eq`, `polya_factorial_mul_lead_int`, `polya_progression_p_val`, `s234_superexp_tower` |
| Theorem 5.1 | [`B05Lean/TwinDichotomy.lean`](B05Lean/TwinDichotomy.lean) | `s237_twin_identity`, `v3_pell6_exact`, `v3_sameN_cube_bound` |
| Theorem 6.1 | [`B05Lean/S227_BarrierInvariants.lean`](B05Lean/S227_BarrierInvariants.lean) | `s225_line1009_counterexample`, `s227_consecutive_gcd`, `s234_primitivity_invariant`, `s202_exact_freeze` |
| Theorems 7.1–7.2 | [`B05Lean/Step1ParityAndCarry.lean`](B05Lean/Step1ParityAndCarry.lean) | `batch_legendre_carry_cancellation`, `tmTable_bit`, `mul_free_affine_tail_freeze`, `tmSign_three_consec_bound` |

</details>

---

## Quick Start

```bash
# 1. Build & verify all 8 Lean 4.36.0 modules (zero dependencies, ~5s)
lake build

# 2. Run all 5 exact Python verification suites
pip install numpy
for f in verification/*.py; do python "$f"; done
```

<details>
<summary><b>Click to expand: Repository Structure & Paper Compilation</b></summary>

```text
.
├── .github/workflows/ci.yml      # Lean 4 build, zero-sorryAx audit & Python CI
├── B05Lean/                      # 8 zero-dependency Lean 4.36.0 modules (36 theorems)
├── B05Lean.lean                  # Root Lean library import
├── lakefile.toml                 # Lake 5.0.0 manifest
├── lean-toolchain                # Pinned to leanprover/lean4:v4.36.0
├── paper/                        # Official NIPS 2017 LaTeX source & compiled PDF
│   ├── main.tex / main.pdf       # 10-page paper (Quanzhi Wang)
│   ├── nips_2017.sty             # Official NIPS 2017 style file
│   └── references.bib            # Verified bibliography
├── verification/                 # 5 exact arbitrary-precision Python test suites
├── CITATION.cff                  # GitHub native citation metadata
├── CONTRIBUTING.md               # Zero-sorry & Model B verification guidelines
└── LICENSE                       # Apache License 2.0
```

To compile the PDF from `paper/` with TeX Live:
```bash
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

</details>

---

## Citation

If you find this paper, Lean 4 formalization, or verification suite useful, please use GitHub's **"Cite this repository"** button or cite:

```bibtex
@misc{wang2026stabilization,
  author = {Wang, Quanzhi},
  title  = {The MST (1991) Stabilization Barrier, Nested Floor Lower Bounds, and Quadratic Integer Factorization Complexity},
  year   = {2026},
  url    = {https://github.com/mrhwrn0504/quadratic-floor-complexity}
}
```
