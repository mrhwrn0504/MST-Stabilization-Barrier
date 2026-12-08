# Stabilization Barriers, Nested Floor Lower Bounds, and the Arithmetic Complexity of Quadratic Integer Factorization and Parity

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://leanprover-community.github.io/)
[![Dependencies](https://img.shields.io/badge/dependencies-zero-brightgreen.svg)](#lean-4-formalization)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#lean-4-formalization)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)

**Author:** Quanzhi Wang (`mrhwrn120504@gmail.com`)

This repository contains the complete LaTeX manuscript, compiled PDF, **zero-dependency Lean 4.36.0 formalization** (8 modules, 36 `#print axioms`-audited theorems, 0 `sorry`s), exact Python verification suites, and technical reports investigating the **35-year open gap**

$$\Omega(\sqrt{\log n}) \;\le\; T_B(n) \;\le\; O(\sqrt{n})$$

for complete integer linear factorization of quadratic polynomials $aX^2 + bX + c$ ($|a|,|b|,|c| < 2^n$, $n$ unknown) and bit-parity $\mathrm{PARITY}_n(x) = s_2(x)\bmod 2$ in the unit-cost deterministic integer computation-tree model $\mathcal{M}_B$ over $\{+, -, \times, <, =, >, \lfloor u/v \rfloor, \mathrm{div}_{\mathrm{exact}}\}$ with free constants $\{0, 1\}$.

---

## Key Results & Honest Status

| Result | Scope / Status | Core Mechanism |
| :--- | :---: | :--- |
| **Unrestricted $\mathcal{M}_B$ global gap** | **Open** | Still $\Omega(\sqrt{\log n}) \le T_B(n) \le O(\sqrt{n})$ for both B-05 & `PARITY_n` |
| **Theorem 3.1(1) (`S234`)** | **Unconditional Barrier** | Explicit $(7t+O(1))$-step gadget forces $\log_2 L \ge 2^{\Omega(T^2)}$ on *every* arithmetic progression, capping congruence stabilization at $\Omega(\sqrt{\log n})$ |
| **Theorem 3.1(2) (`B-02` Filter)** | **Unconditional** | $T_B(X^2-N)=\Theta(\sqrt{\log n})$ and every fixed 1-parameter unimodular family $S(K)$ is solvable in $O(\sqrt{\log n})$ steps via generalized Fermat |
| **Theorem 4.2 (`S226, S230–S232`)** | **Restricted $\mathcal{M}_B$** | $\Omega(\log n)$ on two-sided Thue–Morse sandwich hard cores for parallel, 2-layer adaptive bilinear, affine-denominator, and unbounded Euclidean chains via $\mathcal{R}$-pseudo-division & 3D Heisenberg decoupling |
| **Theorem 5.1 (`S233, S237`)** | **Unconditional** | Sharp $N^{1/3}-1$ same-$N$ uncertainty, $2^n$-factor Pell-6 Lipschitz separation, $O(1)$-twin quadratic-irrational dichotomy, and UFD reduction no-go |
| **Theorem 5.2 (`CG-AK-Wall`)** | **Exact Calibration** | Calibrates parallel threshold-circuit barrier to $\max(D_{\mathrm{TC}},\log S_{\mathrm{TC}})=\Omega(\sqrt{n})$ (noting AK88+HAB02 break $D_{\mathrm{TC}}\log S_{\mathrm{TC}}=\Omega(n)$) |
| **Theorem 6.1 (`S227–S229, S235, S238`)** | **Upper Bounds & Hard Core** | Consecutive-remainder adaptive GCD, $p$-adic stripping, Shamir cross-factor window, and overlap-free Thue–Morse hard core |
| **Theorem 7.1 (`S239–S240`)** | **Restricted $\mathcal{M}_B$** | Non-stabilizing `PARITY_n` lower bounds: $\Omega(n/\log n)$ (real linear floors), $\Omega(\log n)$–$\Omega(n)$ (small-divisor/quotient hybrid), $\ge\log_2 n - O(1)$ (multiplication-free) |
| **Theorem 7.2 (`S242`)** | **Upper Bound** | Zero-cheat $O(\sqrt{n})$ $\mathcal{M}_B$ algorithm for unknown-bit-length `PARITY_n` + Batch-Legendre exact carry cancellation |
| **Theorem 7.3 (`S241`)** | **Obstruction Map** | Razborov–Rudich-style pseudorandomness wall ($2$–$3$ balanced floor layers beat `PARITY_n` in $L^\infty$, $U^2$, sign-rank) + Gowers $U^{D+1}$ & semi-algebraic walls |

---

## Repository Layout

Following standard Lean 4 + paper repository conventions (cf. `teorth/pfr`, `PrimeNumberTheoremAnd`), the Lean 4 project sits directly at the repository root for zero-config `lake build` and CI:

```text
.
├── .github/workflows/ci.yml      # Automated Lean 4 build, sorry-free check, axiom audit & Python tests
├── B05Lean/                      # Zero-dependency Lean 4.36.0 formalization (8 modules, 36 theorems)
│   ├── PrimitiveIdem.lean        # Lemma 2.2: strict primitivity & zero allocation freedom
│   ├── RRingNormalForm.lean      # Definition 2.3: idempotent ring R normal form & degree-parity gap
│   ├── SandwichAndB02Filter.lean # Theorem 3.1(2) & Def 4.1: det=1 sandwich & generalized Fermat filter
│   ├── PadicNewtonWindow.lean    # Lemma 3.2: p-adic Newton polygon window lemma & ultrametric dominance
│   ├── PolyaAndS234Barrier.lean  # Lemmas 3.3-3.4: Pólya finite-difference theorem & super-exp tower
│   ├── TwinDichotomy.lean        # Theorem 5.1: Pell-6 exact identity & same-N cube bound
│   ├── S227_BarrierInvariants.lean # Theorem 6.1: consecutive GCD invariant & S225 counterexample
│   └── Step1ParityAndCarry.lean  # Theorems 7.1-7.2: carry cancellation, Thue-Morse table, affine freeze
├── B05Lean.lean                  # Root library import
├── lakefile.toml                 # Lake 5.0.0 manifest
├── lean-toolchain                # Pinned to leanprover/lean4:v4.36.0
├── paper/                        # Official NIPS 2017 LaTeX source & compiled PDF
│   ├── main.tex                  # Complete paper (uses official nips_2017.sty)
│   ├── main.pdf                  # Compiled 10-page PDF manuscript
│   ├── nips_2017.sty             # Official NIPS 2017 style file
│   ├── references.bib            # Verified bibliography
│   └── tex_to_pdf_html.py        # Reproducible MathJax CHTML + headless Edge PDF builder
├── verification/                 # Exact arbitrary-precision Python verification suites
│   ├── verify_b05_s226_s229.py
│   ├── verify_round3_tomography.py
│   ├── verify_s237_s238_sandwich.py
│   ├── verify_step1_parity_master.py
│   └── probe_step1_round2_rigidity.py
├── docs/                         # Detailed technical reports (S226-S242)
├── CITATION.cff                  # GitHub native citation metadata
├── CONTRIBUTING.md               # Contribution & zero-sorry guidelines
└── LICENSE                       # Apache License 2.0
```

---

## Paper-to-Lean-4 Traceability Matrix

| Paper Reference | Lean 4 Module | Key Audited Theorems |
| :--- | :--- | :--- |
| Lemma 2.2 | `B05Lean/PrimitiveIdem.lean` | `idem_identity`, `primitive_content`, `unique_primitive_factorization` |
| Definition 2.3 | `B05Lean/RRingNormalForm.lean` | `RElemVal.eval_mul`, `even_odd_monomial_disjoint`, `even_degree_ne_linear` |
| Theorem 3.1(2), Def. 4.1 | `B05Lean/SandwichAndB02Filter.lean` | `sandwich_det_one`, `sandwich_a11_decomp`, `b02_filter_S1`, `b02_filter_S2` |
| Lemma 3.2, Thm. 3.1(1) | `B05Lean/PadicNewtonWindow.lean` | `vpRat_normalize`, `vpRat_mul`, `vpRat_add_ge`, `newton_window_lemma`, `s234_ultrametric_Ck_dominance` |
| Lemmas 3.3–3.4 | `B05Lean/PolyaAndS234Barrier.lean` | `fwdDiff_evalPoly_eq`, `polya_factorial_mul_lead_int`, `polya_progression_p_val`, `s234_superexp_tower` |
| Theorem 5.1 | `B05Lean/TwinDichotomy.lean` | `s237_twin_identity`, `v3_pell6_exact`, `v3_sameN_cube_bound` |
| Theorem 6.1 | `B05Lean/S227_BarrierInvariants.lean` | `s225_line1009_counterexample`, `s227_consecutive_gcd`, `s234_primitivity_invariant`, `s202_exact_freeze` |
| Theorems 7.1–7.2 | `B05Lean/Step1ParityAndCarry.lean` | `batch_legendre_carry_cancellation`, `tmTable_bit`, `mul_free_affine_tail_freeze`, `tmSign_three_consec_bound` |

---

## Quick Start & Verification

### 1. Verify the Lean 4 Formalization (~5 seconds, zero external dependencies)
```bash
lake build
```
To audit axioms directly:
```bash
lake env lean --stdin <<'EOF'
import B05Lean
#print axioms B05Lean.newton_window_lemma
#print axioms B05Lean.polya_progression_p_val
#print axioms B05Lean.s234_superexp_tower
#print axioms B05Lean.tmTable_bit
EOF
```

### 2. Run Exact Python Verification Suites
```bash
pip install numpy
python verification/verify_b05_s226_s229.py
python verification/verify_round3_tomography.py
python verification/verify_s237_s238_sandwich.py
python verification/verify_step1_parity_master.py
python verification/probe_step1_round2_rigidity.py
```

### 3. Compile the Paper
With TeX Live / Overleaf (inside `paper/`):
```bash
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
Or view the precompiled [paper/main.pdf](paper/main.pdf) directly.

---

## Citation

If you use this work, please cite it via GitHub's **"Cite this repository"** button (powered by `CITATION.cff`) or:

```bibtex
@misc{wang2026stabilization,
  author = {Wang, Quanzhi},
  title  = {Stabilization Barriers, Nested Floor Lower Bounds, and the Arithmetic Complexity of Quadratic Integer Factorization and Parity},
  year   = {2026},
  note   = {Working paper and Lean 4.36.0 formalization}
}
```
