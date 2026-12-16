<div align="center">

# The MST (1991) Stabilization Barrier & Quadratic Factorization

### *Proof-Theoretic Barriers, Closed Restricted $\Omega(\log n)$ Bounds, and Lean 4 Formalization*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25261376.svg)](https://doi.org/10.5281/zenodo.25261376)
[![CI](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/actions/workflows/ci.yml/badge.svg)](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://leanprover-community.github.io/)
[![Dependencies](https://img.shields.io/badge/dependencies-zero-brightgreen.svg)](#lean-4-formalization)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#lean-4-formalization)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)

[**Preprint (DOI)**](https://doi.org/10.5281/zenodo.25261376) &bull; [**Paper (PDF)**](paper/main.pdf) &bull; [**LaTeX Source**](paper/main.tex) &bull; [**Lean 4 Modules**](B05Lean/) &bull; [**Python Suites**](verification/) &bull; [**Citation**](CITATION.cff)

</div>

---

> **The 35-Year MST (1991) Open Problem:** Given a quadratic polynomial $aX^2 + bX + c$ with $n$-bit integer coefficients ($n$ unknown), how many basic arithmetic and floor operations ($\{+, -, \times, <, =, >, \lfloor u/v \rfloor, \mathrm{div}_{\mathrm{exact}}\}$, free constants $\{0,1\}$, model $\mathcal{M}_B$) are needed to factor it completely over $\mathbb{Z}[X]$? Since **Mansour–Schieber–Tiwari (MST, *JACM*/*SICOMP* 1991)**, the unrestricted complexity has been trapped in the exponential gap $\Omega(\sqrt{\log n}) \le T_B(n) \le O(\sqrt{n})$ for 35 years.

**What do our audited proofs, Lean 4 modules, and counterexamples establish?**

This repository accompanies the paper ***The MST (1991) Stabilization Barrier, Nested Floor Lower Bounds, and Quadratic Integer Factorization Complexity*** by **Quanzhi Wang**. Every theorem, obstruction, and open conjecture is maintained under strict evidence-tagging rules:

1. **A specific stabilization-gadget analysis (`S234`):** Theorem 3.1 analyzes one explicit congruence-stabilization gadget ($\log_2 L \ge 2^{\Omega(T^2)}$) and square-root filters for the two fixed one-parameter matrix families $S_1(K)$ and $S_2(K)$. This does **not** prove that every possible lower-bound method is capped at $\Omega(\sqrt{\log n})$.
2. **Closed restricted $\Omega(\log n)$ nested-floor bounds & exact obstructions (`Section 4`):** All four restricted targets of our earlier nested-floor conjecture are now proved analytically:
   - **Divisor-side depth, degree-excess & unrestricted bound (Section 3):** Any $\mathcal{M}_B$ tree of divisor-side division depth $r$ satisfies $T \ge (\log_2 n)/(r+1) - O(1)$, and without restricting $r$ satisfies $\log_2 n \le \sum_{j=1}^f \log_2(1 + \lfloor\Delta_j/\ell_j\rfloor) + O(T)$ — immediately closing unbounded-depth balanced-degree / sparse-denominator trees ($\Delta_j = O(\ell_j)$, even with $r=T$) to $T = \Omega(\log n)$, and yielding unrestricted $T_B(n) \ge 2\sqrt{\log_2 n} - O(1)$ for **both** complete quadratic factorization and $\mathrm{PARITY}_n$ (witnessed by $s^2, s^2+M$ and $s_2(M(2^i-1))=i$, both Lean-checked).
   - **Standard Euclidean chains (Section 4.1):** Unbounded-depth standard Euclidean remainder chains (with bounded outside floor depth) require $T = \Omega(\log n)$.
   - **Direct $\mathrm{IDEM}_n$ full-output bound (Section 4.1):** On fixed-discriminant $\mathrm{IDEM}_n$ inputs, $\log_2 n \le C(T+1)2^r$ (giving $\Omega_r(\log n)$ for bounded $r$ and unconditional $\Omega(\log\log n)$ without depth restriction). The earlier Mansour GCD-generator transfer is **withdrawn** ([`research/structured_gcd_bridge.md`](research/structured_gcd_bridge.md); counterexample $(9,2)\mapsto(83,9)$ and $O(1)$ promise coprimality $\gcd(a,b)=1 \iff b\mid(a-1)$ are Lean-checked).
   - **Exact obstructions isolating the unrestricted frontier:** Fixed-shift and coupled unknown-shift Thue–Morse sandwiches admit $O(\log n)$ recovery; four floor-remainder identities extract $(Vh,Ub,Ug,Va)$; a strictly Case-B remainder-powering chain forces necessary period $\log_2 L \ge 2^{\Omega(T^2)}$; and a strictly chained non-exact floor quotient sequence with uniform large degree drops $e_i = D-1$ drives the reversed-jet $[t^1]$ coefficient to bitlength $2^{\Omega(T^2)}$ in depth $O(T)$, refuting an unconditional $2^{O(T)}$ reversed-jet innovation bound.
3. **Unconditional, non-freezing real/rational/depth-$d$ floor, and constant-oblivious parity bounds (`Section 5`):** Section 3 gives an unconditional $T_B(\mathrm{PARITY}_n) \ge 2\sqrt{\log_2 n} - O(1)$ lower bound, while Theorem 5.5 (via the uniform S35 power-lookup Lemma 5.4) proves an unconditional $O(\sqrt n)$ upper bound. **Theorems 5.2–5.4** establish non-freezing lower bounds via Major/Minor-arc + Fourier-kernel smoothing + Boolean convex-combination bounds: $\Omega(n/\log n)$ (parallel) and $\Omega(\sqrt n)$ (adaptive) for **arbitrary-real linear floors** and for **near-balanced variable-divisor rational floors** ($\deg P_i \le \deg Q_i + 1$, $D \le 2^{\eta n/2}$, $H \le 2^{n/4}$ — exponentially improving the $\frac12\log_2 n$ stabilization bound), plus $k = \Omega(n/(d^4\log(Adn/\rho)))$ for **arbitrary depth-$d$ nested real linear floors on $\mathbb T^d$**. Contrasting this, **Theorem 5.6 (Free-Constant Collapse)** proves that with free $n$-dependent integer constants, *every* Boolean function is computable in $O(1)$ $\mathcal{M}_B$ steps via S35, establishing an absolute barrier against all constant-oblivious lower-bound methods.
4. **Machine-checked Lean 4.36.0 library:** **10** standalone zero-dependency modules (**125** public theorems) compile with zero `sorry`, and CI runs `#print axioms` on **70 core declarations** across all 10 modules (verifying zero `sorryAx`). The Lean library formalizes the algebraic, witness, valuation, truth-table extraction, multilinear convex-combination, near-balanced rational decomposition, depth-$d$ coupling, $\mathrm{IDEM}_n$ chart-size / right-shear ideal, and counterexample cores; the asymptotic complexity proofs remain analytic and are backed by exact-arithmetic Python test suites.

---

## Complexity Landscape at a Glance

```mermaid
flowchart LR
    A["MST (1991) Stabilization<br/>Unrestricted Ω(√log n) for<br/>Factorization & PARITYₙ"] -->|"S234 & Pure Case-B / P0-2<br/>(Lean 4 Verified Cores)"| B["Specific Modulus & Reversed-Jet<br/>Blow-Up Obstructions (2^Ω(T²))"]
    A -->|"Closed Restricted Subclasses<br/>(Divisor Depth r & Euclid Chains)"| C["Proved Ω(log n) Bounds<br/>+ Direct IDEM Ω_r(log n) / Ω(log log n)"]
    A -->|"Non-Stabilizing PARITYₙ Bounds"| D["Floor/Div-Free: Ω(n)<br/>Bounded Small-Gate Hybrid<br/>Mul-Free: Ω(log n) | UB: O(√n)"]
    C --> E["Unrestricted Gap Still Open<br/>Ω(√log n) ≤ T_B(n) ≤ O(√n)<br/>(First Ideal Entry Frontier)"]
    D -->|"S241: general Gowers identity<br/>+ finite n=12 experiments"| E
    E -->|"Additional IDEM circuit lower bound needed"| F["Conditional only:<br/>possible Ω(√n) implication"]
```

---

## Core Results & Honest Status

| Result | Scope | Headline Statement | Verification |
| :--- | :---: | :--- | :---: |
| **Theorem 3.1(1)** (`S234`) | **Specific gadget** | Modulus obstruction $\log_2 L \ge 2^{\Omega(T^2)}$ for one stabilization gadget; not a universal barrier on all proof methods | Lean 4 + Python |
| **Theorem 3.1(2)** (`B-02` Filter) | **Specific families** | Square-root filter for $M_0 S_1(K)$ and $M_0 S_2(K)$ | Lean 4 + Python |
| **Divisor-side depth & unrestricted bound** | **Proved (`Section 4.1`)** | $T \ge (\log_2 n)/(r+1) - O(1)$ (closes parallel, 2-layer bilinear, 2-layer affine-denominator) and unrestricted $T_B(n) \ge 2\sqrt{\log_2 n} - O(1)$ for both quadratic factorization and $\mathrm{PARITY}_n$ | Analytic + Lean witnesses + Python |
| **Standard Euclidean remainder chains** | **Proved (`Section 4.1`)** | Unbounded-depth standard Euclidean remainder chain (bounded outside floor depth) forces $T = \Omega(\log n)$ | Analytic + Python |
| **Direct $\mathrm{IDEM}_n$ full-output bound** | **Proved (`Section 4.1`)** | $\log_2 n \le C(T+1)2^r$ on $\mathrm{IDEM}_n$ ($\Omega_r(\log n)$ for bounded $r$; unconditional $\Omega(\log\log n)$); old GCD lift withdrawn | Analytic + Lean core + Python |
| **Pure Case-B & P0-2 counterexamples** | **Proved obstructions** | Pure Case-B powering forces necessary period $\log_2 L \ge 2^{\Omega(T^2)}$; strictly chained non-exact floors blow up reversed-jet $[t^1]$ bitlength to $2^{\Omega(T^2)}$ | Analytic + Lean 4 + Python |
| **Fixed-shift & coupled unknown-shift TM** | **Explicit families** | Deterministic $O(\log n)$ $\mathcal{M}_B$ recovery from $(N,E,R)$ alone | Analytic + Python |
| **Twin identities** (`S233, S237`) | **Algebraic examples** | Exact twin identity, CRT congruences, Pell-6 example; universal $N^{1/3}-1$ separation withdrawn via $N=2(2k+1)$ counterexample | Lean 4 + Python |
| **Circuit calibration** | **Conditional** | IDEM-specific TC lower bound would imply $\Omega(\sqrt n)$ under stated compilation hypothesis | Conditional derivation |
| **Consecutive-remainder & $p$-adic invariants** | **Algorithmic (`Section 6`)** | Normalized consecutive-remainder GCD recovery and $p$-adic valuation stripping; Thue–Morse hard-core claim withdrawn | Lean 4 + Python |
| **Parallel & adaptive real/rational/depth-$d$ floors** | **Proved (`Section 5`)** | Arbitrary-real linear & near-balanced variable-divisor rational floors: $\Omega(n/\log n)$ (parallel), $\Omega(\sqrt n)$ (adaptive); arbitrary depth-$d$ nested real linear floors on $\mathbb T^d$: $\Omega(n/(d^4\log(Adn/\rho)))$ | Analytic + Lean core + Python |
| **Free-constant collapse** | **Proved barrier (`Section 5`)** | Free $n$-dependent integer constants collapse every Boolean function to $O(1)$ $\mathcal{M}_B$ steps via S35 (rules out all constant-oblivious lower-bound methods) | Analytic + Lean core + Python |
| **First Ideal Entry (`div_exact` & prime-$h$ shear)** | **Proved (`Section 7`)** | Floor-free $\mathrm{IDEM}_n$ with unrestricted $\mathrm{div}_{\mathrm{exact}}$ requires $T \ge \frac{n}{5\log_2 6}-O(1)$; non-trivial $h$-unit floor alignment on right-column shears hits at most $D/h$ fraction | Analytic + Lean core + Python |
| **Theorem 7.2** (`S242`) | **Proved upper bound** | Uniform S35 lemma proves unconditional $O(\sqrt n)$ $\mathcal{M}_B$ parity algorithm + Batch-Legendre carry cancellation | Analytic + Lean helpers + Python |
| **Theorem 7.3** (`S241`) | **General identity + finite data** | Gowers degeneracy bound; parameterized IP packing ($2^{m/2}$ sign-rank); finite $n=12$ spectral experiments | Analytic + Python |
| **Unrestricted $\Omega(\log n)$ conjecture** | **Open (`Section 4.1`)** | Unrestricted $\mathcal{M}_B$ (unbounded divisor depth + reused dividends + hidden-factor $\mathrm{div}_{\mathrm{exact}}$ cancellation) remains open | Open Problem |

> [!IMPORTANT]
> **Honest Scope:** All four restricted nested-floor targets (parallel, two-layer bilinear, two-layer affine-denominator, and standard Euclidean chains) plus unconditional $\Omega(\sqrt{\log n})$ and $O(\sqrt{n})$ bounds for $\mathrm{PARITY}_n$ are now proved analytically with machine-checked Lean 4 cores. The **unrestricted** $\Omega(\log n)$ lower bound for both quadratic factorization and $\mathrm{PARITY}_n$ remains open (First Ideal Entry frontier).

---

## Lean 4 Formalization

All **10 Lean 4.36.0 modules** (**125** public theorems) sit at the repository root and compile with **zero external dependencies** (no Mathlib required). CI builds the entire library, checks for zero `sorry`, and runs `#print axioms` on **70 core declarations** across all 10 modules (zero `sorryAx`).

<details>
<summary><b>Click to expand: Paper-to-Lean-4 Traceability Matrix (10 modules, 70 CI axiom-audited declarations)</b></summary>

| Paper Reference | Lean 4 Module | Key Axiom-Audited Declarations |
| :--- | :--- | :--- |
| Lemma 2.2 | [`B05Lean/PrimitiveIdem.lean`](B05Lean/PrimitiveIdem.lean) | `idem_identity`, `quad_expansion`, `primitive_content`, `unique_primitive_factorization` |
| Def. 2.3, Sec. 4 | [`B05Lean/RRingNormalForm.lean`](B05Lean/RRingNormalForm.lean) | `RElemVal.eval_mul`, `even_odd_monomial_disjoint`, `counterexample_odd_K_degree` |
| Thm. 3.1(2), Def. 4.1 | [`B05Lean/SandwichAndB02Filter.lean`](B05Lean/SandwichAndB02Filter.lean) | `sandwich_det_one`, `sandwich_a11_decomp`, `b02_filter_S1`, `b02_filter_S2` |
| Lemma 3.2, Thm. 3.1(1) | [`B05Lean/PadicNewtonWindow.lean`](B05Lean/PadicNewtonWindow.lean) | `vpRat_normalize`, `newton_window_lemma`, `s234_ultrametric_Ck_dominance` |
| Lemmas 3.3–3.4 | [`B05Lean/PolyaAndS234Barrier.lean`](B05Lean/PolyaAndS234Barrier.lean) | `polya_factorial_mul_lead_int`, `polya_progression_p_val`, `s234_superexp_tower_all`, `s234_superexp_tower` |
| Theorem 5.1 | [`B05Lean/TwinDichotomy.lean`](B05Lean/TwinDichotomy.lean) | `s237_twin_identity`, `v3_pell6_exact`, `sameN_crt_congruences`, `sameN_unit_gap_counterexample` |
| Theorem 6.1 | [`B05Lean/S227_BarrierInvariants.lean`](B05Lean/S227_BarrierInvariants.lean) | `s225_line1009_counterexample`, `s227_consecutive_gcd`, `s234_primitivity_invariant`, `s202_exact_freeze` |
| Sec. 4.1, Thms. 7.1–7.2 | [`B05Lean/Step1ParityAndCarry.lean`](B05Lean/Step1ParityAndCarry.lean) | `batch_legendre_carry_cancellation`, `tmSign_pair_cancel`, `tmSign_three_consec_bound`, `tmSign_interval_witness`, `tmTable_bit`, `mul_free_affine_tail_freeze`, `popcount_mul_pow2_sub_one` |
| Sec. 4 & Sec. 8 | [`B05Lean/AuditClosures.lean`](B05Lean/AuditClosures.lean) | `square_witness_between_consec_squares`, `idem_gcd_coprime_iff`, `gcd_lift_direction_counterexample`, `idem_lower_shear_coords`, `idem_upper_shear_coords`, `idem_grid_chart_det`, `idem_col_scale_invariance`, `round6_four_remainder_identities`, `pure_caseB_remainder_powering`, `pure_caseB_even_plus_powering`, `p02_chained_quotient_step`, `modelB_register_growth`, `factor_sensitive_exponent_bound` |
| Secs. 3, 5 & 7 | [`B05Lean/FormallyVerifiedTheorems.lean`](B05Lean/FormallyVerifiedTheorems.lean) | `floor_poly_stabilize_on_multiples`, `square_witness_not_perfect_square`, `parity_witness_opposite_parity`, `am_gm_four_mul_le_sq`, `uniform_even_prefix_scale`, `four_gcd_extractions`, `constant_divisor_floor_freeze`, `pure_caseB_floor_reduction`, `pure_caseB_necessary_period`, `tmSign_interval_bound`, `vh_exact_div`, `vh_floor_both_in_ideal`, `vh_floor_unit_divisor_iff`, `vh_floor_nonideal_num`, `ip_packing_parity`, `truth_table_bit_extract`, `boolean_convex_combination_bound`, `idem_grid_chart_size_bound`, `idem_right_shear_mod_h`, `near_balanced_rational_decomp`, `depth_d_coupling_bound` |

</details>

---

## Quick Start

```bash
# Build all 10 Lean 4.36.0 modules (zero dependencies, zero sorry)
lake build

# Check LaTeX structure and cross-references
python verification/check_latex_structure.py

# Run all exact-arithmetic and regression suites used by CI
pip install numpy
python verification/verify_b05_s226_s229.py
python verification/verify_round3_tomography.py
python verification/verify_s237_s238_sandwich.py
python verification/verify_step1_parity_master.py
python verification/verify_routeB_parity_theorems.py
python verification/verify_routeC_ideal_entry.py
python verification/verify_v130_nonfreezing_floors.py
python verification/probe_step1_round2_rigidity.py
python verification/test_repair_regressions.py
python verification/verify_mst.py
for f in verification/rounds/*.py; do python "$f"; done
```

<details>
<summary><b>Click to expand: Repository Structure & Paper Compilation</b></summary>

```text
.
├── .github/workflows/ci.yml      # Lean 4 build, 64-theorem axiom audit & Python CI
├── B05Lean/                      # 10 zero-dependency Lean 4.36.0 modules (119 theorems)
├── B05Lean.lean                  # Root Lean library import
├── lakefile.toml                 # Lake 5.0.0 manifest
├── lean-toolchain                # Pinned to leanprover/lean4:v4.36.0
├── docs/handoff_r3/              # Normative research ledger, failures & open-problem stop rules
├── research/                     # Structured GCD bridge audit note
├── paper/                        # Official NIPS 2017 LaTeX source & regenerated PDF
│   ├── main.tex / main.pdf       # Current audited paper (Quanzhi Wang)
│   ├── nips_2017.sty             # Official NIPS 2017 style file
│   └── references.bib            # Verified bibliography
├── verification/                 # Exact-arithmetic experiments, regressions & round scripts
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
  url    = {https://github.com/mrhwrn0504/MST-Stabilization-Barrier}
}
```
