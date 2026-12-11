<div align="center">

# The MST (1991) Stabilization Barrier & Quadratic Factorization

### *Proof-Theoretic Barriers, Conjectural Nested-Floor Bounds, and Lean 4 Formalization*

[![CI](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/actions/workflows/ci.yml/badge.svg)](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://leanprover-community.github.io/)
[![Dependencies](https://img.shields.io/badge/dependencies-zero-brightgreen.svg)](#lean-4-formalization)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#lean-4-formalization)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)

[**Paper PDF (previous version; not regenerated on this branch)**](paper/main.pdf) &bull; [**LaTeX Source**](paper/main.tex) &bull; [**Lean 4 Modules**](B05Lean/) &bull; [**Python Suites**](verification/) &bull; [**Citation**](CITATION.cff)

</div>

---

> **The 35-Year MST (1991) Open Problem:** Given a quadratic polynomial $aX^2 + bX + c$ with $n$-bit integer coefficients ($n$ unknown), how many basic arithmetic and floor operations ($\{+, -, \times, <, =, >, \lfloor u/v \rfloor, \mathrm{div}_{\mathrm{exact}}\}$, free constants $\{0,1\}$, model $\mathcal{M}_B$) are needed to factor it completely over $\mathbb{Z}[X]$? Since **Mansour–Schieber–Tiwari (MST, *JACM*/*SICOMP* 1991)**, the unrestricted complexity has been trapped in the exponential gap $\Omega(\sqrt{\log n}) \le T_B(n) \le O(\sqrt{n})$ for 35 years.

**What do the current stabilization and nested-floor arguments actually establish?**

This repository accompanies the paper ***The MST (1991) Stabilization Barrier, Nested Floor Lower Bounds, and Quadratic Integer Factorization Complexity*** by **Quanzhi Wang**. Its current contents should be read with the following scope distinctions:

1. **A specific stabilization-gadget analysis (`S234`):** The paper studies one explicit congruence-stabilization construction and a square-root filter for two fixed one-parameter matrix families. This does **not** prove that every possible lower-bound method is capped at $\Omega(\sqrt{\log n})$.
2. **Candidate nested-floor lower bounds (`S226, S230–S232`):** The uniform even-prefix scale-selection lemma is proved with explicit constant `C=36`, and the algebraic `\\mathcal R`-pseudo-division routine has a proved exact identity/termination dichotomy. The aligned-shift Thue–Morse lemma resolves the external Case-A gcd obstruction for each fixed pair. A stronger prime-separated construction is now proved for every bounded degree/height class: an algebraic number of degree greater than the degree bound gives a uniform root-free interval; a continued-fraction cylinder and a constant-2 tail produce coprime slopes; two primes larger than every bounded-form value remove the external gcd factors. A transfer lemma proves that the **actual** factor ratios `g/b=N/E` and `h/a=E/R`, not merely the hidden slope `X/Y`, both lie in the same continued-fraction cylinder. A further identity gives all four direct gcd extractions: `gcd(N,E)=h`, `gcd(N,E-1)=g`, `gcd(E,R)=b`, and `gcd(E-1,R)=a`; they reduce to the same two long ratios. A repeated quotient-2 block can be compressed by powering its fixed 2x2 remainder matrix in `O(log m)` arithmetic operations, so Euclidean iteration count is not itself a lower bound. More importantly, the shifted Thue–Morse continued-fraction prefix also has a two-state matrix recurrence: for known shift and length, its continuant matrix can be assembled in `O(log m)` matrix multiplications. A new exact prefix certificate applies the inverse continuant matrix directly to an unreduced input pair, so no preliminary GCD is needed. A greedy aligned-block recognizer now recovers the first Thue–Morse prefix length `t1-1` from both `N/E` and `E/R` in `O(log n)` operations. After stripping `M1`, the two residual differences give `d1*d2/E=U*V`; strict monotonicity of the shifted row-sum product then recovers `t2` by another `O(log n)` binary-block search. Exact divisions recover all four factors. Thus the explicit fixed-start family `C_t1^(0) S1(K) (C_t2^(1000))^T` is factorable from `(N,E,R)` in `O(log n)` Model-B operations, without knowing either prefix length or `K`. This matches a possible `Omega(log n)` lower bound and does not refute it, but it shows that long quotient tracks in this fixed-shift family do not force superlogarithmic complexity. The coupled unknown-shift family `C_(s+t)^(0) S1(K) (C_t^(s))^T` is also factorable in `O(log n)`: after recovering the total prefix length, the product of the two row sums of the remaining suffix is strictly decreasing in `s`, so binary lifting recovers the adversarial shift without scanning candidates. A separate combinatorial bound shows that length-`m` Thue–Morse factors have at most `8m` distinct possibilities, so among the `q+1` candidate even shifts in the shift-avoidance lemma, a prefix-only recognizer needs at least `(q+1)/8` quotient symbols in the worst case. This is not a lower bound against algorithms using the full integer inputs; unrestricted unknown shifts without the coupled matrix invariant remain open. Separately, the prime-separated family still has no proved shortcut resistance: if its hidden construction parameters `X,U,V` were known, a square-root formula would recover a factor, and no theorem currently proves those parameters hard to recover. The Just–Meyer auf der Heide–Wigderson stabilization argument for floors is now complemented by an exact-division lemma: along a one-parameter polynomial family, the valid inputs for an exact quotient are eventually a finite union of arithmetic progressions, and the quotient is polynomial on each. Its infinite-domain proof now explicitly clears the denominator of the rational polynomial quotient before using the small-remainder argument. For integer-polynomial operands, the progression modulus can be bounded by the content of the divisor, hence by its coefficient height. However, a new explicit nested-floor gadget shows that generic stabilized coefficient-height bounds are much worse than hoped: a depth-`O(T)` tree can stabilize a constant of bitlength `2^{Omega(T^2)}`, with a tail threshold of the same bitlength. Thus a generic `log H <= 2^{O(T)}` bound is false for arbitrary nested floors. This gadget is not yet shown to be a Case-B path of the specific `\\mathcal R` routine or a necessary path in factorization, so the shallow-floor conjectures remain open; the unbounded-depth case needs sharper restrictions or a different invariant. Multidimensional Weyl/nilmanifold estimates are not intrinsically needed for qualitative one-parameter stabilization, but JMW alone gives no useful quantitative bound.
3. **Parity and pseudorandomness investigations (`S239–S242`):** The repository contains lower-bound arguments, algorithms, and computational experiments for restricted parity models. No nontrivial lower bound for unrestricted $\MB$ parity is established here; the quadratic-factorization lower bound does not automatically transfer. The parity path-count argument now includes roots of the output polynomial as well as branch polynomials, and gives $T\ge n/\log_2 6-O(\log n)$ for the restriction using only $\{+,-,\times,<,=,>\}$ (both floor and exact-division gates excluded). It does not establish this bound when exact-division gates are allowed; the earlier $n/2$ coefficient was also not justified by the original path count. The adaptive small-divisor/small-quotient hybrid bound is now proved for the stated bounded-gate subclass without a common modulus across branches; it does not cover gates whose quotient and divisor are both large. The multiplication-free parity argument now quantifies variable-divisor floor tails by an $O(M^3)$ cutoff and non-polynomial exact-division inputs by an $O(M^2)$ count, then includes residue classes and output exceptions in the $2^{O(2^T)}$ cell bound; finite affine-gate regressions exhaust coefficient choices in $[-3,3]$. The earlier claimed lower bound for Boolean combinations of parallel arbitrary-real linear floors has been withdrawn: the Dirichlet/Beurling--Selberg outline did not control floor-discontinuity exceptions uniformly or define its correlation threshold.
4. **Machine-checked algebraic components:** The repository has **8** standalone Lean 4.36.0 modules with no external dependencies and no `sorry`. CI builds the modules, axiom-audits a selected list of declarations, and checks LaTeX environment/reference structure. It does not formalize the nested-floor conjecture, the Thue–Morse prefix-selection estimate, or every theorem stated in the paper.

---

## Complexity Landscape at a Glance

```mermaid
flowchart LR
    A["MST (1991) Congruence Stabilization<br/>Ω(√log n) — known lower-bound route"] -->|"S234: one explicit gadget<br/>(selected Lean lemmas)"| B["Specific modulus obstruction<br/>not a universal method barrier"]
    A -->|"Candidate construction:<br/>Thue–Morse + pseudo-division"| C["Restricted Nested Floors:<br/>Conjectural Ω(log n) bounds"]
    A -->|"Non-Stabilizing PARITYₙ Attack"| D["Real Linear: Ω(n / log n)<br/>Bounded small-gate hybrid<br/>Mul-Free: restricted Ω(log n)"]
    C --> E["Unrestricted Gap Still Open<br/>Ω(√log n) ≤ T_B(n) ≤ O(√n)"]
    D -->|"S241: general Gowers identity<br/>+ finite n=12 experiments"| E
    E -->|"Additional IDEM circuit lower bound needed"| F["Conditional only:<br/>possible Ω(√n) implication"]
```

---

## Core Results & Honest Status

| Theorem | Scope | Headline Result | Verification |
| :--- | :---: | :--- | :---: |
| **Theorem 3.1(1)** (`S234`) | **Specific gadget** | Modulus obstruction for the stabilization gadget defined in the paper; not a universal limitation on all proof methods | Lean + Python components |
| **Theorem 3.1(2)** (`B-02` Filter) | **Specific families** | Square-root filter for the two fixed one-parameter matrix families analyzed in the paper | Lean + Python components |
| **Nested-floor conjecture** (`S226, S230–232`) | **Restricted $\mathcal{M}_B$** | Uniform even-prefix scale selection is proved with $C=36$; exact Case-A denominator, eventual Case-B residue-freezing, a one-step coefficient-height specialization bound, and $\mathcal R$-pseudo-division termination identities are proved, while all-reachable coefficient-height control, quantitative gcd-growth, equidistribution/nilmanifold, and the nested-floor branch-cell argument remain open | Not formalized |
| **Twin identities** (`S233, S237`) | **Algebraic examples** | Exact twin identity and Pell-6 example; universal $N^{1/3}-1$ separation withdrawn due to an infinite counterexample family | Lean 4 + Python |
| **Circuit calibration** | **Conditional** | An IDEM-specific TC lower bound would imply a computation-tree lower bound under the stated compilation hypothesis; not established here | Conditional derivation |
| **Fixed-shift Thue–Morse sandwich** | **Explicit family** | A greedy aligned-block recognizer recovers both prefix lengths and all four factors from $(N,E,R)$ in $O(\log n)$ Model-B operations | Analytic proof + exact Python regressions |
| **Coupled unknown-shift Thue–Morse sandwich** | **Explicit family** | Recovers unknown even shift and suffix length, then all four factors, in $O(\log n)$ via a strictly monotone suffix row-sum product; does not cover the separate prime-separated family | Analytic proof + exact Python regressions |
| **Selected algorithmic identities** (`S227–238`) | **Restricted claims** | Consecutive-remainder and $p$-adic identities; the universal Thue–Morse hard-core lower-bound claim remains unproved | Lean + Python components |
| **Theorem 7.1** (`S239–240`) | **Restricted subclasses** | Restricted analytic bounds; the branchwise adaptive hybrid bound is proved under the stated small-gate bounds without a common modulus; Lean covers only helper lemmas (pair cancellation and variable-divisor freezing) | Selected Lean lemmas + finite experiments |
| **Theorem 7.2** (`S242`) | **Proved upper bound** | Uniform S35 lemma proves an $O(\sqrt n)$ Model B parity algorithm; Python checks the actual-parameter $J=4$ error bound and a reduced-parameter extraction example; the analytic proof is not Lean-formalized | Analytic proof + component tests |
| **Theorem 7.3** (`S241`) | **General identity + finite data** | Gowers degeneracy bound; the base-digit IP packing identity and its $2^{m/2}$ sign-rank consequence are proved for a parameterized/nonuniform family (not a uniform constant-step Model B algorithm); the $n=12$ spectral comparisons are finite experiments only | Lean-independent proof + finite FFT/SVD |

> [!IMPORTANT]
> **Honest Scope:** The unrestricted lower bound for quadratic factorization remains $\Omega(\sqrt{\log n})$. This work analyzes one stabilization route and investigates restricted non-stabilizing subclasses. The nested-floor $\Omega(\log n)$ claims remain conjectural. Parity lower bounds are restricted-subclass results; the $O(\sqrt n)$ parity upper bound is proved for the stated Model B.

---

## Lean 4 Formalization

All **8 Lean 4.36.0 modules** sit at the repository root and compile with **zero external dependencies** (no Mathlib required). CI checks the build output for `sorry` and runs `#print axioms` on a selected list of 11 declarations; it does not audit every theorem. The Lean files prove specific algebraic identities and helper lemmas, not the paper's nested-floor lower-bound argument.

<details>
<summary><b>Click to expand: Selected Paper-to-Lean-4 Traceability Matrix (8 modules; not a complete theorem audit)</b></summary>

| Paper Reference | Lean 4 Module | Selected declarations and audit status |
| :--- | :--- | :--- |
| Lemma 2.2 | [`B05Lean/PrimitiveIdem.lean`](B05Lean/PrimitiveIdem.lean) | `idem_identity`, `primitive_content`, `unique_primitive_factorization` |
| Definition 2.3 | [`B05Lean/RRingNormalForm.lean`](B05Lean/RRingNormalForm.lean) | `RElemVal.eval_mul`, `even_odd_monomial_disjoint`, `even_degree_ne_linear` |
| Thm. 3.1(2), Def. 4.1 | [`B05Lean/SandwichAndB02Filter.lean`](B05Lean/SandwichAndB02Filter.lean) | `sandwich_det_one`, `sandwich_a11_decomp`, `b02_filter_S1`, `b02_filter_S2` |
| Lemma 3.2, Thm. 3.1(1) | [`B05Lean/PadicNewtonWindow.lean`](B05Lean/PadicNewtonWindow.lean) | `vpRat_normalize`, `vpRat_mul`, `vpRat_add_ge`, `newton_window_lemma`, `s234_ultrametric_Ck_dominance` |
| Lemmas 3.3–3.4 | [`B05Lean/PolyaAndS234Barrier.lean`](B05Lean/PolyaAndS234Barrier.lean) | `fwdDiff_evalPoly_eq`, `polya_factorial_mul_lead_int`, `polya_progression_p_val`, `s234_superexp_tower` |
| Selected twin identities | [`B05Lean/TwinDichotomy.lean`](B05Lean/TwinDichotomy.lean) | `s237_twin_identity`, `v3_pell6_exact`; no universal same-$N$ separation theorem |
| Selected algorithmic invariants | [`B05Lean/S227_BarrierInvariants.lean`](B05Lean/S227_BarrierInvariants.lean) | `s225_line1009_counterexample`, `s227_consecutive_gcd`, `s234_primitivity_invariant`, `s202_exact_freeze` |
| Selected parity helper lemmas | [`B05Lean/Step1ParityAndCarry.lean`](B05Lean/Step1ParityAndCarry.lean) | CI axiom-audits `batch_legendre_carry_cancellation`, `tmTable_bit`, `mul_free_affine_tail_freeze`; `tmSign_pair_cancel`, `tmSign_three_consec_bound`, and `tmSign_interval_witness` are build-checked only. The S35 power-lookup proof is in the paper and is not Lean-formalized. |

</details>

---

## Quick Start

```bash
# Build the Lean library
lake build

# Run the exact-arithmetic and regression checks used by CI
pip install numpy
python verification/verify_b05_s226_s229.py
python verification/verify_round3_tomography.py
python verification/verify_s237_s238_sandwich.py
python verification/verify_step1_parity_master.py
python verification/probe_step1_round2_rigidity.py
python verification/test_repair_regressions.py
```

<details>
<summary><b>Click to expand: Repository Structure & Paper Compilation</b></summary>

```text
.
├── .github/workflows/ci.yml      # Lean 4 build, zero-sorryAx audit & Python CI
├── B05Lean/                      # 8 zero-dependency Lean 4.36.0 modules
├── B05Lean.lean                  # Root Lean library import
├── lakefile.toml                 # Lake 5.0.0 manifest
├── lean-toolchain                # Pinned to leanprover/lean4:v4.36.0
├── paper/                        # LaTeX source (PDF not regenerated on this repair branch)
│   ├── main.tex                  # Current audited LaTeX source
│   ├── nips_2017.sty             # Official NIPS 2017 style file
│   └── references.bib            # Verified bibliography
├── verification/                 # Exact-arithmetic experiments and regression scripts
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
