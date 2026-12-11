# 仓库地图、验证方式与版本状态

## 1. 固定版本

- 仓库：`mrhwrn0504/MST-Stabilization-Barrier`
- 默认分支 `main`：`04ee1f3b232db149a589385f5b9f568fed94d3de`
- 研究分支 `repair/theorem-4-2`：`6de7546279c72b890c5b8bb9b402ed95412ade94`
- PR #1：Open / Draft，未合并；213 commits；10 changed files；+4221 / -254
- 最新 CI #200：success，head SHA `6de7546279c72b890c5b8bb9b402ed95412ade94`
- `paper/main.pdf` 是 previous version；该研究分支的最新 `paper/main.tex` 尚未生成新的 PDF。

## 2. 研究分支文件树

```text
.github/workflows/ci.yml
B05Lean.lean
B05Lean/
  PadicNewtonWindow.lean
  PolyaAndS234Barrier.lean
  PrimitiveIdem.lean
  RRingNormalForm.lean
  S227_BarrierInvariants.lean
  SandwichAndB02Filter.lean
  Step1ParityAndCarry.lean
  TwinDichotomy.lean
CITATION.cff
CONTRIBUTING.md
LICENSE
README.md
lake-manifest.json
lakefile.toml
lean-toolchain
paper/
  main.pdf                 # 旧版，未重新生成
  main.tex                 # 最新论文源
  nips_2017.sty
  references.bib
research/
  structured_gcd_bridge.md
verification/
  check_latex_structure.py
  probe_step1_round2_rigidity.py
  test_repair_regressions.py
  verify_b05_s226_s229.py
  verify_round3_tomography.py
  verify_s237_s238_sandwich.py
  verify_step1_parity_master.py
```

## 3. 论文章节与关键行号（固定提交）

- `paper/main.tex` 55–95：Preliminaries、IDEM、native primitive embedding、strict uniqueness。
- 97–269：S234 specific stabilization gadget、p-adic/Newton、Pólya、tower、S1/S2 square-root filters。
- 270–1925：R-ring pseudo-division、Case-A、Thue–Morse、prime-separated family、exact-division stabilization、height blow-up、Case-B、restricted nested-floor conjecture。
- 308：uniform even-prefix scale selection，\(C=36\)。
- 403：low-height quadratic form value-one lemma。
- 476：R-ring pseudo-division dichotomy/termination。
- 529：Case-A exact leading denominator identity。
- 585：fixed-pair shift-avoiding Case-A denominator.
- 718：TM block matrix compression。
- 774：exact CF prefix certificate。
- 806：two-sided TM prefix transfer。
- 873：fixed-shift TM \(O(\log n)\) recovery。
- 1034：coupled unknown-shift TM \(O(\log n)\) recovery。
- 1215：uniform root-avoiding bounded-quotient slope。
- 1298：prime-separated uniform Case-A denominator family。
- 1407：actual factor pair inherits CF tail。
- 1470：four gcd extraction routes inherit long tail。
- 1540：exact-division stabilization with height-bounded modulus。
- 1644：quadratic-in-depth stabilized floor height blow-up。
- 1713：one-call R-pseudo-division height bound。
- 1817：Case-B floor freezing。
- 1855：one-specialization coefficient-height bound。
- 1899：restricted nested rational floor \(\Omega(\log n)\) conjecture。
- 1926–2005：twin identities、Pell-6、conditional circuit calibration。
- 2006–2032：parameterized upper bounds、S227 invariants、continued-fraction experiments。
- 2033–2477：PARITY、Gel'fond、bounded-gate hybrid、S35 upper bound、IP packing、Gowers degeneracy。
- 2478–2505：Lean scope and Open Frontier。

## 4. Lean 模块

| 模块 | 主要内容 |
|---|---|
| `PrimitiveIdem.lean` | IDEM 恒等式、primitive content、唯一因式分解 |
| `RRingNormalForm.lean` | R-ring pair normal form、乘法 evaluation、奇偶支撑不相交 |
| `SandwichAndB02Filter.lean` | S1/S2 矩阵 determinant、entry decomposition、B-02 filter |
| `PadicNewtonWindow.lean` | p-adic valuation、Newton window、ultrametric dominance |
| `PolyaAndS234Barrier.lean` | forward differences、Pólya、progression valuations、tower |
| `TwinDichotomy.lean` | S237 twin identity、Pell-6、选定 product inequality |
| `S227_BarrierInvariants.lean` | S225 反例、S227 consecutive gcd、S234 primitivity、S202 freeze |
| `Step1ParityAndCarry.lean` | carry cancellation、popcount/TM helper、table bit、multiplication-free tail freeze |

**CI 公理审计的 11 项声明：**
`unique_primitive_factorization`, `b02_filter_S1`, `b02_filter_S2`, `newton_window_lemma`, `polya_progression_p_val`, `s234_superexp_tower`, `s237_twin_identity`, `s227_consecutive_gcd`, `batch_legendre_carry_cancellation`, `tmTable_bit`, `mul_free_affine_tail_freeze`。

这不是全仓库 theorem 的完整 axiom audit。部分 Lean 声明只 build-check，不在上述 11 项之内。

## 5. Python 测试覆盖（关键新增）

`verification/test_repair_regressions.py` 中有：
- `test_prefix_matrix_invariants_for_all_binary_partial_quotients`
- `test_sandwich_linear_entry_bounds_with_negative_offsets`
- `test_uniform_even_prefix_scale_selection`
- `test_same_N_unit_gap_infinite_family`
- `test_original_six_way_scale_is_inconsistent`
- `test_homogeneous_gcd_reconstructs_forms_with_x_y_factors`
- `test_pseudo_division_cases_have_exact_ring_identity`
- `test_caseB_residue_freezing_including_integer_limit_edges`
- `test_caseA_exact_leading_denominator_identity`
- `test_rational_root_nonvanishing_does_not_give_power_lower_bound`
- `test_caseA_cross_coprimality_is_not_automatic`
- `test_base_digit_ip_packing_exact`
- `test_caseB_residue_specialization_height_bound`
- `test_aligned_shift_avoids_caseA_external_gcd`
- `test_one_call_pseudodivision_height_bound`
- `test_prime_separated_uniform_caseA_family`
- `test_nested_floor_stabilized_height_blowup`
- `test_thue_morse_cf_blocks_are_logarithmically_matrix_compressible`
- `test_coupled_unknown_shift_tm_sandwich_is_logarithmically_recoverable`
- `test_two_sided_prefix_transfer_for_arbitrary_positive_right_matrix`
- `test_two_sided_transfer_all_small_positive_sl2_right_matrices`
- `test_unknown_thue_morse_shift_prefix_ambiguity_bound`
- `test_fixed_shift_tm_sandwich_is_logarithmically_recoverable`
- `test_mul_free_height_modulus_and_cell_count_recurrence`
- `test_padic_newton_remainder_and_translated_polya_coefficients`
- `test_mul_free_variable_divisor_tail_and_exact_exception_bounds`
- `test_exact_division_progression_stabilization_examples`
- `test_repeated_two_quotient_block_is_matrix_powerable`
- `test_structured_gcd_idem_embedding_and_generator_witnesses`

这些测试多为精确整数恒等式和有限参数回归。不要把有限参数穷举说成普遍定理证明。

## 6. 复现命令

Lean：
```bash
lake build
```

Python（CI 使用 Python 3.12，安装 numpy）：
```bash
pip install numpy
python verification/check_latex_structure.py
python verification/verify_b05_s226_s229.py
python verification/verify_round3_tomography.py
python verification/verify_s237_s238_sandwich.py
python verification/verify_step1_parity_master.py
python verification/probe_step1_round2_rigidity.py
python verification/test_repair_regressions.py
```

PDF（需本地 TeX Live；CI 不编译 PDF）：
```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## 7. 当前 CI 的准确范围

`.github/workflows/ci.yml`：
- Lean 4.36.0 build 8 modules；
- build log 检查 `sorry`；
- 对选定 11 项执行 `#print axioms` 并检查无 `sorryAx`；
- Python 3.12、安装 numpy；
- LaTeX 环境/label/ref 结构检查；
- 运行 6 个 Python verification/regression scripts。

CI #200 成功说明这些自动化任务在对应提交上通过。它不检查 PDF 是否最新，也不自动验证论文所有解析证明的正确性。

## 8. 固定文件 SHA

| 文件 | SHA |
|---|---|
| `README.md` | `d9c3a0f5ca731b3f7ec12e6330a09c94c37228a0` |
| `paper/main.tex` | `aa9b950fe2e678f4275672ef3e7b53a9b2d74dfb` |
| `paper/references.bib` | `1885355b1dcaf743c5eb680651c09137c3ed1269` |
| `research/structured_gcd_bridge.md` | `2b3a9883c8ec50fd6d75b8c86efd8b840ea1c112` |
| `verification/test_repair_regressions.py` | `b0a284de78b86e28ea14645fdf76fde4ff8d9c54` |
| `verification/verify_b05_s226_s229.py` | `550b84a0dcd43214310ec6084c26a89e9e520310` |
| `verification/verify_s237_s238_sandwich.py` | `28a6a041c3cac13061ea0bab265badd27cbaa74d` |
| `verification/verify_step1_parity_master.py` | `7e85022759384109367a33fc19dae9ffdeedfc50` |
| `.github/workflows/ci.yml` | `d963fd21750480110b82ed70ae354ea531b137c8` |