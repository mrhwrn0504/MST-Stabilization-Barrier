# 研究历史与关键提交节点

PR #1 的研究分支有 213 个提交。这里不逐字复制全部 commit message，而是记录会影响未来决策的里程碑；完整历史应以 GitHub commit log 为准。下面列出的短 SHA 已在固定研究分支的 GitHub commit history 中核对。

## 主要阶段

### 2026-12-08：初始发布
- `6ab993361c8a` — initial release：论文、Lean 4.36.0 模块、exact verification suites。

### 2026-12-10：主张范围纠错、局部证明补全
- `d35e751b4368` — 撤回 unsupported Thue–Morse hard-core theorem，明确 denominator gap。
- `fc051bde1031` — 修正 sandwich scale，撤回不支持的 lower-bound claims。
- `04ee1f3b232d` — main 分支当前基准提交：修复 Def 4.1 / Thm 4.2 的 n-dependent balanced sandwich 和 Rational Root height bound。
- `5ef6a0b19294` — 证明 uniform even-prefix scale selection，显式常数 \(C=36\)。
- `c8373bd9c4d6` — 证明 uniform S35 lookup，关闭 parity upper-bound 的条件缺口。
- `73242ae63e8a` — 证明 exact R-pseudo-division termination 和 identity preservation。
- `83154fbc77e0` — 证明 Case-B residue freezing。
- `c3569ab78bb6` — 加入低高度但取值为 1 的二次型反例，显示 Rational Root Theorem 非定量。
- `a5f339cd39bd` — 固定 Case-A pair 的 aligned-shift denominator theorem。
- `418ad64e3d02` — one-call pseudo-division height/resultant bound。
- `1f181a243b33` — prime-separated algebraic slope + AP stabilization route。
- `dc3713ebf3d2` — 用 quantitative AP modulus/height gaps 替代不必要的 Weyl obligations。

### 2026-12-11：exact division、PARITY 范围、算法攻击
- `04f83dc4c749` — 修复 exact-division stabilization proof 的 denominator clearing。
- `03342b165276` — 撤回 unsupported parallel arbitrary-real linear-floor parity lower bound。
- `bf3c478310a2` — 将 floor-free parity lower bound 明确限定为排除 exact-division gates。
- `233a31a24796` — 记录修正后的 parity lower-bound scope。
- `717f8e44c21b` — multiplication-free height/modulus/cell-count recurrence 的回归测试。
- `cc133ea7ca14` — 检验 affine floor perturbation estimate。
- `e0a55e7bb834` — 记录 coupled unknown-shift TM 的 \(O(\\log n)\) recovery。
- `9e5071027735` — 测试 generalized two-sided prefix transfer。
- `260530af6cf7` — prime-separated gcd proof 中显式加入 nonvanishing 论证。

### 2026-12-11：GCD—IDEM 桥梁与线性 lift 候选
- `9024f4e4759c` — structured GCD-to-IDEM bridge / many-point path idea。
- `058a78118c87` — 加入 structured GCD-to-IDEM 和 many-divisor occupancy regressions。
- `74c852921d3a` — 修正 many-point witnesses 以满足完整 GCD base-set constraints。
- `5ebe1df7cd21` — 修正 structured GCD witnesses 以满足完整 generator-set constraints。
- `9ace1ce43e57` — 澄清 GCD bridge 的 model strength 和 generator congruence。
- `458f9016a4d4` — 明确 path lemma 应用于 composed factorization-output tree。
- `a07b633fa78f` — 用直接 two-witness GCD transfer 替代不必要的 many-point argument。
- `f73be1b28a63` — 删除重复 GCD witness regression block。
- `de37f9cb7c08` — 将 GCD bridge assessment 与 two-witness proof 对齐。
- `6de7546279c7` — 记录 bounded-degree linear-lift alternative 及其 proof obligations；这是本资料包固定研究分支 HEAD。

## 最新 PR 信息

- PR #1：`[Draft] Repair mathematical claims and add counterexample regressions`
- base：`main` @ `04ee1f3b232db149a589385f5b9f568fed94d3de`
- head：`repair/theorem-4-2` @ `6de7546279c72b890c5b8bb9b402ed95412ade94`
- state：open，draft，未合并
- 213 commits，10 changed files，+4221 / -254
- CI #200 success

## 重要版本纪律

未来更新资料包时：
1. 记录新 `main` SHA 和研究分支 SHA；
2. `git diff old..new`；
3. 列出新增/修改/删除的定理与测试；
4. 更新撤回列表；
5. 若 PDF 仍旧，明确标记；
6. 不要把旧对话中某个 commit 的状态冒充为当前 HEAD。