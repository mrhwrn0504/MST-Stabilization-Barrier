# MST 研究总交接包（截至 2026-12-13）

**包版本：** `MST-Research-Handoff-2026-12-13-r3`  
**项目：** Model B 下二次整系数多项式完全线性因式分解的计算树下界  
**GitHub：** https://github.com/mrhwrn0504/MST-Stabilization-Barrier  
**研究分支基准：** `repair/theorem-4-2` @ `6de7546279c72b890c5b8bb9b402ed95412ade94`  
**主分支基准：** `main` @ `04ee1f3b232db149a589385f5b9f568fed94d3de`  
**PR #1：** Open / Draft，未合并  
**最新仓库 CI：** Run #200，两个 job 均 success（Lean 4.36.0 Build & Axiom Audit；Python Exact Arithmetic Verification）。

> **先读结论：总猜想没有解决。** 一般 Model B 完全因式分解的目标下界仍是 \(\Omega(\log n)\)，目前不能声称已经证明。现有全模型基线仍按 \(\Omega(\sqrt{\log n})\le T_B(n)\le O(\sqrt n)\) 记录。若接手 AI 只记住一件事：先读本页，再读 `02_MASTER_RESEARCH_LEDGER.md`、`03_FAILURES_AND_COUNTEREXAMPLES.md`、`04_OPEN_PROBLEMS_AND_STOP_RULES.md`，然后才打开各轮原始报告。

---

## 1. 这份包要解决什么问题

本包不是宣传性摘要，而是基于当前可取得的 Library 资料、既有 handoff 压缩包、研究分支源码、论文稿和可复现脚本整理的研究数据库。它不是所有历史聊天的逐字导出；若某个未取得的分支对话含有新材料，应先作为新来源核对后追加，不能猜测补写。必须保留：

- 已证明的恒等式、引理和受限下界；
- 仅由 Python 精确整数测试支持的结果；
- Lean 已形式化的确切范围；
- 被撤回、被反例击穿或被快速算法攻破的路线；
- 仍开放的证明义务、参数约束和停止规则；
- 论文、分支、PR、脚本、测试结果的精确版本定位。

**不要把聊天中的“看起来成立”升级为定理。** 资料中的状态标签：

| 标签 | 含义 |
|---|---|
| `P` | 文档中给出了完整解析证明；仍需独立审稿，不能自动视为已发表定理 |
| `L` | 对明确列出的 Lean 声明完成形式化；不代表整篇证明形式化 |
| `T` | Python / 精确整数脚本在列出的有限实例上通过 |
| `E` | 有限实验、样本或启发式观察 |
| `C` | 候选构造 / 证明框架，关键义务未完成 |
| `W` | 已撤回、已被反例否定，或按原表述不成立 |
| `U` | 尚未解决或证据不足 |

一个结果可以同时标为 `P+T`，但若未 Lean 形式化就不能写成 `L`。

## 2. 必读顺序（请勿跳过）

1. `00_README_FIRST.md`：项目目标、版本与交接规则。
2. `01_PROJECT_MODEL_AND_NOTATION.md`：Model B、IDEM、R-ring、输入规模和符号。
3. `02_MASTER_RESEARCH_LEDGER.md`：所有主题的当前状态，含证据等级。
4. `03_FAILURES_AND_COUNTEREXAMPLES.md`：撤回项、反例、快捷算法和容易重复踩的坑。
5. `04_OPEN_PROBLEMS_AND_STOP_RULES.md`：当前最值得做的证明义务及停止条件。
6. `05_CHRONOLOGY_AND_DECISIONS.md`：第 1–6 轮、两个第 8 轮分支，以及版本纠错顺序。
7. `06_REPOSITORY_AND_REPRODUCIBILITY.md`：GitHub 固定提交、文件树、CI 和脚本入口。
8. `07_AI_HANDOFF_PROTOCOL.md` / `08_NEXT_AI_PROMPT_EN.md`：接手工作规范。
9. `prior/`：第 1–6 轮、第 8 轮两份完整报告和 `MST_proofs.md`。
10. `MST_branch.md`、`MST_proofs.md`、对应 PDF、`verification/`：论文草稿与脚本。

## 3. 当前最重要的结论（先给接手者一张地图）

### 3.1 仍然成立、应当复用的主结果

- **Native primitive IDEM embedding：** 若 \(M=\begin{pmatrix}h&g\\a&b\end{pmatrix}\in SL_2(\mathbb Z_{>0})\)、\(hb-ga=1\)，令 \((N,E,R)=(hg,hb,ab)\)，则 \(E^2-E=NR\)，且
  \[
  NX^2+(2E-1)X+R=(hX+a)(gX+b).
  \]
  该因式分解本原且唯一（因子交换、整体符号除外）。
- **S234 特定稳定化 gadget：** 在论文明确给定的 gadget 上，稳定算术级数模数满足 \(\log L=2^{\Omega(T^2)}\)；只针对该 gadget，不是所有稳定化方法的通用障碍。
- **R-ring 局部理论：** Case-A / Case-B 齐次形式二分、伪除法恒等式与终止、Case-B 固定 residue class 冻结、单次伪除法高度界、单次 residue specialization 高度界、exact-division 一参数定性 AP 稳定化。
- **纯 Case-B 余数幂链：** \(D\ge4\) 偶数、\(M_0=2\)，重复
  \[
  Q_j=\left\lfloor\frac{E^D}{E+M_j}\right\rfloor,\quad M_{j+1}=E^D-Q_j(E+M_j)
  \]
  在精确阈值 \(E>M_s-M_{s-1}\) 下得到 \(M_j=2^{D^j}\)。每轮严格属于仓库 R-ring Case-B，内部伪除法乘数 \(C=1\)，末端 freeze 修正为 \(-M_j^{D-1}\)。深度 \(T=O(r+s)\) 时最终常数 bitlength 可达 \(2^{\Omega(T^2)}\)。这不是因式分解下界。
- **同 E、不同 gcd 的合法 IDEM 双见证：** CRT 可构造 \((N_1,E,R_1)\)、\((N_2,E,R_2)\)，共享 E 但要求不同的本原因式分解。基底构造成立；它本身不保证任意计算树同路径。
- **标准欧几里得链受限下界：** 只适用于严格标准递推 \((r_{i-1},r_i)\mapsto(r_i,r_{i-1}\bmod r_i)\)，不允许每轮任意注入新的被除数。
- **第八轮两项局部工具：** 因子敏感的 h-adic 幂放大约束；一参数多项式商链的二步反转 jet 恒等式 (JQ) 与创新预算不等式候选。两项都未解决一般猜想。

### 3.2 已经失败、必须避免重做的路线

- 原 Mansour GCD generator \(u_{i-1}=\lambda_i u_i^{\delta_i}+u_{i+1}\) 保持 gcd，但不保持所需方向的 IDEM 整除条件；旧 GCD coprimality 下界不能转移到 IDEM promise set。
- 在原嵌套 path set 内直接用线性 lift 替代幂 lift，受到 power separation 与 floor remainder 双重阻碍。
- “Case-B 高度巨大，所以任何因式分解算法都必须计算它”不成立；高度 gadget 不是算法必要路径。
- 长连分数尾部不是计算树下界；固定 shift 和耦合未知 shift 的若干 Thue–Morse 家族已有 \(O(\log n)\) 恢复。
- 只证明 R-ring 寄存器次数偶数不足以排除 Floor 后出现一次寄存器；若隐藏行和可用，四个 Floor 余数恒等式能产生 \(Vh,Va,Ug,Ub\)。
- pseudo-division 权重乘积不等于真实系数高度；已有一元商链让权重积达到 \(2^{\Theta(T^2)}\)，而实际系数位长远小于该粗界。
- 不能用“列和是素数”或“有理根定理非零”未经核对地推出所有 Case-A 分母都有幂级别下界；固定次数/高度、实际乘数、resultant 和根避让条件必须逐一核验。

## 4. 版本与来源的冲突处理

本包包含早期 `r1/r2` handoff 的历史文件。它们是历史快照，不是当前状态。特别是旧 `history/03_RESEARCH_LEDGER.md` 中曾把 GCD→IDEM 生成器提升写成可行；该说法已由 Round 1 / Round 4 审计撤回。请以 `02_MASTER_RESEARCH_LEDGER.md` 和 `03_FAILURES_AND_COUNTEREXAMPLES.md` 为当前规范。

Round 6 对 Case-A 交叉互素的审计报告与合并稿中对 `paper/main.tex` 的行和定义存在解释冲突。本包不静默抹平：源码第 530 行附近定义 `U_2=u_1+v_1, V_2=u_2+v_2`（列和）；第 1215–1325 行另有固定 degree/height 下通过 prime-separated 参数显式确保互素的构造；第 1840 行附近又撤回了先前不带附加条件的 universal denominator claim。当前正确处理是：**无条件 universal claim 已撤回；显式 bounded-degree/height prime-separated lemma 只在其完整假设下保留为源码中的候选/局部结果，必须独立复核其与后文撤回 remark 的范围是否一致；无论如何，它不提供对所有 Model-B 捷径的抵抗性。**

Round 7：当前 Library 与可取得的交接文件中没有找到独立命名的 Round 7 报告。本包不补造不存在的轮次；若未来找到对应源文件，应作为新增历史材料加入。

Round 8 有两份并行研究报告：
- `MST_Round8_Joint_Quotient_Elimination.md`：先记录的商链反转恒等式与高权重链；
- `MST_Round8_Factor_Sensitive_Height_and_First_Ideal_Entry.md`：因子敏感高度和第一理想进入问题。

不要把两份报告的候选义务误认为已经合并成一条完整证明。

## 5. 本包结构

```text
00_README_FIRST.md
01_PROJECT_MODEL_AND_NOTATION.md
02_MASTER_RESEARCH_LEDGER.md
03_FAILURES_AND_COUNTEREXAMPLES.md
04_OPEN_PROBLEMS_AND_STOP_RULES.md
05_CHRONOLOGY_AND_DECISIONS.md
06_REPOSITORY_AND_REPRODUCIBILITY.md
07_AI_HANDOFF_PROTOCOL.md
08_NEXT_AI_PROMPT_EN.md
09_SOURCE_INDEX.md
MST_branch.md
MST_proofs.md
MST_branch.pdf
MST_proofs.pdf
MST_review.patch
history/                  # r2 旧 handoff 原样保留，视为历史快照
prior/                    # 第 1–6 轮和第 8 轮原始完整报告
verification/              # 基线及各轮精确整数脚本
checks/                    # 原结果摘要与本次重跑结果
archives/                  # 旧交接包、Round 4–6、Round 8 原始包
SHA256SUMS.txt
MANIFEST.json
```

## 6. 本次重跑验证的范围

本次在当前工作容器中重新运行了 7 个原有 round-specific Python 脚本，以及 1 个 2026-12-13 新 CRT 候选脚本，均 exit 0：

- `verify_caseB_idem_height_chain.py`
- `verify_pure_caseB_remainder_powering.py`
- `verify_mst_round4_combined_audit.py`
- `verify_mst_round5_diagonal_twins.py`
- `verify_mst_round6_floor_remainders.py`
- `verify_mst_round8_factor_sensitive_height.py`
- `verify_mst_round8_joint_quotients.py`
- `verify_same_first_coordinate_nested_CRT_candidate.py`（新候选，仅验证基础 CRT，不验证共同路径）

输出保存在 `checks/current_replay_results.txt`。这些是精确整数 / 有限随机有理样本 / 有限参数回归，不是 Lean 证明，也不覆盖所有程序。`verify_branch.py` 与总合并脚本 `verify_mst.py` 已随包保留，但本次没有将它们计入“重跑通过”；请勿把它们与本次 7 个 exit-0 脚本混淆。仓库 CI #200 是独立的 GitHub Actions 记录，详情见 `06_REPOSITORY_AND_REPRODUCIBILITY.md`。

## 7. 给下一位 AI 的第一条指令

先不要急着发明新构造。先读 `04_OPEN_PROBLEMS_AND_STOP_RULES.md`，从“第一理想进入”或“反转 jet 创新界”中选一个明确命题，写出完整假设、定义域、输入位长和可证伪的最小测试。每次必须至少从代数、模型/定义域、参数位长、分支/AP 占用、算法捷径、反例六个角度审计；若发现捷径或反例，先更新失败账本，再继续。
