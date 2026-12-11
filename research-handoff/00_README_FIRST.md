# MST-Stabilization-Barrier：研究交接资料包

**版本：** 2026-12-11  
**资料包版本：** `handoff-2026-12-11-r1`  
**仓库：** https://github.com/mrhwrn0504/MST-Stabilization-Barrier  
**固定研究基准：** `repair/theorem-4-2` @ `6de7546279c72b890c5b8bb9b402ed95412ade94`  
**主分支基准：** `main` @ `04ee1f3b232db149a589385f5b9f568fed94d3de`

---

## 这是什么

这不是普通摘要，而是为其他 AI、数学合作者和未来研究对话准备的**可接手研究档案**。它的目标是避免：

1. 重复证明已经证明的恒等式；
2. 重新尝试已经被反例否定的普遍命题；
3. 把有限 Python 测试误当成定理；
4. 把 Lean 编译通过误当成整篇论文已经形式化；
5. 把长欧几里得轨迹误当成计算树下界；
6. 把局部稳定化结果误当成对所有 Model B 算法的下界；
7. 在失败路线中不断增加补丁，而不检查是否存在更简单的替代路线。

**本资料包的数学状态以仓库固定提交和对应论文源文件为证据基准。** 聊天记录只用于补足研究历史和研究者意图；聊天中的结论若未在固定版本源文件、证明或测试中找到支持，一律标记为“待核实”，不能升级为已证明结果。

## 必读顺序

1. `01_AI_HANDOFF_PROTOCOL.md`：任何新 AI 必须先读。
2. `02_PROJECT_AND_MODEL.md`：目标、模型、符号和归约约定。
3. `03_RESEARCH_LEDGER.md`：全部主要成果及证据位置。
4. `04_WITHDRAWN_FAILURES_COUNTEREXAMPLES.md`：已经失败、撤回或被反例否定的路线。
5. `05_OPEN_PROBLEMS_AND_STOP_RULES.md`：真正未解决的问题、优先级和停止条件。
6. `06_REPO_MAP_REPRODUCIBILITY.md`：仓库文件、CI、Lean、Python 和复现方式。
7. `07_BIBLIOGRAPHY.md`：主要文献及它们能/不能支持什么。
8. `08_GCD_IDEM_BRIDGE.md`：GCD—IDEM 新路线的完整代数推导。
9. `09_LINEAR_LIFT_CANDIDATE.md`：线性生成链候选及其关键障碍。
10. `10_CHANGELOG_AND_MILESTONES.md`：主要历史节点与关键提交。
11. `source_snapshot/structured_gcd_bridge.md`：固定提交中的 GCD 研究笔记原文快照。

## 一句话研究结论

目标仍是证明一般 Model B 二次整数因式分解复杂度的更强下界，当前没有证明 \(\Omega(\log n)\)。已经取得的成果主要是：特定 S234 稳定化障碍、R-ring 伪除法与若干稳定化引理、Thue–Morse 显式家族的 \(O(\log n)\) 快速恢复算法、prime-separated Case-A 分母构造、受限 PARITY 结果、Lean 辅助形式化，以及新近的 GCD—IDEM 精确代数桥梁。真正的定量瓶颈仍然存在。

## 固定版本与状态

| 项目 | 本次核对值 |
|---|---|
| 仓库默认分支 | `main` |
| `main` HEAD | `04ee1f3b232db149a589385f5b9f568fed94d3de` |
| 研究分支 | `repair/theorem-4-2` |
| 研究分支 HEAD | `6de7546279c72b890c5b8bb9b402ed95412ade94` |
| PR | #1，Open / Draft，未合并 |
| PR 提交数 | 213 |
| PR 修改文件 | 10 |
| PR 统计 | +4221 / -254 |
| 最新 CI | #200，`success`，对应研究分支 HEAD |
| Lean | 8 个模块；CI 对选定 11 项声明做 `#print axioms` 检查 |
| PDF | `paper/main.pdf` 是旧版；最新 LaTeX 源码没有在该分支重新生成 PDF |

链接：
- [仓库](https://github.com/mrhwrn0504/MST-Stabilization-Barrier)
- [研究分支](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/tree/repair/theorem-4-2)
- [PR #1](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/pull/1)
- [固定提交](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/commit/6de7546279c72b890c5b8bb9b402ed95412ade94)
- [最新论文源码](https://github.com/mrhwrn0504/MST-Stabilization-Barrier/blob/6de7546279c72b890c5b8bb9b402ed95412ade94/paper/main.tex)

## 可信度标签

- **P（Paper proof claim）**：固定论文源码中给出了完整解析证明；仍建议独立审稿，不等于 Lean 形式化。
- **L（Lean checked）**：特定 Lean 声明通过编译；只有 CI 列出的 11 项接受公理审计。
- **T（Tested）**：Python 精确算术或回归测试通过；测试只验证有限实例/具体恒等式，不替代普遍证明。
- **E（Experiment）**：有限参数、数值或谱实验。
- **C（Conjecture）**：猜想或待证明路线。
- **W（Withdrawn）**：已撤回、不应再作为有效结论。
- **U（Unverified）**：跨对话提出但尚未在固定源码中核实。

同一条成果可以有多个标签，例如 `P+T` 或 `L+T`。不要把 `T` 自动升级成 `P`，也不要把 `L` 自动升级成“整篇论文形式化”。

## 包的边界

本包是**研究交接资料**，不是完整 Git 仓库的二进制镜像。它包含关键数学推导、状态账本、失败路线、可复现命令、固定提交链接、文件 SHA 和 GCD 原始研究笔记。完整源码仍以固定 Git 提交为准。若仓库 HEAD 已变化，先比较新旧提交，再更新本包，不要悄悄把新版本混进旧状态。