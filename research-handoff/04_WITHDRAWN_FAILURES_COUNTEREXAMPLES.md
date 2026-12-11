# 已撤回路线、反例与禁止重复的工作

本文件是防止“钻牛角尖”的核心。重新开启某条路线必须先提供新的假设、模型变化、反例修正或算法证据。

## 1. 通用嵌套 floor 小高度界：已被反例否定

**撤回命题：**任意深度 \(T\) 的嵌套 floor 计算，其稳定化系数高度满足类似 \(\log H_{\rm stab}\le2^{O(T)}\) 的统一界。

**反例：**固定提交中的 `lem:floor-height-blowup`，构造
\[
M_{j+1}=M_j^{D-2},\quad D=2^r,\quad M_s=2^{(D-2)^s}.
\]
深度 \(O(T)\) 时可使稳定常数 bitlength 达到 \(2^{\Omega(T^2)}\)。

**为什么停止：**普遍命题为假。

**允许重新开启的唯一方式：**明确限制到特定 \(\mathcal R\)-Case-B 可达程序，并证明该 gadget 不可嵌入或某个更强不变量排除爆炸。不能再尝试证明“任意嵌套 floor”的同一普遍界。

## 2. 长欧几里得轨迹/长连分数：不是复杂度下界

**已知捷径：**
- 固定商 2 的重复块由固定 \(2\times2\) 矩阵幂压缩，长度 \(m\) 的已知块用 \(O(\log m)\) 次算术操作。
- 已知 shift/length 的 Thue–Morse 连分数块由二态矩阵递推压缩，\(O(\log m)\)。
- 固定 shift 的实际双侧 TM sandwich 可从 \((N,E,R)\) 在 \(O(\log n)\) 恢复全部因子。
- 耦合未知 shift 的 sandwich 也可在 \(O(\log n)\) 恢复未知偶 shift 和因子。

**为什么停止：**轨迹长只说明经典 Euclid 迭代多，不说明所有 Model B 算法都必须逐步运行 Euclid。

**允许重新开启：**必须构造不受现有矩阵压缩/前缀识别影响的新族，并对输入本身的隐藏参数恢复给出真正的算法攻击。

## 3. 固定/耦合 Thue–Morse sandwich：已被 \(O(\log n)\) 恢复算法击穿

**撤回：**把这些显式家族称为不可压缩或“hard-core”。

**证据：**
- `thm:tm-sandwich-log-recovery`；
- `thm:tm-unknown-shift-recovery`；
- `test_fixed_shift_tm_sandwich_is_logarithmically_recoverable`；
- `test_coupled_unknown_shift_tm_sandwich_is_logarithmically_recoverable`。

**未解决的更广问题：**不带耦合矩阵不变量的一般未知 shift 恢复，或其他完全不同的 family。不能把“TM 前缀有很多候选移位”当成完整输入的算法下界。

## 4. Case-A 外部 gcd 互素性：原先的普遍假设错误

**撤回命题：**构造自动保证
\[
\gcd(U_2V_2,\widetilde\Phi_Q(X_1,Y_1))=1.
\]

**反例：**取 \(P=R^2,Q=N\)，则 \(\Phi_Q(x,y)=x^2\)，在检查的 44-letter prefixes 中
\[
\gcd(U_2V_2,X_1^2)=117>1.
\]

**后续修复：**对每个固定 reduced pair 选择适当偶移位，使用 resultant 控制 gcd；另有 bounded degree/height 的 uniform prime-separated construction。它们仍不等于一般 factorization lower bound。

## 5. 有理根定理：非零不等于数值大

**反例：**
\[
(X,Y)=(64,45),\quad
\Phi(x,y)=x^2-19xy+25y^2,
\]
有
\[
\Phi(64,45)=1,
\]
且三个系数绝对值均小于 \(\min(64,45)\)。

**撤回：**仅凭有理根定理、非零性和低次数/低系数，就推出分母至少是 \(X^\epsilon\)。

**后续要求：**必须利用固定低深度可达表达式、统一高度限制或其他额外结构；不能再从“非零”直接推出“很大”。

## 6. 同一 N 分离 / N^(1/3) 不确定性：普遍版本撤回

论文给出无限反例族：对任意奇数 \(m\ge3\)，
\[
M_1=\begin{pmatrix}m&2\\(m-1)/2&1\end{pmatrix},\qquad
M_2=\begin{pmatrix}2&m\\1&(m+1)/2\end{pmatrix}.
\]
两矩阵均为正整数 determinant-one，且有相同 \(N=2m\)，但 \(E_1=m\)、\(E_2=m+1\)，所以
\[
|E_1-E_2|=1
\]
对任意大 N 都成立。这直接否定早期声称的普遍 \(|E_1-E_2|\ge N^{1/3}-1\)。

**保留：**S237 twin identity、Pell-6 具体恒等式和在明示假设下的代数不等式。

**不保留：**对所有同 N 输入的普遍 \(N^{1/3}\) 分离定理。

## 7. S225 单步 consecutive-GCD 推理：有明确反例

Lean `s225_line1009_counterexample`：
- \(L=26,R=15,(u,v)=(1,2),h=1\)；
- \(R_2=3\)，\(\gcd(R_2,R)=3\ne1\)；
- \(\gcd(T_2,B)=156\ne G_1=52\)。

**后续修正：**S227 改为相邻 normalized remainders 互素时的精确 gcd 不变量。不要恢复旧的单步 gcd 断言。

## 8. Parallel arbitrary-real linear floors 的 parity 下界：撤回

旧说法：任意 \(k\) 个平行实系数线性 floor bit 的 Boolean 组合若与 PARITY 有相关性，则 \(k=\Omega(n/\log n)\)。

**撤回原因：**
- Dirichlet/Beurling–Selberg 草图没有统一控制 floor discontinuities 附近的异常输入；
- correlation threshold 没有精确定义；
- interval Gel'fond estimate 本身不能推出该结论。

**允许保留：**已证明的 interval exponential-sum bound 和其他明确受限 parity 模型结果。

## 9. Parity 的旧系数 n/2：撤回并修正

原 path count 没有一致计入输出多项式根和全部分支。现有正确表述是
\[
T\ge n/\log_2 6-O(\log n)
\]
且只针对排除 floor 和 exact-division 的 arithmetic tree \(\{+,-,\times,<,=,>\}\)。

不要恢复更强的 \(n/2\) 系数，也不要把该结论扩展到含 floor/exact-div 的 unrestricted Model B。

## 10. Scaling symmetry 不构成 reduction no-go

论文中的 scaling action 显示某个 \((g_1,g_2,u,v)\) parameterization 不是 injective。但非单射本身不能排除 polynomial/arithmetic reduction。不得声称已经证明 UFD-based reduction no-go theorem。

## 11. 其他必须保留的撤回/未证明项

- 不声称一般 Model B PARITY 有非平凡下界。
- 不把二次因式分解的 \(\Omega(\sqrt{\log n})\) 自动转移到 PARITY。
- 不声称无条件 \(\Omega(\sqrt n)\) 因式分解下界或 \(\Theta(\sqrt n)\)。
- 不声称 GCD circuit lower bound 自动给出 IDEM 的 TC lower bound；论文中只是条件性蕴含。
- 不声称 UFD-based reduction no-go theorem 已证明。
- 不声称 adaptive budget-doubling 已有复杂度定理。
- 不声称 prime-separated family 已抵抗所有算法捷径。
- 不声称 Thue–Morse transcendence / 非周期性意味着计算不可压缩。
- 不声称 JMW 1989 的常数除法模型下界直接覆盖 Model B。
- 不声称 Lean 8 模块形式化了整篇论文。

## 12. 重新开启路线的准入条件

任何 AI 想重新做上述方向，必须先写明：

1. 旧路线具体命题；
2. 旧反例或算法在哪里；
3. 新路线改变了哪个假设；
4. 为什么旧反例/算法不再适用；
5. 可复现的区分性测试；
6. 若测试失败，明确停止。

如果不能给出这六点，就不应重开该方向。