# 开放问题、优先级与停止规则

## 0. 最高层判断

当前不是“缺少一个漂亮构造”，而是缺少一个能把局部代数困难变成**任何正确计算树都必须付出的深度成本**的必要性定理。任何路线若只构造出一个很高、很复杂、很长的中间量，但没有证明算法必须计算它，都不能推出下界。

建议把所有技术义务归并为四条主线：

1. 隐藏因子 h 如何进入计算树生成的理想 / 寄存器（第一理想进入）；
2. 多层 Floor 商链是否有联合消元 / 创新预算界；
3. IDEM / R-ring 多参数输入族上的分支、AP、位长占用如何定量控制；
4. 主动算法捷径与 exact-division 抵消是否被排除。

GCD path、prime-separated、Thue–Morse、Case-B gadget 是研究工具或候选实例，不是必须全部完成的独立定理。

## 1. P0：第一理想进入引理（Round 8A）

### 目标命题

选取平衡、泛型的正 SL2 IDEM 矩阵族，使
\[
h\ge X_{\max}^{\alpha}
\]
其中 \(X_{\max}=\max(|N|,|E|,|R|)\)，\(\alpha>0\) 为绝对常数。令 \(\mathcal I=h\mathbb Z\)。对深度 T 的 Model B 计算树，证明若它输出 h（或等价地恢复完整 primitive factor），则必然发生以下某一高复杂度事件：

- 一条长度至少 \(2^{\Omega(T)}\) 的有效模 h 对齐链；
- 一个次数 / 模数 / 整除证书复杂度至少 \(2^{\Omega(T)}\)；
- exact division 中发生了可证明需要同等复杂度的隐藏公共因子抵消。

### 已知局部事实

- 路径寄存器大小：\(\log(2+B_T)\le c2^T\log(2+X_{\max})\)。
- 若非零寄存器 z 被 \(h^e\) 整除且 h≥Xmax^α，则 e=Oα(2^T)。
- 若 P,Q∈hZ，则 Floor 余数 P−qQ 仍属于 hZ。
- 若 Q 是 h-unit，要使 P−qQ∈hZ 必须有 \(q\equiv PQ^{-1}\pmod h\)。
- exact division 可能同时消去分子分母中的 h-adic 因子，必须单独跟踪。

### 下一步可做的具体工作

1. 定义每个寄存器的 h-adic valuation（包括 0、负数和有理表示的规范约定）。
2. 对 +、−、×、Floor、exact division 分别写出 valuation transition rule；Floor 分成 P,Q 都在 I、Q 为 h-unit、Q 含部分 h-adic 因子三类。
3. 追踪“第一次离开 I”和“第一次重新进入 I”的时间；不允许把 Q 是 unit 的情形一笔带过。
4. exact division 需追踪分子与分母的 valuation 差，而不是只看结果寄存器大小。
5. 尝试将模 h 对齐条件转成多项式根数、CRT 或有限域计数；必须给出参数族上的 uniform bound。
6. 先做最小深度的 exact-integer 反例搜索，主动寻找低成本第一理想进入的反例。

### 停止条件

若发现一个统一常数步 / O(log T) 算法可以从输入产生 h，先分析它是否已构成更强反例；若是，则放弃该困难族。若某个“valuation 不变量”在一个 h-unit divisor 上失败，必须先修复分类，不能靠增加 p-adic 引理堆叠。

## 2. P0/P1：反转 jet 的联合创新预算（Round 8B）—— **已触发停止规则 5（W + L + T，2026-12-15）**

> **最新状态：** 一般多项式被除数下的 $2^{O(T)}$ 反转 jet 创新预算猜想已被显式反例否定（见 `paper/main.tex` Theorem `thm:p02-reversed-jet-blowup`、`B05Lean.p02_chained_quotient_step`、`03_FAILURES_AND_COUNTEREXAMPLES.md` §11）：严格链式商序列 $P_{2j}=x^{2D-2}$、$P_{2j+1}=Q_{2j}Q_{2j+1}^2+(x^{D-1}-x^{2D-2})Q_{2j+1}+1$ 在每步均有非零余数与大次数差 $e_i=D-1$，但 $Q_{2s}^*(t)=1-2^{D^s}t$ 的 $[t^1]$ 系数位长在深度 $O(T)$ 下达 $2^{\Omega(T^2)}$。因此唯一存活的核心 P0 前沿收束为 **§1 第一理想进入引理（P0-1）**（及无首项抵消的受限反转 jet 子类）。

### 已知恒等式

对一参数多项式尾部的连续 Floor 商链，若 \(q_i=\lfloor P_i/Q_i\rfloor\) 稳定为多项式商或商减 1，且 \(Q_{i+1}=q_i\)，定义归一化反转 \(F^*(t)\)，则
\[
Q_{i+2}^*(t)\equiv Q_i^*(t)\frac{P_{i+1}^*(t)}{P_i^*(t)}
\pmod{t^{\min(e_i,e_{i+1})}}.
\]

### 目标命题

控制被除数反转 jet 的累计创新量。设
\[
\eta_i=\|P_i^*-1\|_{\rho_i},\quad \delta_i=\|Q_i^*-1\|_{\rho_i}.
\]
已有候选不等式
\[
\delta_{i+1}\le\frac{\delta_i+\eta_i}{1-\delta_i}+\gamma_i\rho_{i+1}^{e_i}.
\]
要证明或反驳：任意深度 T 的合法 Model B 商链，其 \(\sum_i\eta_i\)（或加权版本）受到计算树深度与被除数电路复杂度的可用上界约束。

### 具体工作

1. 从 JQ 恒等式出发，先处理同被除数、相邻被除数反转 jet 相同、被除数为当前商幂次三类。
2. 攻击多项式和式 \(A_iq_i^2+B_iq_iC_i+C_i^2\)，测试高权重链是否可变成真实高系数链。
3. 明确截断阶数、负除数符号归一化、首项系数为负、余数恰好为零的边界。
4. exact division 对应零余数分支，不能只用 Floor 的 ±1 修正处理。
5. 若想推广到 R-ring，必须给出多参数反转映射和环关系，不可直接把一元公式写成多变量结论。

### 停止条件

不要再试图证明“权重积 W≤2^{O(T)}”；高权重链已经否定该简单界。若某个高权重链的实际系数高度仍低，研究对象应改成反转 jet 创新量，而不是继续修补权重乘积估计。

## 3. P1：把一参数结果提升到 IDEM / R-ring 多参数路径

要完成：

- 选择一族正 SL2 矩阵参数化，输入系数位长与参数范围明确；
- 计算树的每个分支 / 每个取整 / 每个 exact division 的定义域保持；
- 同时处理 Floor 稳定、符号、整数边界、零分母、exact-division 有效域；
- 给出 AP modulus 与 threshold 的累计定量界；
- 证明允许输入窗口中存在足够多的参数点落在一个共同分支和 AP；
- 输出唯一性 / 列交换 / 整体符号处理完整。

**停止条件：**如果累计 modulus 或 threshold 已超过可用输入位长窗口，branch occupancy 论证失效。不能把“定性有限 AP”说成“有足够大的 AP”。

## 4. P1/P2：固定第二坐标水平平移的 GCD path set

候选生成器：
\[
x_{i-1}=x_i+\lambda_i y^{\delta_i},\qquad y\text{ 固定}.
\]
它保留 gcd、\(y\mid x(x-1)\) 和模同余，且能生成同 E 不同 gcd 的见证。

必须完成：
1. 证明完整计算树的共同路径 lemma，而不是只证明两条输入的几个基本 Floor 相同；
2. 处理 \(x_i\) 远大于 y 时的 Floor 余数稳定性；
3. 控制 \(\lambda_i\)、AP modulus、阈值和顶部输入 bitlength；
4. 与 IDEM 的完整因式分解输出唯一性结合；
5. 证明 coprimality predicate 不是只需一次余数即可判断。

**停止条件：**若旧幂分离条件迫使 λ 重新达到 y 的高次幂，或 Floor remainder 像 \(\lfloor Z/Y\rfloor\) 持续变化，停止在旧路径集上追加技术引理；先重设计 path set。

## 5. P2：prime-separated / diagonal-twin 的抗捷径性

必须同时攻击：

- 直接 gcd 路线 \(\gcd(N,E),\gcd(N,E-1),\gcd(E,R),\gcd(E-1,R)\)；
- 外部乘数路线 \(h/a,g/b,b/V,h/U\)；
- Round 6 的四个 Floor 余数输出 \(Vh,Va,Ug,Ub\)；
- 隐藏行和 X,Y、列和 U,V 的恢复；
- 平方根过滤、平方/立方余数、双素数模数、exact-division 共同因子消除；
- 重复 quotient block 的矩阵快速幂。

**停止条件：**若找到一个有效 O(log n) 恢复算法，就放弃该 family 作为超对数困难实例；不要继续加长 CF tail。

## 6. PARITY 方向（独立项目）

- unrestricted Model B PARITY 仍未解决；
- bounded-small-quotient / bounded-small-divisor hybrid 不能覆盖 quotient 和 divisor 同时很大的 gate；
- parallel arbitrary-real linear floors 的旧 \(\Omega(n/\log n)\) 说法已撤回。

不要把 PARITY 的受限下界转用为因式分解下界。

## 7. 每次新研究必须完成的六面审计

1. **代数：**恒等式是否精确？边界、符号、零值是否处理？
2. **模型：**每个节点是否真是 Model B 允许操作？exact division 定义域是什么？
3. **位长 / 参数：**输入位长、寄存器大小、构造深度分别是多少？有没有隐藏地免费使用巨大常数？
4. **分支 / AP：**是否能保证同一路径？模数、阈值是否在输入窗口内？
5. **算法捷径：**平方根、模幂、矩阵快速幂、商块压缩、GCD、exact division 能否绕过？
6. **反例：**先主动找小规模反例，再考虑一般化；测试通过不是普遍证明。

每次至少比较两个不同证明路线，不能只沿一条路线无限追加引理。
