# 真正未解决的问题、优先级和停止条件

## 0. 不要把技术义务的数量误当成独立数学难题的数量

论文的 restricted nested-floor conjecture 列出四项定量义务；战略上可归并为三条主线：
1. 重复特化后的高度、content、模数和阈值控制；
2. 输入窗口中的分支/AP 占用率；
3. prime-separated 困难实例的抗捷径性。

GCD 路线有另一个生成链增长问题。它与前述问题有关，但不是一个必须同时解决的独立目标。

## 1. 原 Case-A / Case-B / prime-separated 路线

### A1. 重复 Case-B specialization 的累计高度

已知：
- 一次 \(\mathcal R\)-pseudo-division 有高度/content 界；
- 一次 Case-B residue specialization 有显式高度界；
- Case-B floor 在固定 residue class 上 eventually freeze；
- exact division 有一参数定性 AP 稳定化。

未解决：
- 这些界沿任意可达分支重复迭代后的高度；
- 所有 content multiplier 的累计增长；
- residue modulus 的乘积；
- stabilization threshold；
- 是否能找到与高度无关的代数不变量。

**成功标准：**对特定 \(\mathcal R\)-Case-B 可达链给出足够强的全局定量界，或找到绕过高度的证明。

**停止条件：**若只得到任意嵌套 floor 的通用命题，立刻对照 height-blow-up 反例；不要重做已被否定的普遍界。

### A2. AP / 分支占用率

定性 AP 稳定化只说明每条有限计算树可以细化为有限个算术级数，不保证：
- modulus 足够小；
- threshold 足够低；
- 允许输入规模内有足够多的 K；
- 同一 branch/progression 包含超过相关多项式次数的点。

**成功标准：**在允许的输入规模窗口中，证明某条路径和某个 progression 含有足够多的有效 \(K\)，可触发多项式恒等性矛盾。

**停止条件：**若 modulus/threshold 已大于可用窗口，原占用论证无效；需要新不变量或替代路线，而不是把“定性无限 AP”当作“定量大 AP”。

### A3. Prime-separated shortcut resistance

已知：
- 实际输入比值继承长 constant-2 CF tail；
- 四条 gcd extraction 路线继承相同长前缀；
- 已知重复商块可矩阵快速幂；
- 若隐藏参数 \(X,U,V\) 已知，有平方根恢复因子公式。

未解决：
- 是否能从 \((N,E,R)\) 以 \(O(\log n)\) 或更少操作恢复 \(X,U,V\)；
- 是否存在不经过 Euclid 的代数恢复；
- 是否有更强的平方根/同余筛选；
- 是否能从两个输入比值联合识别隐藏矩阵。

**成功标准：**给出对该具体 family 的 Model-B 算法攻击，或给出可证明的所有低深度路径不可能恢复隐藏参数的下界。

**停止条件：**找到有效 \(O(\log n)\) 恢复算法时，放弃该 family 作为超对数困难实例。

## 2. GCD—IDEM 路线

### B1. 先确认下界移植的每个模型细节

代数桥梁已建立；仍应逐项写清：
- GCD path theorem 的运算集；
- Model B 的运算集；
- rational division 如何模拟 Model B exact division；
- floor、比较、常数生成和部分定义域如何对应；
- 从 factorization output 到 Boolean gcd test 的附加步数；
- 两个 base witnesses 如何在同一个 path subset 中被生成；
- top pair 的 bitlength 是否满足原定理的 \(n\)-bit 约束。

不要只说“模型更强所以自动成立”；必须写出模拟映射。

### B2. 当前 \(\Omega(\log\log n)\) 结果的准确定位

Mansour 的二维 GCD path argument 提供 \(\Omega(\log\log n)\) 级别障碍。GCD—IDEM 转换把该障碍导入受限 IDEM 子族。

它弱于现有目标问题的 \(\Omega(\sqrt{\log n})\) 下界，所以当前不是数值上的下界突破。价值在于：
- 有一个独立代数 reduction；
- 两个见证足够，不需要多点根计数；
- 路径 lemma 可用于排除算法提前分离见证；
- 生成链提供一个可以改造的结构。

### B3. 线性 lift 的决定性实验

候选：
\[
x=\lambda y+z
\]
取 \(\lambda\) 为当前 congruence modulus 的倍数，使最高齐次部分 \(Q_d(\lambda,1)\ne0\)。代入后在 \(y\) 上做多项式除法，余数 \(R\) 满足 \(\deg_y R<d\)。若 \(y>z^A\)、\(A>D+1\)，候选估计形如
\[
|R/\widetilde Q|\le C_1y^{-1+(D-d+1)/A}.
\]

待证：
1. 多次除法后的系数高度和 modulus 是否可控；
2. sign cell 能否同时保留 gcd=1 和 gcd>1 两个见证；
3. 原 GCD path base set 的 \(x>y^{\alpha_1}\) power separation 如何替换；
4. 线性 lift 的 \(\lambda\) 是否因 power separation 被迫达到 \(\Omega(y^{\alpha_1-1})\)，抵消规模收益。

**关键停止条件：**若仍要求 \(x>y^{\alpha_1}\)，而 \(x=\lambda y+z\) 且 \(0<z<y\)，则
\[
\lambda>y^{\alpha_1-1}-z/y.
\]
这会使 \(\lambda\) 本身重新带入高次尺度。不能把“递推式对 y 是线性的”误说成“输入规模增长已降低”。必须先重设计 path set，使 lower generator 仍满足所需分离，而 top pair 不再要求旧的 power separation。若无法做到，停止这条线性 lift 路线。

## 3. 其他独立辅助方向

### C1. Unrestricted unknown Thue–Morse shift
固定 shift 和 coupled unknown shift 已有 \(O(\log n)\) recovery。剩余是没有对应 coupled matrix invariant 的一般 shift 家族。不能把 prefix-only ambiguity 当作完整输入 lower bound。

### C2. Geometry of numbers / JMW
JMW 1989 是启发性的定性稳定化工具。其已发表下界涉及常数整数除法模型，不能直接套用到含乘法和变量除法的 Model B。若要继续，必须明确推广的定理和运算模型。

### C3. PARITY
restricted subclasses 的结果已经写入论文；unrestricted Model B parity lower bound 仍未建立。不要将此方向与 quadratic factorization 目标混淆。

## 4. 建议执行顺序

1. **GCD 线性 lift 可行性短实验**：先检查 power-separation 规模障碍，决定是否值得继续。
2. **GCD reduction 形式化核验**：完整核对模型模拟、路径 lemma、两个见证、输入位长。
3. **Prime-separated family 算法攻击**：优先主动尝试恢复隐藏 \(X,U,V\)。
4. **Case-B 特定累计界**：只对实际可达的 \(\mathcal R\)-Case-B 结构研究，不做普遍 nested-floor bound。
5. **替代几何/代数路线**：只有当能给出明确可证明命题时才扩大投入。

这不是必须按顺序完成的四个定理。任一方向若找到捷径或反例，应及时停止并重新分配资源。