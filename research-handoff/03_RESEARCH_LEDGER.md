# 研究成果账本（按主题和证据等级）

本账本以固定提交 `6de7546279c72b890c5b8bb9b402ed95412ade94` 为准。论文源码是主要数学证据，README 是范围声明，Lean/Python 是对应的辅助验证。

## A. Native primitive IDEM embedding

**状态：P + L（具体代数部分）**

来源：
- `paper/main.tex` 第 55–95 行，Lemma `lem:unique`；
- `B05Lean/PrimitiveIdem.lean`；
- `verification/verify_b05_s226_s229.py`。

结果：

若 \(hb-ga=1\)，定义 \(N=gh,E=hb,R=ab\)，则

\[
E^2-E=NR,\qquad
NX^2+(2E-1)X+R=(hX+a)(gX+b).
\]

又

\[
(2E-1)^2-4NR=1.
\]

所以输入严格本原；任意有效完整整数线性分解都只能是目标两因子之一（全局符号和交换除外）。这保证后续下界针对所有有效输出，而不只是某一种预设因子顺序。

Lean：
- `idem_identity`
- `quad_expansion`
- `primitive_content`
- `unique_primitive_factorization`

## B. S234 特定稳定化障碍与 square-root filters

**状态：P + L + T；范围严格局部**

来源：
- `paper/main.tex` 第 97–269 行；
- `B05Lean/PadicNewtonWindow.lean`；
- `B05Lean/PolyaAndS234Barrier.lean`；
- `B05Lean/SandwichAndB02Filter.lean`；
- `B05Lean/S227_BarrierInvariants.lean`。

特定 gadget：

\[
D=2^{t+2},\quad M=N^D,\quad Q_0=3N+1,
\]

递推

\[
y_k=\left\lfloor\frac M{Q_{k-1}}\right\rfloor,\quad
r_k=M-Q_{k-1}y_k,
\]

\[
m_k=\max(r_k,Q_{k-1}-r_k),\quad
Q_k=Nm_k+1.
\]

论文证明：对每条使 \(y_1,\ldots,y_t\) 最终稳定为有理多项式的算术级数 \(N=c+Lu\)，该特定 gadget 必须满足

\[
\log_2 L=2^{\Omega(t^2)}=2^{\Omega(T^2)}.
\]

配套工具：
- p-adic Newton polygon window lemma；
- Pólya integer-valued polynomial lemma；
- 精确超指数 tower；
- S1/S2 两类固定矩阵族的平方根过滤器。具体矩阵为
  \\[
  S_1(K)=\\begin{pmatrix}2K&2K-1\\2K+1&2K\\end{pmatrix},\\quad
  S_2(K)=\\begin{pmatrix}4K+1&K\\4K+5&K+1\\end{pmatrix}.
  \\]
  它们只针对论文中明示的两类一参数右乘矩阵族；当相应阈值成立时，可由整数平方根附近的窄区间恢复因子。

**不能推出：**
- 所有稳定化方法都有该障碍；
- 所有一参数矩阵族都可用平方根过滤；
- Model B 一般因式分解下界不可能超过 \(\Omega(\sqrt{\log n})\)。

## C. Thue–Morse 前缀与显式快速恢复

**状态：P + T；解析定理未全部 Lean 形式化**

来源：
- `paper/main.tex` 第 308–1150 行；
- `verification/test_repair_regressions.py`；
- `B05Lean/Step1ParityAndCarry.lean`（只形式化选定辅助恒等式，不是完整 TM 恢复算法）。

已建立：
1. 对所有移位的均匀偶前缀尺度选择，显式常数 \(C=36\)，且 \(t=O(m)\)。
2. 已知 shift 和 length 时，Thue–Morse 连分数前缀的二态矩阵递推可在 \(O(\log m)\) 次矩阵运算中压缩。
3. 给定候选商前缀，可直接用逆 continuant 矩阵作用在未约分输入对上，得到精确前缀证书，不必先算 GCD。
4. 固定起点的双侧 sandwich
   \[
   C_{t_1}^{(0)}S_1(K)(C_{t_2}^{(1000)})^{\mathsf T}
   \]
   可从 \((N,E,R)\) 在 \(O(\log n)\) Model-B 操作中恢复前缀长度和四个因子。
5. 耦合未知移位族
   \[
   C_{s+t}^{(0)}S_1(K)(C_t^{(s)})^{\mathsf T}
   \]
   也可在 \(O(\log n)\) 恢复：先恢复总前缀长度，再用严格单调的 suffix row-sum product 搜索未知偶移位。

**重要解释：**这些 \(O(\log n)\) 算法并不否定一般 \(\Omega(\log n)\) 下界；它们说明这些显式家族不能用来证明超对数困难性。已知长度/shift 的矩阵快速幂是具体捷径，耦合未知移位也已被两侧输入联合恢复。

额外组合结论：长度 \(m\) 的 Thue–Morse 因子最多 \(8m\) 种；仅看前缀符号时，在 \(q+1\) 个候选偶移位中，最坏情况下需要至少 \((q+1)/8\) 个商符号才能唯一识别。**这不是完整整数输入的算法下界**，因为联合残差乘积可以提供额外信息。

## D. Case-A 分母构造

**状态：P + T；对固定范围/固定 pair 有清晰边界**

来源：
- `paper/main.tex` 第 529–717 行、第 1215–1503 行；
- `verification/test_repair_regressions.py`。

结果：
1. 已推导 Case-A leading-coefficient denominator 的精确恒等式。
2. 对每个固定的 Case-A reduced pair，可从有限个偶移位中选择一个，避免外部 resultant gcd 因子；shift 随 pair 固定，但常数不对增长深度统一。
3. 对每个固定 degree/height envelope，构造 uniform prime-separated Case-A denominator family：代数数根避让给出统一 root-free 区间，有限 continued-fraction cylinder 加 constant-2 tail 构造 coprime slopes，两个足够大的素数同时去除 bounded-form 的外部 gcd 因子。
4. 实际因子比值 \(N/E=g/b\) 和 \(E/R=h/a\) 都继承长 continued-fraction cylinder；四条直接 gcd extraction 路线为
   \\[
   \\gcd(N,E)=h,\\quad \\gcd(N,E-1)=g,\\quad
   \\gcd(E,R)=b,\\quad \\gcd(E-1,R)=a.
   \\]
   相应的四个比值 \(N/E,N/(E-1),E/R,(E-1)/R\) 只落在 \(g/b\) 或 \(h/a\) 两个长前缀上。
5. 对 quotient 2 的连续块，remainder column 的一步矩阵是
   \\[
   \egin{pmatrix}0&1\\1&-2\\end{pmatrix};
   \\]
   \(m\) 步可通过该固定矩阵的 \(m\)-次幂在 \(O(\\log(m+1))\) 次算术运算中压缩。

**仍未解决：**这些构造没有证明 prime-separated family 抵抗所有 Model-B 算法捷径。论文给出
\[
Vh-Ug=X,\quad Va-Ub=Y,\quad Xb-Yg=V,\quad Xa-Yh=U
\]
以及
\[
(Vh+Ug)^2=X^2+4UVN.
\]
若隐藏参数 \(X,U,V\) 已知，可用 \(Vh^2-Xh-UN=0\) 的平方根公式恢复 \(h\)；目前没有证明它们难以从 \((N,E,R)\) 恢复。

## E. R-ring pseudo-division、Case-B 和稳定化

**状态：局部 P + T；累计定量控制未完成**

来源：
- `paper/main.tex` 第 270–1925 行，特别是 `lem:R-pseudodiv`、`lem:caseA-denominator`、`lem:exact-div-stabilization`、`lem:floor-height-blowup`、`lem:R-pseudodiv-height`、`lem:caseB-freeze`、`lem:caseB-height`；
- `verification/verify_b05_s226_s229.py`；
- `verification/test_repair_regressions.py`。

已证明/建立：
- \(\mathcal R\)-pseudo-division 的 Case-A/Case-B 齐次形式二分；
- 精确恒等式保持；
- Case-B 步数至多为 \(\deg_R(P)-\deg_R(Q)\)；
- Case-B 在固定 residue class 上 eventual floor freezing；
- 一步 residue specialization 的系数高度上界；
- 一次 pseudo-division 调用的系数高度/content/resultant 界；
- 一参数多项式族上的 exact-division 定性稳定化；有效输入最终是有限个 AP，商在每个接受类上是多项式；
- 对整数多项式 operands，单次 exact-division progression modulus 可由 divisor content 控制。

一次调用高度界（论文中的记号）：
\[
F_D=(2D+1)^2 2^{2D},
\]
reduced forms 的系数高度有界于
\[
F_D h_P\bigl(h_Q(1+2F_D)\bigr)^D,
\]
internal content multiplier \(C\le h_Q^D\)。
对 \(D=2^T\)，对齐 shift resultant multiplier 的对数为 \(O(8^T)\)。

Case-B 单次 residue specialization 的系数高度界：
\[
(H_A+H_R+C+3)(d+1)2^d C^d.
\]

**尚未证明：**多次 Case-B specialization 沿所有可达分支累计后，系数高度、content multiplier、AP modulus 和 stabilization threshold 的整体定量界。

## F. Nested-floor height blow-up：通用界被否定

**状态：P + T（反例）；适用范围必须限定**

来源：
- `paper/main.tex` 第 1644–1711 行，Lemma `lem:floor-height-blowup`；
- `verification/test_repair_regressions.py::test_nested_floor_stabilized_height_blowup`。

深度 \(O(T)\) 的 gadget 使用 \(D=2^r\)、一个可复用寄存器 \(K^D\)，递推

\[
M_{j+1}=M_j^{D-2},\qquad M_0=2,
\]

得到

\[
M_s=2^{(D-2)^s}.
\]

在 tail \(K>M_s^D\) 上稳定。取 \(r=s=\Theta(T)\)，稳定常数和阈值的 bitlength 达到 \(2^{\Omega(T^2)}\)。

因此通用猜想
\[
\log H_{\rm stab}\le 2^{O(T)}
\]
对任意嵌套 floor 是假的。

**但该 gadget 尚未被证明是特定 \(\mathcal R\)-Case-B pseudo-division 的可达路径，也未证明是任何因式分解算法的必要路径。** 所以它不直接否定论文中受限浅层 floor conjectures。

## G. JMW 定性 AP 稳定化与 exact division

**状态：P（定性）；定量仍开放**

来源：
- `paper/main.tex` 第 1540–1643 行；
- `paper/main.tex` 第 1603 行附近的 JMW stabilization remark。

在固定一参数多项式输入族上，有限嵌套 floor 计算树可细化成有限个算术级数；每个 AP 上寄存器成为有理多项式，分支最终稳定。exact-division 的证明必须先清除有理多项式商的分母，不能错误地从 \(B\mid A\) 推出 \(B\mid R\)（当商仅为有理系数时）。

**不提供：**累计 AP modulus、threshold 或在输入窗口内的分支占用率定量界。JMW 1989 的现成下界结果不能直接覆盖含乘法和变量除法的完整 Model B。

## H. GCD—IDEM 新桥梁

**状态：代数部分 P/T；下界移植是新路线，需持续独立审查**

完整推导见 `08_GCD_IDEM_BRIDGE.md` 和固定研究笔记 `source_snapshot/structured_gcd_bridge.md`。

给定 \(x>y>0\)、\(y\mid x(x-1)\)，定义
\[
N=y,\quad E=x,\quad R=x(x-1)/y.
\]
令 \(h=\gcd(x,y)\)、\(g=y/h\)、\(A=(x-1)/g\)、\(B=x/h\)，则
\[
hB-gA=1
\]
以及
\[
yX^2+(2x-1)X+\frac{x(x-1)}y=(hX+A)(gX+B).
\]

任意有效输出 \((pX+q)(rX+s)\) 满足 \(\epsilon=ps-qr\in\{\pm1\}\)，令
\[
H=\frac{p+r+\epsilon(p-r)}2,
\]
则 \(H=\pm h\)，故 \(H^2=\gcd(x,y)^2\)。

Mansour 两变量 GCD path lemma 的 base set 可放入两个见证：
\[
q=1+\alpha_3,\quad b=q^e>\alpha_2,
\]
\[
x_{\rm cop}=1+\alpha_3 b^{\alpha_1},\qquad
x_{\rm non}=b^{\alpha_1+1}.
\]
二者都满足 \(x>b^{\alpha_1}\)、\(x\equiv b\equiv1\pmod{\alpha_3}\)、\(b\mid x(x-1)\)，但 gcd 分别为 1 和 \(b\)。

原生成链
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},
\quad \delta_i\ge1,\quad \lambda_i\equiv0\pmod{\alpha_3}
\]
保持 gcd 和 \(u_{i+1}\mid u_i(u_i-1)\)。

把 factorization tree 后接常数规模 \(H^2=1\) 判定，并将 Mansour path lemma 应用于复合树，可导入受限 IDEM 子族的 \(\Omega(\log\log n)\)-尺度障碍。它**弱于**现有目标问题的 \(\Omega(\sqrt{\log n})\) 下界，不是总体突破。

## I. Twin / Pell / S227 代数结果

**状态：选定代数恒等式 P + L + T；普遍性主张有撤回项**

来源：
- `paper/main.tex` 第 1926–2032 行；
- `B05Lean/TwinDichotomy.lean`；
- `B05Lean/S227_BarrierInvariants.lean`。

已建立：
- 任意两个 IDEM 输入的 S237 twin identity：
  \\[
  \\Delta N\,R_2+\Delta R\,N_2-2\Delta E\,E_2
  =\Delta E(\Delta E-1)-\Delta N\,\Delta R.
  \\]
- 同 N CRT 结构：四个 pairwise-coprime gcd factors 的乘积为 N，且满足相应模约束；但这些关系不推出普遍分离下界。
- Pell-6 构造：对 \(X^2-6Y^2=1\) 的解，论文给出两组 determinant-one 因子矩阵、对应 primitive quadratics 的差 \(Z^2+6Z+3\)，以及
  \[
  (3Y-X)^2-6(3Y-X)Y+3Y^2=1.
  \]
  该恒等式在相关参数条件下会触发 S224。
- S227 consecutive-remainder gcd invariant：若 normalized consecutive remainders 互素，则原始相邻量的 gcd 是公共缩放因子，可恢复 \(L,G_0\)；
- 固定有限素数集合上的 p-adic stripping 对 smooth-remainder families 有效。

未建立：
- universal same-\(N\) separation；
- adaptive budget-doubling 的完整复杂度定理；
- 对任意 remainder family 的快速恢复；
- scaling parameterization 的 non-injectivity 并不构成 reduction no-go theorem。

## J. PARITY 与伪随机性

**状态：受限模型定理 P；部分辅助 Lean；有限实验 E**

来源：
- `paper/main.tex` 第 2033–2477 行；
- `B05Lean/Step1ParityAndCarry.lean`；
- `verification/verify_step1_parity_master.py`；
- `verification/probe_step1_round2_rigidity.py`。

已证明/给出：
1. Thue–Morse interval Gel'fond exponential-sum bound，\(\eta=\frac14\log_2(27/16)\)，常数 \(C_{\rm int}<5.4\)。
2. 对只允许 \(\{+,-,\times,<,=,>\}\) 且排除 floor 和 exact-division 的 parity arithmetic tree：
   \[
   T\ge n/\log_2 6-O(\log n).
   \]
3. 若每个 division gate 属于 bounded-small-quotient 或 bounded-small-divisor 两类之一，则有 branchwise adaptive hybrid：
   \[
   \eta n\le4T+k_Q(B_Q+2)+k_D(2B_D+1)+O(\log(T+1)).
   \]
   不覆盖 quotient 和 divisor 都很大的 gate。
4. multiplication-free Model B（允许 variable floor 和 exact-division）的受限 parity lower bound：
   \[
   T\ge\log_2 n-O(1).
   \]
5. S35 uniform power-lookup lemma 给出 Model B parity 的 \(O(\sqrt n)\) upper bound。该解析证明未 Lean 形式化。
6. Base-digit IP packing identity 与 Forster sign-rank consequence 在 parameterized/nonuniform 形式下成立；不是 uniform constant-step Model B algorithm。
7. Gowers degeneracy identity 有证明；\(n=12\) 谱比较仅是有限实验。

**没有证明：**一般 unrestricted Model B 的 PARITY 非平凡下界。旧的 parallel arbitrary-real linear floors \(\Omega(n/\log n)\) 说法已撤回。

## K. Lean 覆盖范围

8 个模块：
- `PrimitiveIdem.lean`
- `RRingNormalForm.lean`
- `SandwichAndB02Filter.lean`
- `PadicNewtonWindow.lean`
- `PolyaAndS234Barrier.lean`
- `TwinDichotomy.lean`
- `S227_BarrierInvariants.lean`
- `Step1ParityAndCarry.lean`

CI build 全部模块并检查 `sorry`；对选定 11 项声明执行 `#print axioms`，不审计每一个 theorem。很多最新解析定理（Thue–Morse 恢复、prime-separated 家族、GCD 桥梁、线性 lift 候选、parity 完整证明）未 Lean 形式化。