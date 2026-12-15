# 主研究成果账本（当前规范版）

**固定数学代码基准：** `repair/theorem-4-2` @ `6de7546279c72b890c5b8bb9b402ed95412ade94`。  
**资料补充截至：** 2026-12-13。  
**规则：** 旧报告保留原文；本账本记录跨报告纠错后的当前状态。若本账本与 `prior/` 中某份旧报告冲突，以这里的状态标签和 `03_FAILURES_AND_COUNTEREXAMPLES.md` 的纠错为准。

## A. 总体目标、已知范围与下界草稿

### A1. 总猜想

一般 Model B 下二次整系数多项式完全线性因式分解的目标下界：
\[
T_B(n)=\Omega(\log n).
\]
**状态：U（未解决）。** 当前全模型基线仍为
\[
\Omega(\sqrt{\log n})\le T_B(n)\le O(\sqrt n).
\]
不得把任何 IDEM 子族、标准 Euclid 链、固定取整深度或 PARITY 受限结果直接写成一般下界。

### A2. `MST_proofs.md` 的解析下界草稿

**状态：P（研究稿中的解析证明，尚未独立审稿、未 Lean 形式化）。** 完整推导见 `MST_proofs.md`，排版稿见 `MST_proofs.pdf`。

1. **固定取整值依赖深度 k：** 对完全二次因式分解树，
   \[
   T\ge \frac{\log_2 n}{k+1}-O(1).
   \]
   精确除法在证明中按一致方式模拟；路径标号必须区分除数端依赖。若 k 有界，得到 \(\Omega(\log n)\)。若 k 随 T 增长，不足以推出总猜想。
2. **不限制 k 的一般结果：** 同一稿 §2 给出
   \[
   T\ge 2\sqrt{\log_2 n}-O(1)
   \]
   （适用完整因式分解；另有独立位和奇偶论证）。这与基线 \(\Omega(\sqrt{\log n})\) 同阶，不是 \(\Omega(\log n)\) 突破。
3. **标准 Euclidean remainder chain：** 若每轮必须严格按
   \[
   q_i=\lfloor r_{i-1}/r_i\rfloor,\quad r_{i+1}=r_{i-1}-q_i r_i,
   \]
   下一对固定为 \((r_i,r_{i+1})\)，链长可随 T 增长，且链外取整只允许固定层数，则稿中给出 \(T=\Omega(\log n)\)。不覆盖每轮任意注入新的被除数。
4. **IDEM 完整输出：** 稿中给出
   \[
   \log_2 n\le C(T+1)2^k.
   \]
   固定 k 时为 \(\Omega_k(\log n)\)；因 k≤T，无限制时至少给出 \(T\ge \log_2\log_2 n-\log_2\log_2\log_2 n-O(1)\)，即 \(\Omega(\log\log n)\) 量级。此结果针对完整输出，不是 IDEM promise 下的互素判定。
5. **除数端依赖版本：** `MST_branch.md` 的 Theorem A/B 对除数端数值依赖赋予标号，给出 \(T\ge (\log n)/(r+1)-O(1)\) 及 IDEM 直接版本 \(\log n\le C(T+1)2^r\)。当 r 无界时仍有缺口。

以上解析稿的关键价值是给出受限结构下界和对算法路径的必要条件；其所有假设必须随引用一并写出。

## B. Native primitive IDEM embedding

**状态：P + L + T（代数与选定唯一性声明）；不是一般下界。**

若 \(hb-ga=1\)，定义 \(N=gh,E=hb,R=ab\)，则
\[
E^2-E=NR,\qquad NX^2+(2E-1)X+R=(hX+a)(gX+b).
\]
并且
\[
(2E-1)^2-4NR=1.
\]
对应 Lean 文件：
- `B05Lean/PrimitiveIdem.lean`
- `B05Lean/RRingNormalForm.lean`

已选定审计的声明包括 `idem_identity`、`quad_expansion`、`primitive_content`、`unique_primitive_factorization`。这是后续任何 IDEM 双见证的基础，重复证明没有价值；新工作应直接调用/复核此嵌入。

## C. S234 特定稳定化障碍与平方根过滤器

**状态：P + L + T；范围严格局部。**

特定 gadget：
\[
D=2^{t+2},\quad M=N^D,\quad Q_0=3N+1,
\]
\[
y_k=\lfloor M/Q_{k-1}\rfloor,\quad r_k=M-Q_{k-1}y_k,
\]
\[
m_k=\max(r_k,Q_{k-1}-r_k),\quad Q_k=Nm_k+1.
\]
对每条使所有 y_k 在 AP 上最终稳定为有理多项式的进程，论文证明
\[
\log_2 L=2^{\Omega(t^2)}=2^{\Omega(T^2)}.
\]
配套 p-adic Newton window、Pólya integer-valued polynomial、超指数 tower 等 Lemma 已有 Lean 形式化。另对
\[
S_1(K)=\begin{pmatrix}2K&2K-1\\2K+1&2K\end{pmatrix},\quad
S_2(K)=\begin{pmatrix}4K+1&K\\4K+5&K+1\end{pmatrix}
\]
证明了特定一参数矩阵族的平方根过滤器。

**不能推出：**任意稳定化方法都有此模数障碍；任意一参数矩阵族都可平方根过滤；一般 Model B 下界不可能超过 \(\Omega(\sqrt{\log n})\)。

## D. R-ring pseudo-division / Case-A / Case-B 局部理论

**状态：局部 P + T；部分 L；累计定量控制未完成。**

来源：`paper/main.tex` 约 270–1925 行，核心 Lemma：`lem:R-pseudodiv`、`lem:caseA-denominator`、`lem:exact-div-stabilization`、`lem:floor-height-blowup`、`lem:R-pseudodiv-height`、`lem:caseB-freeze`、`lem:caseB-height`。

已建立：
- R-ring pseudo-division 的 Case-A / Case-B 齐次形式二分；
- 伪除法精确恒等式保持和终止；Case-B 严格步骤数受 \(\deg_R(P)-\deg_R(Q)\) 控制；
- Case-B floor 在固定 residue class 上 eventual freeze；
- 一次 residue specialization 的系数高度界；
- 一次 pseudo-division 调用的系数高度/content/resultant 界；
- 一参数整数多项式 exact-division 的定性 AP 稳定化，单次 modulus 可由 divisor content 控制。

一次调用高度界：令
\[
F_D=(2D+1)^2 2^{2D},
\]
若 \(h_P=\|P\|_1,h_Q=\|Q\|_1\)，则
\[
C\le h_Q^D,
\]
\[
H(\widetilde\Phi_P),H(\widetilde\Phi_Q)
\le F_Dh_P\bigl(h_Q(1+2F_D)\bigr)^D.
\]
对表达式树深度 T、D=2^T，论文给出 \(\log H_D=O(4^T)\)，resultant denominator multiplier 的 log 为 \(O(8^T)\)。

Case-B 一步冻结后系数高度：
\[
H(G_{k_0}+c_*)\le(H_A+H_R+C+3)(d_A+1)2^{d_A}C^{d_A}.
\]

**开放：** 任意多次 Case-B 特化沿所有可达分支后的总高度、content、AP modulus、阈值和输入窗口占用率。不能把单次界直接迭代。

## E. 通用 nested-floor 高度 blow-up 反例

**状态：P + T；反驳的是通用小高度猜想，不是总下界。**

原论文 `floor-height-blowup` gadget 在深度 O(T) 下从常数 2 递推
\[
M_{j+1}=M_j^{D-2},\qquad M_0=2,
\]
产生
\[
M_s=2^{(D-2)^s}.
\]
尾部阈值可达 \(2^{\Omega(T^2)}\) bitlength。因此对任意嵌套 floor 的普遍界
\[
\log H_{\rm stab}\le2^{O(T)}
\]
为假。该 gadget 起初未被证明是特定 R-ring Case-B 可达路径或因式分解算法必要路径。

## F. IDEM 上的嵌套 Case-B + exact-division 链（Round 2）

**状态：P + T（研究稿）；非纯 Case-B。**

取偶数 D≥4，M0=2：
\[
Q_j=\lfloor E^D/(E+M_j)\rfloor,\quad
B_j=\lfloor Q_j/E^2\rfloor,
\]
\[
R_j=Q_j-E^2B_j,\quad
M_{j+1}=R_j\operatorname{div}_{exact}(E-M_j).
\]
在尾部条件 \(E>M_{s-1}^D\) 下得到
\[
M_{j+1}=M_j^{D-2}.
\]
每轮含 Case-B、Case-B、degree-balanced exact division；最后一个 exact division 的 \(\deg P=\deg Q=1\)，不属于严格 \(\deg P>\deg Q\) 的 R-pseudo-division Case-B。它说明合法 IDEM 输入族上能有很大的稳定化高度，但仍不是算法必要性或下界。

## G. 纯 Case-B 余数幂链（Round 3 / 4）

**状态：P + T；解析证明在报告中，Lean 未形式化；不是下界。**

令 D≥4 偶数，M0=2，复用 P=E^D：
\[
Q_j=\left\lfloor\frac{P}{E+M_j}\right\rfloor,
\quad M_{j+1}=P-Q_j(E+M_j).
\]
几何级数恒等式：
\[
E^D=(E+M)\sum_{i=0}^{D-1}(-M)^iE^{D-1-i}+M^D.
\]
若 \(M^D<E+M\)，Floor 商就是上式中的多项式，余数恰为 \(M^D\)。故
\[
M_j=2^{D^j},\quad E>M_s-M_{s-1}
\]
是全链稳定的精确阈值。边界等号时最后一轮余数等于分母，商多 1、余数变 0，故严格不等号必要。

R-ring 审计：每轮 \(\Phi_P=(xy)^D,\Phi_Q=xy\)，Case-B，content/伪除法乘数 \(C=1\)；严格伪除法内部是 D−1 次次数下降，之后终端 Case-B freeze correction \(-M^{D-1}\)，不是 D 次严格 pseudo-division step。

计算成本：D=2^r 时 \(T=r+4s+O(1)\)，\(\operatorname{bitlen}(M_s)=D^s+1=2^{rs}+1\)。平衡 r,s=Θ(T) 得 bitlength \(2^{\Omega(T^2)}\)。最后一轮商多项式系数高度也达到最终常数 bitlength 的常数比例；模数仍为 1。

**失败检查：**对称 IDEM 家族
\[
(N,E,R)=(t(t-1),t^2,t(t+1))
\]
虽然大量输入共享稳定尾部，但 \(t=(R-N)/2\) 常数步恢复因子，所以不是困难族。另有同 E、不同 gcd CRT 基底见证，说明只依赖 E 的链无法区分，但完整算法还能读取 N,R。

## H. JMW 定性 AP 稳定化与 exact division

**状态：P（定性）；定量 U。**

固定一参数多项式输入族上，有限深度计算树可细化为有限个 AP；floor 在 AP 上最终是有理多项式，比较最终稳定。Exact division 需清除有理商的公共分母，不能错误地从 \(B(t)\mid A(t)\) 推出 \(B(t)\mid R(t)\)（若商只在 \(\mathbb Q[t]\)）。

这不提供累计 AP modulus、threshold 或允许输入窗口内的 occupancy。JMW 1989 的结果不能直接覆盖完整 Model B（含乘法与变量除法）。

## I. Thue–Morse / 连分数 / 快速恢复

**状态：P + T（若干显式族）；不能作为通用困难族。**

已建立：
1. 均匀偶前缀尺度选择，显式常数 C=36，t=O(m)；
2. 已知 shift/length 时，二态矩阵递推可 O(log m) 压缩；
3. 候选商前缀可用逆 continuant 矩阵直接作用在未约分输入对上验证；
4. 固定起点双侧 sandwich 可 O(log n) 恢复；
5. 耦合未知 shift 的 sandwich 也可 O(log n) 恢复：先恢复总长度，再用严格单调 suffix row-sum product 二分 shift。

长度 m 的 Thue–Morse 因子至多 8m 种；只看前缀符号的 shift ambiguity 不能代表完整整数输入下界，因为联合残差乘积提供额外信息。

## J. Case-A 分母与 prime-separated 家族

**状态：P（受限固定 D,H 构造）；范围与源码中的撤回 remark 需要谨慎核对；不能推导抗所有算法捷径。**

源码中有 `root-avoiding bounded-quotient slope`：对固定 D,H，选代数数 \(\beta=2^{1/(D+1)}\) 附近的 CF cylinder，使所有次数≤D、height≤H 的非零齐次形式在所选斜率处有统一非零下界。再构造尾部重复商 2 的分数，使 \(\log Y\) 与尾长线性增长。

`prime-separated uniform Case-A denominator family` 进一步选取两个大素数 U,V（均大于所有指定 bounded-form evaluation 的绝对值），从而在其明确固定 degree/height 范围内保证相关 gcd=1，并由 resultant 给出分母下界。源码中 M2 的 U2,V2 定义为列和；Round6 对其“矩阵条目”的解释与源码定义不一致。

但同一论文后文明确撤回不带额外互素假设的 universal Case-A denominator lower bound，并给出 \(P=R^2,Q=N\)、\(\Phi_Q=x^2\)、样本 gcd=117 的反例，以及 Rational Root Theorem 只能证明非零而非幂级别下界的提醒。当前规范：只保留完整固定 D,H、root-avoidance、prime-separation 假设下的局部构造；不保留无条件 universal claim。其与后文撤回 remark 的具体适用范围仍应由接手者逐行核对。

更重要：长 Euclidean tail 不是 Model-B 下界；重复 quotient 2 块可矩阵快速幂压缩。prime-separated family 仍需抗非 Euclidean / square-root / modular / exact-division shortcut。

## K. GCD→IDEM：精确代数桥梁与失效的下界移植

**单点代数部分：P + T；生成器路径转移：W；新 path set：C。**

单点映射见本账本开头的 GCD→IDEM 段落，代数正确。旧 Mansour 生成器
\[
u_{i-1}=\lambda_i u_i^{\delta_i}+u_{i+1},\quad \lambda_i\equiv0\pmod{\alpha_3}
\]
确实保持
\[
\gcd(u_{i-1},u_i)=\gcd(u_{i+1},u_i),
\]
但不保持顶层 IDEM 所需的整除方向。具体反例与 coprimality 一步判定见 `03_FAILURES_AND_COUNTEREXAMPLES.md`。旧 GCD coprimality lower bound 移植必须撤回。

**固定第二坐标水平平移候选（Round 4）：**
\[
x_{i-1}=x_i+\lambda_i y^{\delta_i},\quad y\text{ 固定}.
\]
它精确保留 gcd、\(y\mid x(x-1)\)、模 \(\alpha_3\) 同余和正性；可构造同顶层 E、不同 gcd 的双见证。但旧 Lemma 4.5 的局部 floor 估计不适用，因为残余第一坐标可能远大于 y。最小压力测试 \(P=X^2,Q=XY\) 产生 \(\lfloor Z/Y\rfloor\)，并不冻结。共同路径引理未完成。

## L. 对角交换 / paired SL2 同 E 双见证（Round 5）

**状态：代数 P + T；CF 几何有构造；同步任意计算树路径 C。**

对
\[
M=\begin{pmatrix}h&g\\a&b\end{pmatrix},\quad hb-ga=1,
\]
定义
\[
M^\dagger=\begin{pmatrix}b&g\\a&h\end{pmatrix}.
\]
两者均为正 SL2 矩阵，生成
\[
I_1=(hg,hb,ab),\quad I_2=(bg,hb,ah),
\]
有相同 E=hb，但 \(\gcd(N_1,E)=h\)、\(\gcd(N_2,E)=b\)。四条直接 GCD 比值 \(g/b,h/a,g/h,b/a\) 可通过两侧矩阵斜率构造放进同一个 CF cylinder；六个基本商 Floor 可同时固定为 \((1,0,1,0,1,0)\)。

此构造只排除部分简单 Euclidean / basic-floor 区分，不排除任意嵌套 Floor / exact division。第二个斜率与第一条在同一 cylinder 的 prime selection 需要按源码的固定范围条件复核；不能将 Round5 的所有 Case-A 结论无条件继承。

## M. Floor 余数提取、外部 GCD 与最小乘数（Round 6）

**状态：精确恒等式 P + T；参数隐藏时的下界 U。**

对两侧矩阵族 \(M(K)=M_1S(K)M_2\)，若左矩阵行和 X,Y 可用，则四个精确恒等式可用常数个算术 / Floor 提取
\[
Vh,\quad Va,\quad Ug,\quad Ub.
\]
因为 \(\gcd(h,a)=\gcd(g,b)=1\)，有
\[
\gcd(Vh,Va)=V,\quad\gcd(Ug,Ub)=U.
\]
所以 Floor 能产生一次量，不代表能直接去掉外部乘数。必须追踪隐藏 X,Y,U,V。

对固定正整数 t，相关余数的 \(K^2\) 项只有在 \(X\mid t\) 或 \(Y\mid t\) 时消失，进而变成一次量；这是最小乘数候选，尚未推广到计算树动态生成的多项式乘数。

## N. Round 8A：因子敏感高度与第一理想进入

**状态：局部 P（研究稿）；T；核心推广 U。**

1. **寄存器大小：** 输入坐标最大绝对值 \(X_{\max}\ge2\)，深度 T 路径上寄存器最大值 B_t 满足 \(B_{t+1}\le2B_t^2+2\)，故
   \[
   \log_2(2+B_T)\le c2^T\log_2(2+X_{\max}).
   \]
2. **因子敏感幂放大：** 若隐藏公共因子 \(H\ge X_{\max}^\alpha\)，且非零寄存器 z 被 \(H^e\) 整除，则 \(e=O_\alpha(2^T)\)。
3. **Case-B 余数门槛：** 对 B>M>0，
   \[
   B^D=(B-M)\sum_{j=0}^{D-1}B^{D-1-j}M^j+M^D.
   \]
   若 \(M^D<B-M\)，则余数为 M^D。若 M 本身是 h-倍数且 h 大，幂放大指数受寄存器大小约束；普通常数塔从 2 起步与携带 h 的幂塔必须分开记账。
4. **第一理想进入：** 令 \(\mathcal I=h\mathbb Z\)。若 P,Q∈I，则 Floor 余数仍在 I；若 Q 是 h-unit，则要让 \(P-qQ\in I\) 必须满足
   \[
   q\equiv P Q^{-1}\pmod h.
   \]
   Exact division 还可能通过 numerator/denominator 共同因子抵消 h-adic valuation。

**开放命题：** 对足够泛型、平衡的 IDEM 矩阵族，证明深度 T 的 Model-B 树不能廉价通过非 h-倍数除数的 Floor / exact division 产生 h 本身；或证明所需模对齐 / 整除证书的复杂度至少 \(2^{\Omega(T)}\)。

## O. Round 8B：反转商恒等式与联合商消元

**状态：一参数代数恒等式 P（报告推导）；T（随机精确样本）；通用 $2^{O(T)}$ 创新预算猜想已由精确反例否定（W + L + T，2026-12-15）。**

- **P0-2 精确反例（已入论文 `Theorem thm:p02-reversed-jet-blowup` 与 Lean `B05Lean.p02_chained_quotient_step`）：** 取 $D=2^r\ge4$, $k=D-1$, $Q_0=x^{k-1}(x-2)$，构造严格链式非精确取整商序列 $Q_{i+1}=\lfloor P_i/Q_i\rfloor$：
  \[
  P_{2j}=x^{D+k-1},\qquad P_{2j+1}=Q_{2j}Q_{2j+1}^2+(x^k-x^{D+k-1})Q_{2j+1}+1.
  \]
  每一步均为严格非精确 Floor、具有统一大次数差 $e_i=D-1$（故 `(JQ)` 模 $t^{D-1}$ 成立），但 $P_{2j+1}$ 的首项抵消把低次余数 $M_{j+1}=2^{D^{j+1}}$ 提升为反转多项式的次高项，使 $Q_{2s}^*(t)=1-2^{D^s}t$ 的 $[t^1]$ 系数位长在深度 $T=O(r+s)$ 下达到 $2^{\Omega(T^2)}$。这直接触发 Round 8B 停止规则 5。

设 \(q_i=\lfloor P_i/Q_i\rfloor\) 在充分大正整数尾部稳定为多项式商（或商减 1），且 \(Q_{i+1}=q_i\)，\(e_i=\deg P_i-\deg Q_i\)。定义归一化反转
\[
F^*(t)=t^{\deg F}F(1/t)/\operatorname{lc}(F).
\]
则报告推导
\[
Q_{i+2}^*(t)\equiv Q_i^*(t)\frac{P_{i+1}^*(t)}{P_i^*(t)}
\pmod{t^{\min(e_i,e_{i+1})}}.
\]
适用条件：一参数多项式尾部、除数最终正、Floor 已稳定、普通多项式商余数；负除数需先按符号归一化。

另构造一元高权重商链，pseudo-division 权重积 \(W=2^{\Theta(T^2)}\)，但实际稳定商系数 bitlength 受较低界控制。由此否定“权重积可直接当作真实系数高度”的粗估。提出一般创新预算不等式
\[
\delta_{i+1}\le\frac{\delta_i+\eta_i}{1-\delta_i}+\gamma_i\rho_{i+1}^{e_i},
\]
其中 \(\eta_i\) 表示被除数反转 jet 的新信息量。要把它推广到任意商链、R-ring、exact division 和多参数路径，还需证明累计创新量界。

## P. PARITY 与伪随机性（独立辅助方向）

**状态：受限模型 P；部分 L/T；一般 unrestricted Model B 仍 U。**

- Thue–Morse interval Gel'fond 指数和界：\(\eta=\frac14\log_2(27/16)\)，区间常数 <5.4。
- Floor-free arithmetic tree 的受限 PARITY 下界（只允许 +,-,×,比较）：\(T\ge n/\log_2 6-O(\log n)\)。
- 若每个除法门属于 bounded-small-quotient 或 bounded-small-divisor 两类之一，branchwise hybrid：
  \[
  \eta n\le4T+k_Q(B_Q+2)+k_D(2B_D+1)+O(\log(T+1)).
  \]
  不覆盖 quotient 和 divisor 同时很大的 gate。
- multiplication-free Model B（允许 variable floor / exact division）的受限 parity 下界：\(T\ge\log_2 n-O(1)\)。
- S35 uniform power lookup 给出 Model B parity \(O(\sqrt n)\) 上界；解析证明未 Lean 形式化。
- base-digit IP packing 与 Forster sign-rank 只在 parameterized/nonuniform 形式成立，不是 uniform constant-step Model B algorithm。
- unrestricted Model B PARITY 非平凡下界未证明。旧 parallel arbitrary-real linear floors \(\Omega(n/\log n)\) 主张已撤回。

## Q. Lean 覆盖

8 个模块：
- `PrimitiveIdem.lean`
- `RRingNormalForm.lean`
- `SandwichAndB02Filter.lean`
- `PadicNewtonWindow.lean`
- `PolyaAndS234Barrier.lean`
- `TwinDichotomy.lean`
- `S227_BarrierInvariants.lean`
- `Step1ParityAndCarry.lean`

CI build 全部模块并检查 `sorry`；对选定 11 项声明执行 `#print axioms`。这不是全仓库 theorem 的完整 axiom audit。Round 4–8 的新解析结果尚未因此自动获得 Lean 证明。
