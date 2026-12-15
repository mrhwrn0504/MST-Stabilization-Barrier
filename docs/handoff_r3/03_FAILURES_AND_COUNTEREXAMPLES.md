# 撤回项、失败路线、反例与算法捷径（必读）

这份文件的目的就是防止接手 AI 重复造轮子。**任何新方案在宣称进展前，必须逐项对照本表。** 旧路线即使曾经有完整草稿或通过测试，只要被反例击穿，也必须保留为 `W`。

## 1. GCD→IDEM 生成器的方向错误（正式撤回）

### 1.1 仍然正确的部分

对单个输入 \(x>y>0\)、\(y\mid x(x-1)\)，映射
\[
(N,E,R)=\left(y,x,\frac{x(x-1)}y\right)
\]
及输出后恢复 \(h=\gcd(x,y)\) 的代数推导正确。它是单点 reduction，不应删除。

### 1.2 错误的部分

旧 Mansour 生成器写作
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},\quad \delta_i\ge1,
\]
它保持
\[
\gcd(u_i,u_{i+1})=\gcd(u_{i+1},u_{i+2}),
\]
也保持某些模同余。但旧 GCD base-set 的承诺方向是
\[
u_{i+1}\mid u_i(u_i-1),
\]
而生成器递推在从旧 pair 到 top pair 时，需要的前一层整除关系方向并不匹配。不能只用“模同余 + gcd 不变”就声称 IDEM 条件沿链传递。

**精确反例：**
\[
(21,7)\longrightarrow(49,21)\longrightarrow(119,49).
\]
前两对满足相应整除条件，但
\[
119\cdot118\equiv28\pmod{49},
\]
故 \(49\nmid119(119-1)\)。Round 4 脚本对该反例有精确整数回归。

### 1.3 更强的致命问题：承诺下互素判定为常数步

在 IDEM promise
\[
N\mid E(E-1)
\]
下，
\[
\boxed{\gcd(N,E)=1\iff E\equiv1\pmod N.}
\]
必要性：若 gcd=1，则由 \(N\mid E(E-1)\) 消去 E，得 N|E−1。充分性显然。Model B 可用一次 Floor / 余数和比较检查 E mod N 是否为 1。

所以不能把一般整数 GCD 的 coprimality decision 下界直接移植为 IDEM promise 下的 coprimality decision 下界。完整因式分解输出仍是另一个任务；此处并未证明完整 gcd 输出容易。

**状态：** 单点代数映射保留 `P+T`；旧生成器下界移植 `W`。不要再次声称 Mansour path lemma 自动给出 IDEM 下界。

## 2. 线性 lift 不能直接替换旧幂 lift

候选
\[
x=\lambda y+z
\]
在局部多项式除法上看起来更温和，但旧 GCD base set 要求
\[
x>y^{\alpha_1}.
\]
若 \(0<z<y\) 且 \(\alpha_1>1\)，则
\[
\lambda>y^{\alpha_1-1}-z/y,
\]
所以 \(\lambda\) 本身重新带入高次尺度，可能抵消“线性递推”的规模优势。

另外固定第二坐标水平平移虽能保持 gcd 和 \(y\mid x(x-1)\)，却没有继承旧局部 Floor 稳定化引理。压力测试 \(P=X^2,Q=XY\) 会得到 \(\lfloor Z/Y\rfloor\)，当 Z 随生成链增长时不冻结为固定常数。

**停止规则：**若仍要求旧 power separation，就停止“直接线性替换”。要继续只能先重设计 nested path sets，并证明共同路径、模数和位长均可控。

## 3. Case-B 高度爆炸不等于因式分解下界

纯 Case-B 链已证明能以很少操作从 M 得到 M^D，且可在 IDEM 合法输入上运行。但这只证明某些计算树能产生巨大稳定常数，不证明任何正确因式分解算法必须经过该链。

对称 IDEM 家族
\[
(N,E,R)=(t(t-1),t^2,t(t+1))
\]
满足
\[
t=(R-N)/2.
\]
因此即使该族包含大量稳定 Case-B 输入，它也可常数步恢复因子，是一个明确的“高度大但不难”反例。

同 E、不同 gcd 的 CRT 双见证进一步说明：只依赖 E 的纯 Case-B 链无法区分两个答案；但任意算法还可读取 N、R，所以不能把这直接升级为任意树下界。

## 4. “任意嵌套 floor 的稳定高度总是小”已被反例否定

原通用猜想
\[
\log H_{\rm stab}\le2^{O(T)}
\]
对任意嵌套 floor 为假。原论文 gadget 从常数 2 开始，能在深度 O(T) 产生 bitlength \(2^{\Omega(T^2)}\) 的稳定常数；Round 3 又给出严格 R-ring Case-B 可达的纯余数幂链。

因此禁止继续证明不加限制的“所有 nested floors 都有小高度 / 小模数”。只能研究：
- 特定可达 Case-B 结构；
- 目标因子敏感的高度；
- 除数依赖链的反转 jet 创新量；
- 对具体受限树的 AP occupancy。

## 5. Prime-separated / Case-A 分母论证的适用范围冲突

源码中有固定 degree/height 的 root-avoiding slope 和 prime-separated 家族：先对所有非零 bounded forms 给出非零评价下界，再选 U,V 大素数超过所有评价上界，从而在明确范围内避免 gcd 因子，并用 resultant 给出分母下界。

但源码后文另有 remark 撤回“former universal Case-A denominator lower bound”，原因包括：
- 若不额外保证 \(\gcd(U_2V_2,\widetilde\Phi_Q(X,Y))=1\)，交叉 gcd 不会自动消失；测试 `P=R^2,Q=N` 得 \(\Phi_Q=x^2\)，44-letter 前缀出现 gcd=117；
- Rational Root Theorem 的非零结论不推出 \(|\Phi_Q(X,Y)|\) 有正幂级别下界；
- 后续伪除法形式的 degree/height 可能超出已固定的 D,H。

Round 6 报告把源码中的 U2,V2 解释为矩阵条目；但固定提交 `paper/main.tex` 第 530 行附近明确写作列和 \(U_2=u_1+v_1,V_2=u_2+v_2\)。`MST_branch.md` 也指出 Round6 的该解释有误。当前规范不是简单地说“整个 prime-separated lemma 错了”，而是：

1. 不带额外假设的 universal denominator claim 已撤回；
2. 固定 D,H 的显式 prime-separated 构造可作为局部结果，但必须逐行核对其假设、列和定义、root-avoidance 范围，以及它与后文 withdrawal remark 的关系；
3. 即使局部分母下界成立，也不代表该输入族抵抗所有 Model-B shortcut。

接手者必须先读 `paper/main.tex` 第 529–610、1215–1505、1700–1898 行，再决定是否有新证明义务。不要重复做有限随机 gcd 测试来代替证明。

## 6. 长连分数前缀不是步数下界

已知：
- 已知 shift / length 的 Thue–Morse 矩阵前缀可 O(log m) repeated squaring；
- 固定起点双侧 sandwich 有 O(log n) 恢复；
- 耦合未知 shift 的 sandwich 可由联合残差乘积 \(UV\) 和严格单调 row-sum product O(log n) 搜索；
- 连续 quotient 2 块可用
  \[
  \begin{pmatrix}0&1\\1&-2\end{pmatrix}^m
  \]
  的 repeated squaring 压缩为 O(log m) 次算术。

因此“欧几里得链很长”不等于“算法必须做很多步”。必须证明块长不可低成本识别，或证明不存在别的代数恢复方式。

## 7. 四个 Floor 余数恒等式击穿无条件偶次数不变量

对 \(M(K)=M_1S(K)M_2\)，左矩阵行和 X,Y、右矩阵列和 U,V。已证明：
\[
XE^2-N(XR+Y)=Vh,
\]
\[
R(YN+X)-YE^2=Ub,
\]
\[
N(XR-Y)-X(E-1)^2=Ug,
\]
\[
Y(E-1)^2-R(YN-X)=Va.
\]
在正性与余数范围条件下，这四式成为精确 Floor 余数公式。因此若 X,Y 可用，常数个 Model-B 运算能产生一次量 Vh、Ub、Ug、Va。

这说明：R-ring 未取整寄存器的偶次数结论，不能无条件扩展到 Floor 之后的所有寄存器。真正问题变成隐藏 X,Y 是否可恢复，以及外部因子 U,V 如何剥离。因为
\[
\gcd(Vh,Va)=V,\quad \gcd(Ug,Ub)=U,
\]
还原 h,a,g,b 仍需去掉外部 GCD。

固定整数乘数 t 的“最小乘数”观察只说明当 X|t 或 Y|t 时相应 \(K^2\) 项消失；尚未推广到任意动态多项式乘数。

## 8. 同 E 双见证与快捷算法

Round 3 / Round 5 已有合法双见证：同一个 E、不同 N/R、不同 gcd 和因式分解。它们可排除只读取 E 的算法链或某些基本 Floor 模式，但不自动说明所有分支相同。

`MST_branch.md` 还给出针对特定同 E 见证族的平方/立方余数联合恢复程序：
\[
Z=q^2\bmod E+jE,\quad W=q^3\bmod E+\ell E,
\]
\[
s=\left\lfloor\frac{(E-1)Z^2-q^2Z-qEW}{2qZ}\right\rfloor,
\]
尝试特定 \((q,j,\ell)\) 后构造候选矩阵并用输入验证。该算法在特定构造族上常数步恢复；不是通用算法，但足以摧毁“仅凭长 CF 前缀或同 E 六个商就能证明这族困难”的路线。

Round 8A 的双素数快捷算法测试在固定随机样本 12,189 个矩阵中命中 4 个（约 0.0328%）。这是该分布下的有限实验，不是概率定理；它的作用是提醒 exact division / 多素数模数联合抵消必须被纳入攻击面。

## 9. 权重积不是实际高度

Round 8B 构造一元多项式商链：初始 \(q_0=(x+1)^d\)、\(d=2^m\)，之后
\[
q_{i+1}=\left\lfloor x^{2d_i+1}/q_i\right\rfloor,\quad d_i=d+i.
\]
每轮次高项非零，伪除法权重 \(w_i=d_i+2\)，总积
\[
W=\prod_i(d+i+2)=2^{\Theta(T^2)}.
\]
但实际商系数位长有更小的解析控制，有限样本 d=4,8,16,32、r=8 的最大系数位长分别 21,35,57,95 bits。故不能把 \(W\) 直接当成真实系数高度、稳定模数或输入阈值。

## 10. 新的同第一坐标 CRT 变体（2026-12-13 对话候选）

对 \(a=\alpha_3>0\)，取
\[
p=1+ta,\quad q=1+(t+1)a.
\]
则 \(\gcd(p,q)=1\)，且 p,q 都模 a 为 1。CRT 选择 u：
\[
u\equiv0\pmod p,\quad u\equiv1\pmod q,\quad u\equiv1\pmod a,
\]
再加 \(apq\) 的倍数使 \(u>(pq)^{\alpha_1}\)。则两个合法基底 pair
\[
(u,q),\quad(u,pq)
\]
均满足第二坐标整除第一坐标乘第一坐标减一的条件，且 gcd 分别为 1 和 p。它们共享第一坐标 u（即 IDEM 的 E）。

**状态：C / 基础 CRT 构造可直接证明；不是新下界，不是共同路径证明。** 该变体与 Round 3 已有的同 E CRT 双见证高度相关，是否提供新路径价值尚未证明。不能把它当成已经解决旧生成器方向问题；旧 Mansour generator 的整除方向错误仍然存在。若继续，应先检查它是否比已存在的同 E witness 产生新的不可分辨性，而不是重做 CRT。

## 11. P0-2（Round 8B 反转 jet 创新预算 $2^{O(T)}$ 猜想）已被精确反例否定（2026-12-15，状态：W + L + T）

对 $D=2^r\ge4$, $k=D-1$, $Q_0(x)=x^{k-1}(x-2)$，定义严格链式非精确 Floor 商序列 $Q_{i+1}=\lfloor P_i/Q_i\rfloor$：
\[
P_{2j}=x^{D+k-1},\qquad P_{2j+1}=Q_{2j}Q_{2j+1}^2+(x^k-x^{D+k-1})Q_{2j+1}+1.
\]
在 $x>2^{D^s}+2^{D^{s-1}}$ 上，每一步均为非零余数的严格 Floor、次数差恒为 $e_i=D-1$，但 $P_{2j+1}$ 中 $Q_{2j}Q_{2j+1}-x^{D+k-1}=-2^{D^{j+1}}x^{k-1}$ 的首项抵消把余数直接注入 $[t^1]$ 项，产生 $Q_{2s}^*(t)=1-2^{D^s}t$，在深度 $T=O(r+s)$ 下使反转 jet 系数位长与创新范数 $\|P_{2s-1}^*-1\|_\rho$（对任意 $\rho\ge2^{-2^{O(T)}}$）均达 $2^{\Omega(T^2)}$。精确两步恒等式已由 Lean 4 形式化（`B05Lean.p02_chained_quotient_step`）并纳入 `verification/test_repair_regressions.py`。触发 Round 8B 停止规则 5：禁止继续尝试证明不限制首项抵消的通用反转 jet 创新界。
