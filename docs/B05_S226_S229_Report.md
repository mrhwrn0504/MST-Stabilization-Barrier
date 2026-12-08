# B-05 本轮新增证明与反例归档（S226–S229，2026-12-06）

> **模型约定**：严格遵守模型 B（输入仅 $a,b,c\in\mathbb{Z}$，$a\ne 0$，$|a|,|b|,|c|<2^n$，$n$ 不输入；仅 `0,1` 免费；`+,-,*,<,=,>,floor` 及有整除保证的精确除法各计 $1$ 步）。
> **验算脚本**：`verify_b05_new_results_20261206.py`（全部断言 100% PASS）。

---

## S226（`Theorem K2-Fixed`，条件已证 —— 路线 B，完整修复 S200–S205 并直连本原 B-05）

### 1. 本原 B-05 嵌入与全程序约束
对任意正幺模基矩阵 $M_k=\begin{pmatrix}h_k&g_k\\a_k&b_k\end{pmatrix}\in\mathrm{SL}_2(\mathbb{Z}_{>0})$（记 $X_0=h_k+g_k,\; Y_0=a_k+b_k$，$\gcd(X_0,Y_0)=1$）与 $S_1(K)=\begin{pmatrix}2K&2K-1\\2K+1&2K\end{pmatrix}$，记 $M_k S_1(K)=\begin{pmatrix}h(K)&g(K)\\a(K)&b(K)\end{pmatrix}$：
$$h(K)=2X_0K+g_k,\quad g(K)=2X_0K-h_k,\quad a(K)=2Y_0K+b_k,\quad b(K)=2Y_0K-a_k,$$
$$N(K)=g(K)h(K),\qquad E(K)=h(K)b(K),\qquad R(K)=a(K)b(K).$$
由 $\det(M_k S_1(K))=h b-g a=1$ 得精确幂等恒等式 $E^2-E=NR$。构造 B-05 输入：
$$f_K(X)=N(K)X^2+\bigl(2E(K)-1\bigr)X+R(K)=\bigl(h(K)X+a(K)\bigr)\bigl(g(K)X+b(K)\bigr).$$
* **本原性**：若素数 $p\mid N$ 且 $p\mid 2E-1$，由 $N\mid E(E-1)$ 知 $p\mid E$ 或 $p\mid E-1$，均推出 $p\mid 1$，矛盾。故 $\gcd(N,2E-1,R)=1$。
* **约束任意合法 B-05 输出**：由 `S184/S199/S206`，内容为 $1$ 的二次式无任何分配自由度，**任何**合法完整因式输出 $(pX+q)(rX+s)=f_K(X)$ 必满足 $\{p,r\}=\{\varepsilon h(K),\varepsilon g(K)\}$（$\varepsilon\in\{\pm 1\}$），其首项系数皆为关于 $K$ 的**精确 1 次（奇次）**整多项式。

### 2. 幂等坐标环 $\mathcal{R}$ 规范形与偶次不变量
定义坐标环 $\mathcal{R}=\mathbb{Z}[N,E,R]/(E^2-E-NR)$。每个 $W\in\mathcal{R}$ 具有唯一规范形
$$W=P_0(N,R)+E\cdot P_1(N,R),\qquad P_0,P_1\in\mathbb{Z}[N,R],$$
加权总次数 $d=\deg_{\mathcal{R}}(W):=\max(\deg P_0,\,1+\deg P_1)$。在 $S_1(K)$ 上：
$$W(N(K),E(K),R(K))=4^d\,\Phi_W(X_0,Y_0)\,K^{2d}+O(K^{2d-1}),$$
其中
$$\Phi_W(x,y):=P_{0,\mathrm{top}}(x^2,y^2)+xy\cdot P_{1,\mathrm{top}}(x^2,y^2)\in\mathbb{Z}[x,y]$$
为 $2d$ 次齐次整多项式。由于 $P_{0,\mathrm{top}}(x^2,y^2)$ 仅含 $x,y$ 偶次幂单项式，而 $xy\cdot P_{1,\mathrm{top}}(x^2,y^2)$ 仅含奇次幂单项式，两类单项式完全不交，故 **$W\ne 0\text{ in }\mathcal{R}\implies\Phi_W(x,y)\not\equiv 0$**。对泛型 $\alpha=\lim Y_0/X_0\in\mathcal{G}_0$（Remez–Cartan 避开次数 $\le 2fD$、高度 $\le H_{\mathrm{tot}}$ 的全体零点），$\Phi_W(X_0,Y_0)\ne 0$，因此**每个非零受限高度元素 $W\in\mathcal{R}$ 的 $K$-次数严格为偶数 $2d$**。

### 3. $\mathcal{R}$-伪除法与 Case A / Case B 完全二分
对任意 $P,Q\in\mathcal{R}$ 且 $\deg_{\mathcal{R}}(P)>\deg_{\mathcal{R}}(Q)\ge 0$，记 $\Phi_Q=\gamma_Q\Phi_Q^{\mathrm{prim}}$（$\gamma_Q=\mathrm{content}(\Phi_Q)\in\mathbb{Z}_{>0}$）。执行至多 $\Delta d=\deg_{\mathcal{R}}(P)-\deg_{\mathcal{R}}(Q)$ 轮 $\mathcal{R}$-伪除法（初值 $C=1,A_{\mathrm{alg}}=0,P_0=P$）：
* 在第 $t$ 步（只要 $\deg_{\mathcal{R}}(P_t)>\deg_{\mathcal{R}}(Q)$），求齐次 GCD $G_t=\gcd_{\mathbb{Z}[x,y]}(\Phi_{P_t},\Phi_Q)$，写 $\Phi_{P_t}=G_t\widetilde{\Phi}_{P_t}$、$\Phi_Q=G_t\widetilde{\Phi}_Q$。
* **Case A（$\deg\widetilde{\Phi}_Q\ge 1$）**：立即终止。此时在 $\mathcal{R}$ 中恒有 $C\cdot P=A_{\mathrm{alg}}\cdot Q+P_t$，且 $\gcd_{\mathbb{Z}[x,y]}(\widetilde{\Phi}_{P_t},\widetilde{\Phi}_Q)=1$，$\operatorname{Res}(\widetilde{\Phi}_{P_t}^{\mathrm{prim}},\widetilde{\Phi}_Q^{\mathrm{prim}})\ne 0$。令 $\Delta=\deg_{\mathcal{R}}(P_t)-\deg_{\mathcal{R}}(Q)\ge 1$，则 $\mathbb{Q}[K]$ 长除商 $A^{(1)}(K)$ 的 $K^{2\Delta}$ 系数既约分母满足**无 $1/C$ 损失的锐下界**：
  $$\operatorname{denom}\!\left(\operatorname{coeff}_{K^{2\Delta}}(A^{(1)})\right) \;\ge\; \frac{|\widetilde{\Phi}_Q^{\mathrm{prim}}(X_0,Y_0)|}{(\gamma_P/\gcd(\gamma_P,C\gamma_Q))\cdot 4^\Delta\cdot|\operatorname{Res}(\widetilde{\Phi}_{P_t}^{\mathrm{prim}},\widetilde{\Phi}_Q^{\mathrm{prim}})|}\gg 2^{\Omega(\log X_0)}.$$
* **Case B 步（$\deg\widetilde{\Phi}_Q=0$）**：$\widetilde{\Phi}_Q=c_{\mathrm{step}}\in\mathbb{Z}\setminus\{0\}$（必整除 $\gamma_Q$）。将偶次齐次多项式 $\Psi_t=\operatorname{sgn}(c_{\mathrm{step}})\widetilde{\Phi}_{P_t}$ 按 $x^{2i}y^{2j}\mapsto N^iR^j$、$x^{2i+1}y^{2j+1}\mapsto E N^iR^j$ 唯一提升为 $S_t\in\mathcal{R}$，更新 $C\leftarrow |c_{\mathrm{step}}|C$、$A_{\mathrm{alg}}\leftarrow |c_{\mathrm{step}}|A_{\mathrm{alg}}+S_t$、$P_{t+1}\leftarrow |c_{\mathrm{step}}|P_t-S_t Q$，严格降次 $\deg_{\mathcal{R}}(P_{t+1})<\deg_{\mathcal{R}}(P_t)$。若循环结束于 $\deg_{\mathcal{R}}(P_*)\le\deg_{\mathcal{R}}(Q)$，则在每个剩余类 $K\equiv K_0\pmod C$（对充分大 $K\ge K_{\mathrm{thr}}$）上精确冻结为 $\frac{A_{\mathrm{alg}}(N,E,R)-r_0}{C}+c_0\in\frac{1}{C}\mathcal{R}$。
  * **特例推论**：凡 $\gamma_Q=1$（如 $Q=N$、`S202` 的 $E^3/N$、$Q=N+1$ 的 $E^2/(N+1)$）必有 $C=1$，无需剩余类限制，甚至支持任意深度 $T$ 自适应嵌套的本原首部 Case-B 链。
  * **反直觉发现**：$Q=cN^r$ 在 $r\ge 2$ 时并不普遍冻结——例如 $E^5/(3N^2)$ 在 $\mathcal{R}$ 中余出 $3NER$（$\deg_{\mathcal{R}}=3>2$），自动进入 Case A 且 $K^2$ 系数分母恰为 $X_0$。

### 4. 主定理（`Theorem K2-Fixed`）
在模型 B 中，对任意深度为 $T$ 的计算树：允许先执行任意层嵌套尺度不变 floor 及任意层 $\gamma_Q=1$ 的 Case-B floor（覆盖 `S202–S204`），再执行 **$f$ 次并行、完全任意的有理式 floor** $y_i=\lfloor P_i(a,b,c)/Q_i(a,b,c)\rfloor$（无 `S200/S201/S202` 排除条件）及任意模余 $P_i\bmod Q_i$，后接任意无 floor 代数树，若其在所有 $n$ 位输入上正确求解 B-05（输出任一合法完整因式或判定不可约），则必满足：
* $f=1$：$T \ge \frac{1}{4}\log_2 n - O(\log\log n)$；
* 一般 $f\ge 1$：$f^4 T^2\cdot 16^T + f^{f+2}\cdot 8^T(T+\log f) = \Omega(n)$（常数 $f$ 得 $T\ge\frac{1}{4}\log_2 n - O_f(\log\log n)$；任意并行 $f\le T$ 得 $T=\Omega(\log n/\log\log n)$）。

**证明要点**：对并行 $f$ 个 floor 在统一进度模数 $M_{\mathrm{all}}=\prod C_i$ 下分出 Case B 与 Case A；对 Case A 的有理系数相位向量，由饱和格 $\Lambda$ 的幺模基变换 $U\in\mathrm{GL}_{|\mathcal{A}|}(\mathbb{Z})$ 与定量 Weyl（Green–Tao Prop. 4.3 / Theorem G3）证明：任何使指数和偏大的小频率 $\vec{m}$ 必因“Case A 的 $u^{2\Delta}$ 分母既满足上界 $r\le 2^{O(fD\log X_0)}$ 又满足结式下界 $r\ge 2^{\Omega(\log X_0)}\gg q_{\mathrm{Weyl}}$”而被迫落入 Case B，从而经 $U$ 消去。在剩余活跃环面 $\mathbb{T}^{a'}$ 上用 Remez/Markov 切出避开全部 $\le 3^{T+1}$ 个后 floor 树比较与输出首项零点的洁净开盒 $\mathcal{C}'$，其上必存在 $u$ 走同一叶子 $L^*$；若输出方程非恒零则直接出错，若恒零则代入盒内小分母有理点 $\vec{\psi}_0$ 得到仅依赖 $(N,E,R)$ 的有理函数匹配奇次输出 $\pm h(K)$，与 $\mathcal{R}$ 的偶次不变量矛盾。证毕。

---

## S227（`S225` 漏洞修补与自适应倍增深度，条件已证 —— 路线 A）

### 1. 原 `S225` 第 1009 行的反例与修补
原 `S225` 宣称 $T_i=2G_0 L R_i$ 恒有 $\gcd(R_i,R)=1$ 及 $\gcd(T_i,B)=G_1$。**反例**：$L=26,R=15,(u,v)=(1,2),h=1\implies R_0=11,R_1=4,R_2=3$，此时 $\gcd(R_2,R)=\gcd(3,15)=3\ne 1$，故 $\gcd(T_2,B)=156=3G_1\ne G_1$。

**精确修补不变量**：因 $\gcd(R_{-1},R_0)=\gcd(R,L-q_0 R)=\gcd(R,L)=1$，由欧几里得递推归纳，**对一切 $i\ge 0$（只要 $T_i>0$）恒有 $\gcd(R_i,R_{i-1})=1$**。因此
$$G_*:=\gcd(T_i,T_{i-1})=2G_0 L\cdot\gcd(R_i,R_{i-1})=2G_0 L.$$
这不仅彻底修补了任意深度 $i\ge 0$ 的正确性，还**完全消除了原 `S225` 的 $\delta\in\{1,2\}$ 奇偶分支**：直接精确除法（由 $H=2G_0 L^2$ 保证整除）得
$$L = H / G_*,\qquad G_0 = G_* / (2L),$$
随后按 `S223` 回填 $|l|=\sqrt{|am|/G_0}$、$U=a/|l|$、$V=m/|l|$、$r_1=k/U$，并回乘验证 $p r=a,\,ps+qr=b,\,qs=c$。（当 $T_0=0$ 时 $R=1$，取 $G_*=T_{-1}=2B=2G_0 L$ 同一公式仍成立。）

### 2. 自适应预算倍增统一界
在轮次 $t=1,2,4,8,\dots$（总成本几何级数 $\le 2t$），将 $(T_{-1},T_0)$（及转置方向 $(T'_{-1},T'_0)$）推进到第 $t$ 步（每次 $2$ 步模型 B 运算；若提前得 $T_k=0$ 则 $T_{k-1}=G_*$ 立即恢复），并对当前相邻对 $(T_t,T_{t-1})$ 分配 $t$ 步预算运行 `S40`。因欧几里得余数单调不增（$t\ge j\implies R_t\le R_j$）且归一化小输入为 $R_t$（非 $2R_t$），对所有输入统一满足模型 B 步数：
$$O\!\left(1+\sqrt{\log(n+2)}+\min\Bigl\{\min_{j\ge 0}\bigl(j+\sqrt{\log(1+R_j)}\bigr),\;\min_{j\ge 0}\bigl(j+\sqrt{\log(1+R'_j)}\bigr)\Bigr\}\right),$$
最坏情形自动不劣于全局 $O(\sqrt{n})$。

---

## S228（平方比率与余数链上的精确 $p$-进估值剥离，条件已证 —— 路线 A）

对任意固定有限素数集 $\mathcal{P}$（最简取 $\mathcal{P}=\{2\}$），在模型 B 中无需知道 $n$：对任意正整数 $Z$，通过重复平方 $p,p^2,p^4,\dots,p^{2^k}$ 直至不整除 $Z$（每次用 `q=floor(Z/cur)` 与 `q*cur==Z` 检验，计 $4$ 步），再从高次幂贪心向下拼装，恰用 $O(\log\log(Z+2))=O(\log n)$ 步精确求出 $p^{v_p(Z)}$ 与 $v_p(Z)$（所有除法皆经精确整除检验保证）。

1. **首层剥离（$(H,J,B)$）**：因 $\gcd(L,R)=1$，有 $v_p(H)-v_p(J)=2(v_p(L)-v_p(R))$，精确整除剥离 $L,R$ 中的全部 $\mathcal{P}$-光滑因子。
2. **余数链剥离（$(T_i,T_{i-1})$）**：由 `S227` 知 $\gcd(R_i,R_{i-1})=1$，故 $p$ 不同时整除 $R_i$ 与 $R_{i-1}$，从而
   $$\max\bigl(0,\,v_p(T_i)-v_p(T_{i-1})\bigr)=v_p(R_i)$$
   精确成立！用精确除法置 $\widetilde{T}_i:=T_i/p^{v_p(R_i)}=2G_0 L\cdot R_i^{(\mathcal{P}\text{-free})}$，仍保持 $\gcd(\widetilde{T}_i,T_{i-1})=2G_0 L=G_*$，而 `S40` 归一化小输入降至 $R_i^{(\mathcal{P}\text{-free})}$。
3. **严格超越 `S40/S223–S225` 的显式无限族**：取 $R$ 为最接近 $2^k\sqrt[3]{2}$ 的奇数（$2^k<R<2^{k+1}$），$L=R+2^k$，另一方向取独立非周期 $\{1,3\}$ 难对，内容 $h\ge 1$ 任意。此时 $q_0=1$、$R_0=2^k=2^{\Theta(n)}$、连分数长度 $\Theta(n)$、`S40/S223/S224/S225(固定深度)` 全需 $\Theta(\sqrt{n})$ 步；而 `S228` 对 $(T_0,T_{-1})$ 一次 $2$-进剥离直接得到 $\widetilde{T}_0=T_0/2^k=G_*$，总成本仅 **$O(\log n)$ 模型 B 步**（实测 $n=405$ 位仅用 $84$ 步剥离并精确回填）。与 `S227` 交错运行得总成本：
   $$O_{\mathcal{P}}\!\left(\sqrt{\log(n+2)}+\min\Bigl\{\min_{j\ge 0}(j+\sqrt{\log(1+R_j)}),\;\min_{j\ge 0}\bigl((j+1)\log(n+2)+\sqrt{\log(1+R_j^{(\mathcal{P}\text{-free})})}\bigr)\Bigr\}\right)$$
   （对两方向取最小）。

---

## S229（同时逃逸 `S40` 与全部 `S223–S225` 证书的本原最坏族，条件/反例族已证 —— 切片 7）

* **重要警示（周期连分数被 `S224` 秒杀）**：任何周期连分数（如 Fibonacci $(F_{t+1},F_t)$）均满足固定二次方程（如 $F_{t+1}^2-F_t^2-F_{t+1}F_t=(-1)^t=\pm 1$），故单个 `S224` 候选 $(\alpha,\beta)=(0,1)$ 即可在 $O(\sqrt{\log n})$ 步内击穿！
* **显式非周期有界商最坏族**：定义稀疏跳跃词 $a_k=1+\mathbf{1}_{k=2^m}$（取自 $\{1,2\}$）与 $\theta=[a_0;a_1,a_2,\dots]$，取第 $t$ 渐近分数 $(p_t,q_t)$：
  * **族 A（精准落入 `IDEM_n` / $\Delta=1$）**：$(L_t,R_t)=(p_t,q_t)$、$(U_t,V_t)=(p_{t-1},q_{t-1})$、$h=1$，满足 $|L_t V_t-R_t U_t|=1$、内容为 $1$、$n=\Theta(t)$。
  * **族 B（双独立全奇数方向）**：$(L_t,R_t)$ 取 $a_k=1+2\cdot\mathbf{1}_{k=2^m}\in\{1,3\}$，$(U_t,V_t)$ 取 $b_k=1+2\cdot\mathbf{1}_{k=3^m}\in\{1,3\}$，在 $t\equiv 0\pmod 3$ 时 $L_t,R_t,U_t,V_t$ 全部严格为奇数（$v_2=0$）。
* **严格同时逃逸证明**：
  1. `S40` / `S207` / `S215` / `S218` / `S220`：$\min(L_t,R_t,U_t,V_t)\ge F_{t+1}=2^{\Theta(n)}$，且和差与交叉差无小公因式可借。
  2. **`S223` 及任意固定有限 `S224` 表 $\mathcal{A}$**：因 $(a_k)$ 含任意长的 $1$-连续段，绝非最终周期，由**拉格朗日定理** $\theta$ 不是二次无理数；故对任意非零 $(\alpha,\beta)\in\mathcal{A}$ 均有 $c_{\alpha,\beta}:=\min_{z\in\mathbb{Z}}|(\alpha+\beta)\theta^2-z\theta+(\alpha-\beta)|>0$，从而对充分大 $t$ 恒有 $|E_{\alpha,\beta}(L_t,R_t)|\ge\frac{1}{2}c_{\alpha,\beta}R_t^2=2^{\Theta(n)}$（两方向同理）。
  3. **全深度 `S225`（含 `S227` 自适应版）**：因每个部分商 $\ge 1$，对**一切** $0\le j\le t-1$，余数 $R_j$ 是长 $t-j-1$ 的连分式多项式，故 $R_j\ge F_{t-j}$，不仅对固定 $j$ 有 $R_j=2^{\Theta(n)}$，即使自适应优化深度亦恒有 $\min_{0\le j\le t}(j+\sqrt{\log(1+R_j)})=\Omega(\sqrt{n})$。
