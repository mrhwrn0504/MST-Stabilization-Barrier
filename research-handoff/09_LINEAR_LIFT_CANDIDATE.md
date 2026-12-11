# 线性生成链候选：证明草稿、规模障碍与停止条件

## 1. 旧生成链

Mansour 两变量 GCD path construction 的生成链：
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},
\quad \delta_i\ge1,\quad
\lambda_i\equiv0\pmod{\alpha_3}.
\]

它保持
\[
u_i\equiv u_{i+2}\pmod{u_{i+1}},
\]
所以 gcd 不变，并能保持 \(u_{i+1}\mid u_i(u_i-1)\)。

但幂次 lift 会让 top input 的规模快速增长；当前 GCD—IDEM 归约只导入 \(\Omega(\log\log n)\) 量级障碍，生成链的量化增长是改进瓶颈。

## 2. 线性 lift 候选

希望改为
\[
x=\lambda y+z.
\]

取 \(P,Q\in\mathbb Z[x,y]\)，总次数不超过 \(D\)。设 \(Q_d\) 是 \(Q\) 的最高次齐次部分，最高 \(y\)-次数为 \(d\)。

在当前 congruence modulus 的 \(D+1\) 个不同正倍数中选择 \(\lambda\)，使
\[
c=Q_d(\lambda,1)\ne0.
\]
这是因为 \(Q_d(\lambda,1)\) 是次数至多 \(D\) 的非零多项式，至多有 \(D\) 个根。若 \(\lambda\) 是当前 modulus 的倍数，则同余条件有机会保留。

代入
\[
x=\lambda y+z
\]
得到 \(\widetilde P(y,z),\widetilde Q(y,z)\)。由于最高齐次部分在 \(y\) 上的 leading coefficient 是 \(c\)，它不依赖 \(z\)。在 \(\mathbb Q[z][y]\) 中做多项式除法：
\[
\widetilde P=\widetilde Q S+R,\qquad \deg_yR<d.
\]
总次数仍可控制在 \(D\) 的量级。

在区域
\[
y>z^A,\qquad A>D+1
\]
上，候选余数比估计为
\[
\left|\frac{R(y,z)}{\widetilde Q(y,z)}\right|
\le C_1 y^{-1+(D-d+1)/A},
\]
指数为负，因此随 \(y\to\infty\) 趋于零。之后可能通过清除 \(S\) 的有理系数分母、固定 residue class 和 sign cell，使 floor 值稳定。

**这只是候选局部估计，不是已完成的线性生成链定理。**

## 3. 关键结构障碍：线性公式不代表线性规模

原 GCD base set 要求
\[
x>y^{\alpha_1}.
\]
若仍令 \(x=\lambda y+z\)，且 \(0<z<y\)，则必须有
\[
\lambda y+z>y^{\alpha_1},
\]
所以
\[
\lambda>y^{\alpha_1-1}-z/y.
\]
当 \(\alpha_1>1\)，\(\lambda\) 本身必须大到约 \(y^{\alpha_1-1}\)。这可能完全抵消线性递推的规模优势。

**因此，线性 lift 不能只在旧 base set 上替换幂次。必须重新设计 nested path sets：lower generator 仍保留足够的 \(y>z^A\) 分离，以支撑局部多项式除法；top pair 则不再要求旧的 power separation，或只要求更弱的线性分离。**

## 4. 三项证明义务

1. **高度/模数累计：**多次多项式除法、分母清除和 residue refinement 后，系数高度和 AP modulus 是否仍可控？
2. **双见证保留：**符号细分、比较节点和 exact-division 有效域是否会把 gcd=1 与 gcd>1 的两个见证分开？
3. **生成集合重设计：**新 path sets 是否仍能保证共同路径 lemma，并使最终 top inputs 位长足够小？

## 5. 决定性实验

先构造最坏情况 \(P,Q\)：
- \(Q_d(\lambda,1)\) 的根尽量多；
- 系数高度取到允许上界；
- 当前 modulus 较大；
- \(S\) 的有理系数分母尽量大；
- \(R/\widetilde Q\) 的符号在参数域内变化；
- 两个 gcd witnesses 位于不同 sign/residue cells 的边界附近。

然后检查：
1. \(\lambda\) 的最小可选值；
2. 每次分母清除引入的 modulus；
3. 两个见证是否仍在同一 branch；
4. top pair bitlength 相比旧幂次链是否真正下降；
5. 是否可以将候选局部 lemma 归纳到所有节点。

## 6. 停止条件

若保持旧的 \(x>y^{\alpha_1}\) 必须让 \(\lambda=\Omega(y^{\alpha_1-1})\)，而新路径集无法放松这个条件，则停止“直接线性替换旧幂次生成链”的路线。

不要在失败后不断增加分母、符号和高度引理。要么重设计 path set，要么撤回线性 lift，转向其他不变量。

## 7. 当前状态

- \(x=\lambda y+z\) 的代数局部思路：C（候选）。
- 余数比趋零的估计：研究笔记中的候选估计，需完整核对假设。
- 重复特化后的高度/模数界：未解决。
- 双见证同路径：未解决。
- 替代 path set：未解决。
- 该路线能否改进 \(\Omega(\log\log n)\)：未知。