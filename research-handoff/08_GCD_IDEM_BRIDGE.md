# GCD—IDEM 精确桥梁：完整推导和移植义务

## 1. 目标

构造一个从受限 GCD 输入到 IDEM 二次因式分解输入的映射，使因式分解输出能够恢复原始 gcd。该路线提供一个独立的计算树路径证明入口，但当前只导入 \(\Omega(\log\log n)\) 级别障碍，弱于项目已有的 \(\Omega(\sqrt{\log n})\) 总体下界。

固定源码：
- `research/structured_gcd_bridge.md`
- `paper/main.tex` 的 IDEM 定义/唯一分解（55–95 行）
- `verification/test_repair_regressions.py::test_structured_gcd_idem_embedding_and_generator_witnesses`

## 2. 精确代数嵌入

取整数
\[
x>y>0,\qquad y\mid x(x-1).
\]
定义
\[
N=y,\qquad E=x,\qquad R=\frac{x(x-1)}y.
\]
则
\[
E^2-E=NR.
\]

令
\[
h=\gcd(x,y),\qquad g=y/h.
\]
写
\[
x=hB,\qquad y=hg.
\]
由 \(h=\gcd(x,y)\) 得 \(\gcd(B,g)=1\)。又因为
\[
hg=y\mid x(x-1)=hB(x-1),
\]
所以 \(g\mid B(x-1)\)。结合 \(\gcd(B,g)=1\)，得到
\[
g\mid x-1.
\]
故
\[
A=(x-1)/g\in\mathbb Z,\qquad B=x/h\in\mathbb Z.
\]

并且
\[
hB-gA=x-(x-1)=1.
\]
所以
\[
M=\begin{pmatrix}h&g\\A&B\end{pmatrix}
\in SL_2(\mathbb Z_{>0}).
\]

于是
\[
\boxed{
yX^2+(2x-1)X+\frac{x(x-1)}y
=(hX+A)(gX+B).
}
\]

验证中间项：
\[
hB+gA=x+(x-1)=2x-1.
\]
常数项：
\[
AB=\frac{x-1}{g}\frac{x}{h}
=\frac{x(x-1)}{hg}
=\frac{x(x-1)}y.
\]

行列式 1 还推出 \(\gcd(h,A)=\gcd(g,B)=1\)，所以线性因子 primitive。

## 3. 任意有效因式分解输出恢复 gcd

设算法输出
\[
(pX+q)(rX+s).
\]
比较系数：
\[
pr=hg,\quad ps+qr=2x-1,\quad qs=AB.
\]
于是
\[
(ps-qr)^2=(ps+qr)^2-4(pr)(qs)=1.
\]
令
\[
\epsilon=ps-qr\in\{-1,1\}.
\]
定义
\[
\boxed{
H=\frac{p+r+\epsilon(p-r)}2.
}
\]

若 \(\epsilon=1\)，则由
\[
ps+qr=2x-1,\quad ps-qr=1
\]
得 \(ps=x\)，所以公式给出 \(H=p\)。

若 \(\epsilon=-1\)，则 \(qr=x\)，公式给出 \(H=r\)。

结合唯一 primitive factorization（因子排列和全局符号），有
\[
H=\pm h=\pm\gcd(x,y).
\]
因此
\[
\boxed{H^2=\gcd(x,y)^2.}
\]

故在因式分解输出后追加常数规模的 \(H^2=1\) 比较，就得到 GCD-coprimality Boolean decision。这个 postprocessing 是为了把“输出不同”转成“布尔答案不同”。

## 4. GCD generator recurrence 保持关键整除条件

Mansour 两变量 GCD path construction 使用生成链
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},
\qquad \delta_i\ge1,\quad
\lambda_i\equiv0\pmod{\alpha_3}.
\]
于是
\[
u_i\equiv u_{i+2}\pmod{u_{i+1}}.
\]

若
\[
u_{i+1}\mid u_{i+2}(u_{i+2}-1),
\]
则同余立即给出
\[
u_{i+1}\mid u_i(u_i-1).
\]

同时
\[
\gcd(u_i,u_{i+1})
=\gcd(u_{i+2},u_{i+1}).
\]

因此，若 base generator pair 满足 \(v\mid u(u-1)\)，顶部 pair 仍满足所需 IDEM divisibility，且 gcd 被保持。

## 5. 两个 base witnesses（不需要多点根计数）

Mansour base set 要求
\[
u>v^{\alpha_1},\qquad
v>\alpha_2,\qquad
u\equiv v\equiv1\pmod{\alpha_3}.
\]
取正整数 \(\alpha_3\)，令
\[
q=1+\alpha_3.
\]
选最小 \(e\ge1\) 使
\[
b=q^e>\alpha_2.
\]
于是 \(b\equiv1\pmod{\alpha_3}\)。

定义
\[
x_{\rm cop}=1+\alpha_3 b^{\alpha_1},
\qquad
x_{\rm non}=b^{\alpha_1+1}.
\]

对两者：
\[
x>b^{\alpha_1},\quad x\equiv b\equiv1\pmod{\alpha_3}.
\]
且
\[
b\mid x(x-1).
\]

gcd：
\[
\gcd(x_{\rm cop},b)=1
\]
因为 \(x_{\rm cop}\equiv1\pmod b\)；

\[
\gcd(x_{\rm non},b)=b>1
\]
因为 \(b\mid x_{\rm non}\)。

因此两个 base pairs 都能经同一条 generator sequence 提升为有效 IDEM inputs，同时 gcd/copimality 答案不同。

为什么两个点足够：Mansour path lemma 不是说任意两个点自动走同一条路径，而是对给定计算树构造一个生成子集，使其中所有输入沿同一条路径。两个 base witnesses 通过相同生成参数进入这个 path subset。把因式分解树接上 \(H^2=1\) 的 Boolean postprocessing，再应用共同路径 lemma，即可得到同路径异答案矛盾。

最小 \(e\) 给出
\[
b=q^e\le q\alpha_2.
\]
因此 base witness 的 bitlength 受
\[
O\!\left(\alpha_1(\log\alpha_2+\log\alpha_3)+\log\alpha_3\right)
\]
控制。再结合 path lemma 中参数 \(\alpha_i\) 的增长界，可得到足够小 \(h<c\log\log n\) 时见证仍处于原定理的输入规模窗口，导入 \(\Omega(\log\log n)\) 量级障碍。严格使用时应对照 thesis Theorem 4.8 的参数界逐行核验。

## 6. Model transfer 必须明确写出

Mansour thesis Chapter 4 的 path theorem 使用
\[
\{+,-,\times,/, \lfloor\cdot\rfloor\}
\]
和初始常数 \(\{0,1\}\)，比较节点决定路径。这里 `/` 是 rational division；它比 Model B 的 partial exact integer division 更强。

若 Model B factorization tree 使用 exact division，则在其有效输入上，rational division 可模拟同一商值。因此一个对允许 rational division 的更强模型成立的下界，原则上可转移到较弱的 Model B。正式证明仍需说明：
- exact-division 节点的有效域；
- 分母为零的处理；
- factorization algorithm 对所有 IDEM inputs 的有效性；
- floor 和比较操作的对应；
- 常数生成约定；
- 归约后系数 bitlength 只增常数因子。

对 \(x,y<2^n\)，有 \(N,E<2^n\)，而 \(R<x^2<2^{2n}\)，所以输出系数位长 \(O(n)\)。

## 7. 结果范围

该路线目前导入的只是受限 IDEM 子族上的
\[
\Omega(\log\log n)
\]
障碍。它弱于已有总体
\[
\Omega(\sqrt{\log n})
\]
下界，因此不是总体数值突破。

它的研究价值是：
- 代数映射精确；
- 两个见证足够，省去原先多点根计数；
- 使用真正的共同路径论证抵抗“算法提前分开两个见证”；
- 给生成链改造提供一个具体入口。

## 8. 原始文献位置

Mansour, *On the Complexity of Computing Algebraic Functions*, MIT-LCS-TR-481 (1990):
- Chapter 4, §4.2: base sets and generator sequences；
- §4.3: path restriction lemma；
- Lemma 4.6: a common path subset；
- Lemma 4.7: different gcd witnesses in a generated set；
- Theorem 4.8: relatively-prime decision lower bound.

PDF: https://bitsavers.trailing-edge.com/pdf/mit/lcs/tr/MIT-LCS-TR-0481.pdf

## 9. 不要再做的事

- 不要重新构造大量除数/多点根计数，除非能降低生成规模；两个见证已足够触发路径矛盾。
- 不要把两个 base points 的不同 gcd 当作“自动同路径”；必须用 Lemma 4.6 的生成子集。
- 不要声称已突破 \(\Omega(\sqrt{\log n})\)。
- 不要直接套用 JMW 1989 到完整 Model B。
- 不要忽略 \(\alpha_3>0\) 和 \(e\) 最小性等参数前提。