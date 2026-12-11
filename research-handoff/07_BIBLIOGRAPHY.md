# 主要文献与可用范围

以下文献按本项目的用途分组。引用文献不意味着其定理自动适用于 Model B；每次使用必须核对运算模型、常数、输入域和输出问题。

## A. MST / GCD / Floor 计算树

### 1. Mansour, Schieber, Tiwari (1991), GCD
Yishay Mansour, Baruch Schieber, Prasoon Tiwari, “A Lower Bound for Integer Greatest Common Divisor Computations,” *Journal of the ACM* 38(2), 453–471 (1991).

- [JACM bibliography entry](https://projects.csail.mit.edu/jacm/References/mansourst1991%3A453.html)
- [Article abstract / bibliographic record](https://d3ccyth396mz21.cloudfront.net/publications/a-lower-bound-for-integer-greatest-common-divisor-computations)
- [DOI-related record](https://doi.org/10.1145/103418.103419) — DOI should be checked against publisher metadata before formal citation.

**可用范围：**对 GCD=1 判定的计算树下界，含常数限制和 truncation/floor 技术。论文摘要明确给出 \(\Omega(\log\log n)\) 级别结果。不要将其误读为 \(\Omega(\log n)\)。

### 2. Mansour (1990), MIT thesis
Yishay Mansour, *On the Complexity of Computing Algebraic Functions*, MIT/LCS/TR-481, September 1990.

- [MIT DSpace record](https://dspace.mit.edu/entities/publication/172365ed-130d-4242-903c-c92be0a8efa1)
- [PDF mirror](https://bitsavers.trailing-edge.com/pdf/mit/lcs/tr/MIT-LCS-TR-0481.pdf)

**本项目最关键位置：**
- Chapter 4, §4.2, “Inputs structure”；
- §4.3, two-variable path construction；
- Lemma 4.6（共同路径子集）；
- Lemma 4.7（同一生成集合中的不同 gcd 见证）；
- Theorem 4.8（GCD relatively-prime decision lower bound）。

论文 PDF OCR 行号会有公式乱码；引用时以 PDF 页码/定理编号为准。该 thesis 的 path argument 使用生成集合和共同路径，而不是简单的“两点天然在同一路径”。

### 3. Mansour, Schieber, Tiwari (1991), floor
Yishay Mansour, Baruch Schieber, Prasoon Tiwari, “Lower Bounds for Computations with the Floor Operation,” *SIAM Journal on Computing* 20(2), 315–327 (1991).

- [SIAM article](https://epubs.siam.org/doi/10.1137/0220020)
- DOI: `10.1137/0220020`

**可用范围：**floor computation trees、单变量输入下界方法。不能直接替代本文的二维 GCD path lemma。

## B. JMW / 整数除法与稳定化

### 4. Just, Meyer auf der Heide, Wigderson (1989)
Bettina Just, Friedhelm Meyer auf der Heide, Avi Wigderson, “On Computations with Integer Division,” *RAIRO Informatique Théorique et Applications* 23(1), 101–111 (1989).

- [JMW paper PDF](https://www.numdam.org/article/ITA_1989__23_1_101_0.pdf)

**可用范围：**整数除法计算树和几何数论思路。Mansour thesis 对 JMW 的描述强调常数整数除法模型。不要把该文的下界直接声称为包含乘法、变量除数的完整 Model B 下界。本项目使用的是定性 AP stabilization 思路；其累计模数/阈值定量界仍未完成。

## C. Thue–Morse / 连分数 / 数论

### 5. Queffélec (1998)
Martine Queffélec, “Transcendance des fractions continues de Thue–Morse,” *Journal of Number Theory* 73(2), 201–211 (1998).
DOI: `10.1006/jnth.1998.2305`.

**可用范围：**Thue–Morse continued fractions 的超越性背景。超越性/非周期性不自动给出计算树不可压缩性；本仓库已有具体 \(O(\log n)\) 恢复算法。

### 6. Schönhage (1971)
Arnold Schönhage, “Schnelle Berechnung von Kettenbruchentwicklungen,” *Acta Informatica* 1, 139–144 (1971).

**可用范围：**快速连分数计算背景。需明确区分位复杂度与本项目的 unit-cost arithmetic operation count。

## D. PARITY / 指数和 / 通信复杂度

### 7. Gel'fond (1968)
Alexander O. Gel'fond, “Sur les nombres qui ont des propriétés additives et multiplicatives données,” *Acta Arithmetica* 13(3), 259–265 (1968).

**可用范围：**Thue–Morse dyadic exponential-sum estimate 的来源。

### 8. Newman (1969)
Donald J. Newman, “On the number of binary digits in a multiple of three,” *Proceedings of the AMS* 21(3), 719–721 (1969).

### 9. Forster (2002)
Jürgen Forster, “A Linear Lower Bound on the Unbounded Error Probabilistic Communication Complexity,” *Journal of Computer and System Sciences* 65(4), 612–625 (2002), DOI `10.1016/S0022-0000(02)00019-3`.

**可用范围：**sign-rank / communication-complexity consequence。IP packing 在本仓库是 parameterized/nonuniform 形式，不是 uniform constant-step Model B algorithm。

### 10. Green, Tao (2012)
Ben Green, Terence Tao, “The Quantitative Behaviour of Polynomial Orbits on Nilmanifolds,” *Annals of Mathematics* 175(2), 465–540 (2012).

**可用范围：**原先考虑的 Weyl/nilmanifold路线背景。当前论文认为一参数有限嵌套 floor 的定性稳定化不必依赖多维 Weyl/nilmanifold 估计；定量分支占用仍开放。

## E. 其他复杂度背景

### 11. van den Dries, Moschovakis (2004)
“Is the Euclidean Algorithm Optimal Among Its Peers?” *The Bulletin of Symbolic Logic* 10(3), 390–418 (2004).

### 12. van den Dries, Moschovakis (2009)
“Arithmetic Complexity,” *ACM Transactions on Computational Logic* 10(1), 1:1–1:49 (2009).

### 13. Shamir (1979)
Adi Shamir, “Factoring Numbers in \(O(\log n)\) Arithmetic Steps,” *Information Processing Letters* 8(1), 28–31 (1979).

**重要：**Shamir 结果提醒 unit-cost arithmetic model 中大整数可通过少量算术步骤构造。它不是本项目二次多项式因式分解问题的直接下界/上界证明。

## F. 文献使用检查清单

引用任何结果时，必须记录：
1. 原文的 operation set；
2. 输入是整数还是实数；
3. 是否允许 rational division、floor、mod、exact division；
4. 常数是 `{0,1}` 还是可任意使用；
5. 是 decision tree depth、RAM time、bit complexity 还是 arithmetic step complexity；
6. 结论针对 GCD、PARITY、平方根还是 quadratic factorization；
7. reduction 的输入位长是否只增加常数因子；
8. 是否存在部分运算/定义域问题。

尤其不要把 JMW 的 constant-division 模型、MST GCD 模型和本项目 Model B 混为一谈。