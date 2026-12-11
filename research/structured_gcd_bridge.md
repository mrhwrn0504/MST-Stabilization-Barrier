# Structured GCD bridge for IDEM factorization

Status: exploratory research note. The local identities below are proved. The proposed use of the two-variable GCD path lemma is a lower-bound route, not a new theorem about unrestricted Model B.

## 1. Exact embedding

Let integers \(a>b>0\) satisfy
\[
b\mid a(a-1).
\]
Set
\[
N=b,\qquad E=a,\qquad R=\frac{a(a-1)}b.
\]
Put
\[
h=\gcd(a,b),\qquad g=b/h,\qquad
A=(a-1)/g,\qquad B=a/h.
\]
Write \(a=hB\) and \(b=hg\). Since \(h=\gcd(a,b)\), we have \(\gcd(B,g)=1\). The divisibility \(hg\mid hB(a-1)\) gives \(g\mid B(a-1)\), hence \(g\mid a-1\). Thus \(A\) is integral; \(B\) is integral by definition. Moreover,
\[
hB-gA=a-(a-1)=1.
\]
Thus
\[
M=\begin{pmatrix}h&g\\A&B\end{pmatrix}\in SL_2(\mathbb Z_{>0}),
\]
and
\[
NX^2+(2E-1)X+R=(hX+A)(gX+B).
\]
The two linear factors are primitive: the determinant-one identity implies \(\gcd(h,A)=\gcd(g,B)=1\). The factorization is unique up to global sign and permutation, as in the repository's strict-primitivity lemma.

If an algorithm outputs \((pX+q)(rX+s)\), then
\[
ps+qr=2a-1,\qquad (ps-qr)^2=1.
\]
Writing \(\epsilon=ps-qr\in\{\pm1\}\), define
\[
H=\frac{p+r+\epsilon(p-r)}2.
\]
If \(\epsilon=1\), then \(ps=a\) and \(H=p\); if \(\epsilon=-1\), then \(qr=a\) and \(H=r\). In either ordering and under a global sign change, \(H=\pm h\). Hence
\[
H^2=\gcd(a,b)^2.
\]
This is a constant-size algebraic postprocessing of any valid factorization output.

The map from \((a,b)\) to the quadratic input can be implemented on all positive pairs by setting
\[
R=\left\lfloor\frac{a(a-1)}b\right\rfloor.
\]
On the restricted set \(b\mid a(a-1)\), this is the exact quotient and the resulting quadratic is a valid IDEM instance. If \(a,b<2^n\), then \(N,E<2^n\) and \(R<2^{2n}\), so the coefficient bitlength increases by at most a constant factor.

## 2. Divisibility is preserved by the GCD generator recurrence

The two-variable GCD path construction in the Mansour--Schieber--Tiwari thesis uses generator chains of the form
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},
\qquad \delta_i\ge1.
\]
Consequently
\[
u_i\equiv u_{i+2}\pmod{u_{i+1}}.
\]
Therefore, if
\[
u_{i+1}\mid u_{i+2}(u_{i+2}-1),
\]
then
\[
u_{i+1}\mid u_i(u_i-1).
\]
The same recurrence preserves gcd:
\[
\gcd(u_i,u_{i+1})=\gcd(u_{i+2},u_{i+1}).
\]
Thus a base generator pair satisfying \(v\mid u(u-1)\) yields a top pair \((a,b)\) satisfying \(b\mid a(a-1)\), while preserving the gcd. This is exactly the condition needed for the IDEM embedding above.

## 3. Many-point branch-occupancy construction

A stronger replacement for the usual two-witness coprime/non-coprime argument is available at the generator level.

Fix the base-set parameters \(\alpha_1,\alpha_2,\alpha_3\), with \(\alpha_3\ge1\). Choose a prime \(p>\alpha_3\), and distinct primes
\[
q_1,\ldots,q_k>\max\{\alpha_2,p,\alpha_3\}.
\]
Let \(Q=\prod_{i=1}^k q_i\). By the Chinese remainder theorem, choose \(U\) such that
\[
U\equiv0\pmod p,\qquad
U\equiv1\pmod{\alpha_3Q},
\qquad U>\alpha_1pQ.
\]
For every nonempty divisor \(d\mid Q\), the pairs
\[
(U,d)\quad\hbox{and}\quad(U,pd)
\]
belong to the base generator set:
\[
U/v>\alpha_1,\qquad v>\alpha_2,\qquad
U\equiv1\pmod{\alpha_3}.
\]
Moreover,
\[
d\mid U-1,\qquad p\mid U,\qquad \gcd(p,d)=1.
\]
Hence both pairs satisfy the divisibility condition:
\[
v\mid U(U-1),
\]
but their gcds differ:
\[
\gcd(U,d)=1,\qquad \gcd(U,pd)=p.
\]
There are \(2^k-1\) distinct pairs of each type.

Now suppose a fixed path gives a rational expression \(F(u,v)=P(u,v)/Q_0(u,v)\) for the postprocessed output \(H^2\), with numerator and denominator degree at most \(D\), and with \(Q_0\ne0\) on the selected generator set. Choose \(k\) so that \(2^k-1>D\). Fixing \(u=U\), the polynomial
\[
P(U,v)-Q_0(U,v)
\]
has more than \(D\) distinct roots \(v=d\), so it vanishes identically. It follows that \(F(U,pd)=1\) whenever the denominator is nonzero, contradicting the required value \(p^2\).

This is a many-point version of the GCD witness argument. It can eliminate a separate final branch-occupancy step once the relevant path lemma has supplied a common rational expression in generator coordinates.

A size estimate is also available. Choosing the primes successively by Bertrand's postulate gives
\[
\log Q=O\!\left(k(\log M+k)\right),
\quad M=\max\{2,\alpha_1,\alpha_2,\alpha_3\},
\]
and the least CRT representative adjusted by multiples of \(p\alpha_3Q\) can be chosen with
\[
\log U=O\!\left(k(\log M+k)+\log M\right).
\]
Thus if \(D,M\le 2^{2^{O(t)}}\), taking \(k=O(2^{O(t)})\) still gives generator bitlength \(2^{O(t)}\), not \(D\) bits.

## 4. What this does and does not establish

The exact IDEM embedding and the divisibility-preservation identity are independent algebraic facts. The many-point root-count argument is a candidate strengthening of the final witness step in the two-variable GCD path method.

It does **not** currently improve the repository's \(\Omega(\sqrt{\log n})\) lower bound. The known two-variable path construction controls the size of the top inputs by repeatedly lifting generators with powers \(\delta_i\). The growth of those lift exponents, rather than the final two-witness occupancy argument, remains the limiting quantitative step. The many-point argument replaces the last occupancy lemma but does not by itself reduce the cumulative lift growth.

The separate Just--Meyer auf der Heide--Wigderson geometry-of-numbers route should not be treated as a ready-made solution: their 1989 paper's lower-bound result is for the restricted constant-division model \(\{+,-,\mathrm{DIV}_c\}\), not the full multiplication plus variable-division model used here. It remains a possible source of ideas, not a theorem that can be directly imported.

The reference method is the two-variable GCD path construction in Mansour's MIT thesis, Chapter 4, especially its generator sets, path lemma, and GCD witness argument:
https://bitsavers.trailing-edge.com/pdf/mit/lcs/tr/MIT-LCS-TR-0481.pdf

## 5. Next decisive experiment

Try to strengthen the generator-lift induction under the additional invariant
\[
u_{i+1}\mid u_i(u_i-1).
\]
The target is not a generic bound for arbitrary nested floors. It is a bound for the restricted generator chains that preserve this divisibility invariant, ideally replacing the high-power lift by a lower-growth transformation. If that fails, record a counterexample and stop pursuing this route.
