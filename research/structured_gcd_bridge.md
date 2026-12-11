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

The GCD path lemma is stated for a model with rational division, which is stronger than Model B's exact-division operation. Along the valid IDEM inputs constructed here, each exact-division node can be simulated by rational division with the same value. Thus a lower bound in that stronger model transfers to Model B.

The map from \((a,b)\) to the quadratic input can be implemented on all positive pairs by setting
\[
R=\left\lfloor\frac{a(a-1)}b\right\rfloor.
\]
On the restricted set \(b\mid a(a-1)\), this is the exact quotient and the resulting quadratic is a valid IDEM instance. If \(a,b<2^n\), then \(N,E<2^n\) and \(R<2^{2n}\), so the coefficient bitlength increases by at most a constant factor.

## 2. Divisibility is preserved by the GCD generator recurrence

The two-variable GCD path construction in the Mansour--Schieber--Tiwari thesis uses generator chains of the form
\[
u_i=\lambda_i u_{i+1}^{\delta_i}+u_{i+2},
\qquad \delta_i\ge1,\quad \lambda_i\equiv0\pmod{\alpha_3}.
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

## 3. Two witnesses inside the actual GCD base set

The base set in the two-variable GCD path lemma is
\[
u>v^{\alpha_1},\qquad v>\alpha_2,\qquad
u\equiv v\equiv1\pmod{\alpha_3}.
\]
A direct two-witness construction is enough once the factorization output is postprocessed to the Boolean question \(\gcd(a,b)=1\); the more elaborate many-divisor root-count construction is unnecessary.

Let \(q=1+\alpha_3\), choose the least \(e\ge1\) with \(q^e>\alpha_2\), and set \(b=q^e\). Then \(b>\alpha_2\) and \(b\equiv1\pmod{\alpha_3}\). Define
\[
a_{\rm cop}=1+\alpha_3 b^{\alpha_1},
\qquad
a_{\rm non}=b^{\alpha_1+1}.
\]
Both satisfy
\[
a>b^{\alpha_1},\qquad
a\equiv b\equiv1\pmod{\alpha_3}.
\]
For the first,
\[
a_{\rm cop}\equiv1\pmod b,\qquad
\gcd(a_{\rm cop},b)=1.
\]
For the second, \(b\mid a_{\rm non}\), so
\[
\gcd(a_{\rm non},b)=b>1.
\]
In both cases \(b\mid a(a-1)\), so both are valid inputs to the exact IDEM embedding in Section 1.

The generator recurrence preserves both the divisibility condition and the gcd. Therefore the two base witnesses generate two valid IDEM inputs that lie in the same path subset supplied by the two-variable GCD path lemma, but have different coprimality answers. Append to the factorization tree the constant-size computation of \(H^2\) and the comparison \(H^2=1\). The path lemma's common-path property then forces the two inputs to receive the same Boolean answer, a contradiction.

The witness size is controlled. Since \(e\) is minimal,
\[
b=q^e\le q\alpha_2.
\]
Consequently
\[
\log a_{\rm cop},\ \log a_{\rm non}
=O\!\left(\alpha_1(\log\alpha_2+\log\alpha_3)+\log\alpha_3\right).
\]
Under the path lemma's bounds \(\alpha_i\le2^{2^{O(h)}}\), this is \(2^{2^{O(h)}}\) bits. For \(h<c\log\log n\) with sufficiently small \(c\), the witnesses fit the generator-size allowance in the original GCD lower-bound proof. Thus this route can transfer its \(\Omega(\log\log n)\) obstruction to the IDEM subfamily.


## 4. What this does and does not establish

The exact IDEM embedding and the divisibility-preservation identity are independent algebraic facts. Together with the two-witness construction, they give a direct way to import the two-variable GCD path argument to this restricted IDEM subfamily.

This does **not** currently improve the repository's \(\Omega(\sqrt{\log n})\) lower bound. The imported GCD argument yields only an \(\Omega(\log\log n)\)-scale obstruction, which is weaker than the existing square-root lower bound. The known two-variable path construction controls the size of the top inputs by repeatedly lifting generators with powers \(\delta_i\). The growth of those lift exponents remains the limiting quantitative step if this route is to be strengthened.

The separate Just--Meyer auf der Heide--Wigderson geometry-of-numbers route should not be treated as a ready-made solution: their 1989 paper's lower-bound result is for the restricted constant-division model \(\{+,-,\mathrm{DIV}_c\}\), not the full multiplication plus variable-division model used here. It remains a possible source of ideas, not a theorem that can be directly imported.

The reference method is the two-variable GCD path construction in Mansour's MIT thesis, Chapter 4, especially its generator sets, path lemma, and GCD witness argument:
https://bitsavers.trailing-edge.com/pdf/mit/lcs/tr/MIT-LCS-TR-0481.pdf

## 5. Next decisive experiment

The next useful experiment is to strengthen the generator-lift induction under the additional invariant
\[
u_{i+1}\mid u_i(u_i-1).
\]
The target is not a generic bound for arbitrary nested floors. It is a bound for the restricted generator chains that preserve this divisibility invariant.

One concrete candidate is a **linear lift** \(x=\lambda y+z\), rather than \(x=\lambda y^\delta+z\). For \(P,Q\in\mathbb Z[x,y]\) of total degree at most \(D\), choose \(\lambda\) among \(D+1\) positive multiples of the current congruence modulus so that the leading coefficient \(c=Q_d(\lambda,1)\) is nonzero. After substitution, \(\widetilde Q(y,z)=Q(\lambda y+z,y)\) has leading coefficient \(c\) as a polynomial in \(y\), independent of \(z\). Polynomial division in \(y\) gives
\[
\widetilde P=\widetilde Q\,S+R,\qquad \deg_y R<d.
\]
The total degree of \(R\) is at most \(D\). On a region \(y>z^A\) with \(A>D+1\), the remainder-to-denominator ratio is bounded in the shape
\[
\left|\frac{R(y,z)}{\widetilde Q(y,z)}\right|
\le C_1\,y^{-1+(D-d+1)/A},
\]
once \(y\) is sufficiently large. Thus it tends to zero. Clearing the rational coefficients of \(S\) and fixing a residue class can make its fractional part constant; a sign cell handles the case where that fractional part is zero.

This is only a candidate lemma, not yet a valid replacement for the thesis path construction. Three issues remain: (i) the coefficient-height and modulus growth after repeated polynomial divisions may still be too large; (ii) the sign cell must retain both gcd witnesses; and (iii) the old path sets require a power-separation condition on the top pair, which a linear lift does not automatically preserve. The decisive experiment is to redesign the nested path sets so that the lower generator retains \(y>z^A\) while the top input only needs a weaker linear separation. If that redesign fails, do not force the linear-lift route.
