# Structured GCD bridge for IDEM factorization

Status: **Single-point embedding retained (`P+L+T`); Mansour generator-lift lower-bound transfer formally withdrawn (`W`).** Sections 2 and 3 document the exact obstructions, both machine-checked in `B05Lean/AuditClosures.lean` (`idem_gcd_coprime_iff`, `gcd_lift_direction_counterexample`) and tested in `verification/test_repair_regressions.py`.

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

## 2. The generator rotates the divisibility condition (withdrawn transfer)

Take \(u>v>0\) and \(x=\lambda u^\delta+v,\ y=u\), where \(\delta\ge1\) is an integer. Then
\[
\gcd(x,y)=\gcd(u,v),\qquad
x(x-1)\equiv v(v-1)\pmod u.
\]
The base promise \(v\mid u(u-1)\) does **not** imply the rotated promise \(u\mid v(v-1)\). Whenever \(u>v^2\) and \(v>1\), the rotated divisibility fails automatically. Explicit counterexample (formalized in Lean as `B05Lean.gcd_lift_direction_counterexample`):
\[
(9,2)\longmapsto(83,9),\qquad 2\mid 9\cdot 8,\qquad \gcd(83,9)=\gcd(9,2)=1,\qquad 83\cdot 82\equiv 2\pmod 9.
\]
The same obstruction holds for linear lifts (\(\delta=1\)). The earlier regression in `verification/test_repair_regressions.py` accidentally used Python bitwise OR `|` instead of divisibility, masking 60/60 failures across the tested parameter grid; that assertion has been repaired. Consequently, the Mansour two-variable GCD path lemma cannot be transferred to the IDEM promise domain via this generator recurrence.

## 3. Coprimality on the promised domain costs $O(1)$ Model B steps

Under the IDEM promise \(b\mid a(a-1)\) with \(a\ge1\) (formalized in Lean as `B05Lean.idem_gcd_coprime_iff`):
\[
\gcd(a,b)=1 \iff b\mid(a-1) \iff a-1 = b\left\lfloor\frac{a-1}{b}\right\rfloor.
\]
Forward direction: \(\gcd(a,b)=1\) cancels \(a\) from \(b\mid a(a-1)\), leaving \(b\mid(a-1)\). Reverse direction: any common divisor of \(a\) and \(b\) divides \(a-(a-1)=1\). Thus coprimality on the promised IDEM domain is decidable in $O(1)$ Model B steps, ruling out any transfer of general coprimality lower bounds via postprocessing to $H^2=1$.

## 4. Replacement: Direct $\IDEM_n$ Full-Output Lower Bound

Instead of transferring GCD coprimality, Theorem~\ref{thm:idem-direct-lb} in `paper/main.tex` establishes a direct full-output lower bound $\log_2 n\le C(T+1)2^r$ on $\IDEM_n$ using unimodular lower/upper shears, weighted $\Rring$-block pseudo-division, and column-scaling grid contradiction (with algebraic core formalized in `B05Lean/AuditClosures.lean`). This yields $T=\Omega_r(\log n)$ for bounded divisor-side depth $r$ and an unconditional $T=\Omega(\log\log n)$ on $\IDEM_n$ without restricting $r$. Unrestricted $\Omega(\log n)$ remains open.
