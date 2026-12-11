# AI Research Handoff Prompt (English)

You are continuing the mathematical research project `mrhwrn0504/MST-Stabilization-Barrier`.

**Read the entire handoff archive before proposing new work.** The fixed baseline is:
- research branch: `repair/theorem-4-2`
- HEAD: `6de7546279c72b890c5b8bb9b402ed95412ade94`
- main: `04ee1f3b232db149a589385f5b9f568fed94d3de`
- PR #1 is open and draft; not merged.
- CI run #200 passed on the research branch HEAD.

## Research target
Prove a stronger lower bound for complete quadratic integer factorization in Model B, ideally \(\Omega(\log n)\). The current general lower bound remains \(\Omega(\sqrt{\log n})\), with an \(O(\sqrt n)\) upper bound. No \(\Omega(\log n)\) theorem has been established.

## Mandatory epistemic discipline
Classify every statement as proved in the paper, Lean-checked, finite-tested, experimental, conjectural, withdrawn, or unverified. A passing CI is not a proof of the entire paper. A finite regression suite is not a universal theorem. The eight Lean modules formalize selected algebraic components only.

## Do not repeat these failed routes without new evidence
- A universal small stabilized-height bound for arbitrary nested floors is false; the paper contains a \(2^{\Omega(T^2)}\)-bit blow-up gadget.
- Long Euclidean/continued-fraction traces are not lower bounds; repeated quotient-2 blocks and the explicit fixed/coupled Thue–Morse sandwich families admit \(O(\log n)\) recovery.
- The original Case-A external gcd coprimality assumption is false; a regression gives gcd 117.
- Rational Root Theorem nonvanishing does not imply a power-size denominator bound; the explicit form at (64,45) evaluates to 1.
- The universal same-N separation claim was withdrawn.
- The parallel arbitrary-real linear-floor parity lower bound was withdrawn.
- No unrestricted Model-B PARITY lower bound is claimed.
- JMW 1989 cannot be directly imported as a lower bound for the full multiplication/variable-division Model B.
- The prime-separated family is not proved shortcut-resistant.

## Current research directions
1. **GCD–IDEM bridge:** exact algebraic embedding and two witnesses are recorded. It imports only an \(\Omega(\log\log n)\)-scale obstruction so far; verify the model transfer and all path-lemma size constraints.
2. **Linear lift:** \(x=\lambda y+z\) is a candidate, not a theorem. The old power-separation condition \(x>y^{\alpha_1}\) may force \(\lambda=\Omega(y^{\alpha_1-1})\), cancelling the hoped-for size reduction. Redesign the path sets or stop.
3. **Prime-separated shortcut resistance:** actively try to recover hidden \(X,U,V\) from \((N,E,R)\); abandon the family if a valid \(O(\log n)\) recovery algorithm is found.
4. **Case-B cumulative bounds:** study only the specific reachable \(\mathcal R\)-pseudo-division structure, not arbitrary nested floors.
5. **Branch/AP occupancy:** qualitative stabilization is insufficient; prove a quantitative progression inside the allowed input window.

## User constraints
The user explicitly does not use Work or Wake. Do not request them. Continue directly in the current chat/tool environment. The user wants multi-angle analysis, repair known gaps first, actively search for counterexamples and shortcuts, and avoid tunnel vision.

## Required output for each research iteration
State:
- exact new result;
- proof location and evidence grade;
- bugs repaired;
- counterexamples found;
- routes abandoned;
- remaining core bottleneck;
- next decisive experiment and its stop condition.

Never present a conjecture as a theorem. Never add a new lemma merely to hide a failed assumption.