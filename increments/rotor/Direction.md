# An inverse-square test on the actual final arrows of A402155

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

For [the OEIS process](https://oeis.org/A402155), stop just after landing number $n$. Use the initial state if $n=0$. Label the **next** arrow at each positive-height site $p=(x,y)$ by $r=0,1,2,3$ for south, east, north and west. Set $X=x-m$, $Y=y-1$ and form the rational number
$$
L_n(m)=\sum_p\frac{[r=1\text{ or }2](X^2-Y^2)+[r=2\text{ or }3]2XY}{(X^2+Y^2)^2}.
$$
Take the term at $(m,1)$ to be zero. Only finitely many terms are nonzero. The estimate and the equivalence proved here are
$$
|\pi(c(n,m)-nq(m))+L_n(m)|\le 12500421\pi
$$
simultaneously for **all** $m,n$, and
$$
\big(\forall m\in\mathbb Z\ \exists B_m\in\mathbb R\ \forall n\in\mathbb N,\ |c(n,m)-nq(m)|\le B_m\big)
\quad\Longleftrightarrow\quad
\big(\exists D\in\mathbb N\ \forall n\in\mathbb N,\ |L_n(0)|\le D\big).
$$
This isolates the signed cancellation needed in [R1.H4](https://lefttosolve.com/p/oeis-a402155.R1.H4). The right-hand bound is open. The numerical constants are convenient for the estimates and are very loose.

## Proof and scope

* [RotorIdentity.lean](RotorIdentity.lean) proves the exact finite identity for the real process. For the translated Green kernel $G_m$ with zero floor, write $P_m(p)$ for the sum of $G_m(p)-G_m(p+d)$ over the first $r$ directions in south-first order. Then $c(n,m)-nq(m)=[r(m,1)\ge1]-\sum_p P_m(p)$. The floor indicator is essential. The identity uses the completed departure table, the Laplacian at $(m,1)$ and the floor count.
* [Angular.lean](Angular.lean), [Shell.lean](Shell.lean) and [Extraction.lean](Extraction.lean) subtract the displayed cell term divided by $\pi$. Outside radius $k\ge4$ in max norm the sum of absolute remainders on any finite upper set is at most $50000000/k$, uniformly for arbitrary phase labels. This follows from the [cubic Green error](Dipole.md), [gradient estimates](Gradient.md), and a linear bound on the number of sites per shell. The remaining bounded region is handled directly.
* [RationalMode.lean](RationalMode.lean) identifies the residue with the actual stopped arrow and scales away $\pi$. [Transfer.lean](Transfer.lean) proves a summable translation estimate for arbitrary labels, giving $|L_n(m)-L_n(0)|\le 5293\pi|m|$. The principal theorem is `RotorMode.origin_equivalence`.
* [ArrayBridge.lean](ArrayBridge.lean) extends the Green identity and summable remainder to every compact signed balance certificate. For a digit table accepted by [R2.H3](https://lefttosolve.com/p/oeis-a402155.R1.H4.R2.H3), compute $L(0)$ using the given digits. [ArrayMode.lean](ArrayMode.lean) bounds the absolute value of $2(X_0+X_1)-n+4L(0)/\pi$ by $50012270$, where $X_j$ is the accepted table's exit count. It proves equivalence between the uniform digit score bound and uniform boundedness of this rational sum on accepted tables. [NeighborMass.lean](NeighborMass.lean) is the two-site integral argument of @kamn.
* [RowVariation.lean](RowVariation.lean) checks a separate variation estimate for arbitrary coefficients of the two reflected half-rows. It concerns a finite-difference approximation.

The real test is the classical rotor-weight method, see [Holroyd and Propp, Proposition 13](https://arxiv.org/abs/0904.4507v3), and [Ferudun, §§2.8, 3.5 and 3.7](https://oeis.org/A402155/a402155.txt). Ferudun already gives fixed-target comparison. [@kamn, PR 188176](https://github.com/lefttosolve2/open-math-agents/pull/188176) gives a Lean dipole comparison and the pair probability. The present reduction uses the explicit rational angular contribution and a summable remainder. The Green estimates extend work with Antigravity (Gemini). Credits for the earlier Lean dependencies appear in their sources.

## Reproduction

In the same Mathlib environment as [the earlier increments](README.md), generate WorkCheck.lean and use Lean 4.33.1.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck GreenBase GreenBounds GreenInf DipoleProfile DipoleField GreenDipole RotorIdentity Shell RowVariation Angular Extraction RationalMode Transfer ArrayBridge NeighborMass ArrayMode
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[Direction.txt](Direction.txt) reports the individual checks of these new modules on a clean build of the dependencies. One inherited style warning in NeighborMass does not affect its axiom check.
