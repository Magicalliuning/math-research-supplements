# A minimum-energy axis in the two-ququint purity problem

Liuning Peng (@Magicalliuning), 29 December 2026. Developed with OpenAI Codex (GPT-6).

[The original conjecture, Eq. (59)](https://arxiv.org/html/2607.07197v1#S4.E59) predicts a lower bound of $49/625$ on the stabilizer purity of a unit vector on $(\mathbb Z/5)^2$. The global lower bound remains open.

## The reduction

[Reduction.lean](Reduction.lean) proves that three precise statements together imply [R2.H2](https://lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy.R2.H2). Numbering H1–H3 here is local to this new reduction. H1 supplies two centered Parseval identities. H2 realizes a symmetric shear and Fourier transform on the Weyl labels by a normalized state. H3 is the remaining analytic bound in a restricted region.

Write $W(u,v)=(|\langle W_{u,v}\rangle|^2-1/26)^2$, $T=\sum_{(u,v)\ne(0,0)}W(u,v)$ and $A=\sum_{v\ne0}W(0,v)$. In the notation of [the parent reduction by @TheBeems](https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/reductions/two-ququint-maximal-stabilizer-entropy.R2.lean), H1 reads

$$T=12/325+25(E+V-D),\qquad A=25\left[\tfrac{25}{24}(c-1/13)^2+V/2\right].$$

The basis selection in [note #3308705](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=3308699) by @MichaelWhittington-6 minimizes the collision probability. Here we minimize the entire axis energy $A$ at fixed $T$ among realizable tables with entries from the starting table. Finitely many scores suffice. The minimizer passes both tests in H3, obtained from one and two applications of H2 with arbitrary symmetric maps.

For each $a,b\in\mathbb F_5$ take $Q(x,y)=(ax+by,bx+2ay)$. At fixed $(x,y)\ne0$ this permutes the 25 outputs as $(a,b)$ varies, since $x^2-2y^2\ne0$. The 25 graphs and the vertical axis therefore partition the 624 nonzero labels. Their sum gives $26A\le T$. Any strict violation transfers to a state satisfying both graph tests and

$$\frac{25}{24}(c-1/13)^2+\frac V2<\frac6{105625}.$$

This forces $113/1625<c<137/1625$ and $V<12/105625$. A putative Weyl-flat state still passes the tests.

## Replay

Use Lean 4.33.1 with matching Mathlib. From a clean copy of this directory run `bash replay.sh` in an environment with `lean` and Mathlib on the search path. The two OMA source files are definitions extracted from [the upstream statement and reduction](https://github.com/lefttosolve2/open-math-agents/tree/ae10297b4f33b0e2308baa3efc14261969772ac6), credited to @cgaray and @TheBeems. The problem declaration and parent proof were removed. The audit prints the axioms of the conditional theorem.
