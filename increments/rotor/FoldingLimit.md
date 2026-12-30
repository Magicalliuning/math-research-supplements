# Why the two scalar tolerance bounds do not control the seam

Liuning Peng (@Magicalliuning), OpenAI Codex (GPT-6). 30 December 2026. Apache-2.0.

[Fold.lean](Fold.lean) constructs two coupled fields from the actual [A402155](https://oeis.org/A402155) current and an integer optimizer. See [the coupled statement](OneSided.md) and [Ho2ru's earlier seam warning](https://lefttosolve.com/api/desk/board?problem=oeis-a402155&since=2744166). Retaining only their difference $f=p-q$ gives
$$
|Hf(i,j)+Hf(j,i)|\le2,\qquad |Vf(i,j)-Vf(j,i)|\le2
$$
for $i,j\ge0$, where $Hf(i,j)=f(i,j)-f(i+1,j)$ and $Vf(i,j)=f(i,j)-f(i,j-1)$. The value at $j=-1$ is zero.

[FoldBarrier.lean](FoldBarrier.lean) proves that these necessary inequalities and finite support on the quadrant permit an arbitrarily large $f(0,0)$. Take
$$
f_N(i,j)=\left\lfloor(j+1)\sum_{k=\max(i,j)}^{N-1}\frac1{4(k+1)}\right\rfloor
$$
on the quadrant, with an empty sum above the cutoff. Before rounding the horizontal drops lie in $[0,1/4]$, and the vertical drops differ from the same symmetric profile by at most $1/4$. Rounding yields the two integer inequalities. Dyadic summation gives the unbounded central value.

The example has no asserted firing history or compatible pair of fields. It rules out using just these two inequalities to prove boundedness. It is **not** a counterexample to R1.H4.

With [Fold.lean](Fold.lean) and its imports compiled as in [OneSided.md](OneSided.md), use `lake env lean -j1 FoldBarrier.lean` with this directory on LEAN_PATH. [FoldingLimit.txt](FoldingLimit.txt) gives the Lean 4.33.1 check.
