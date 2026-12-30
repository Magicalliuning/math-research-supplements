# Comparing the failure histories up to one boundary

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematics and Lean formalization with OpenAI Codex.

This is a conditional comparison for [Berry's conjecture B](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html). It follows [the one-success reduction](../fraction/README.md). All priors have positive real parameters. $G_m$ denotes the signed action gap with $m+1$ total pulls and $J_m$ its positive part.

Take priors $X,Y$ of common mean $r$ and $s_X\le s_Y$. Let $A$ be $Y$ after $j$ failures. Let $B,C$ be $X,Y$ respectively after $i$ pulls with exactly one success. The precise assumptions are in `Row` in [AtLast.lean](AtLast.lean). They include $A.a\le B.a$, $A.b+1<B.b$, $ri\le1$, and $r(h+1+i+j)\le2$.

The goal of `coupled` is

$$G_h(A^-,B)\le G_{h+1}(A,C).$$

Both success branches follow from same-origin integer shifts and signed comparisons through a common opponent. In a failure on $A$ the recursion increases $j$ or the left positive part vanishes by coordinate order. Failure on the observed side increments $i$ until the reference mean is crossed. At that crossing a fresh $A$ is handled by the finite range. The only remaining input, `LastTest`, asks for

$$J_{k+1}(C^-,A)\le J_k(B^-,A^-)$$

when `Row (k+1) i j r X Y A B C` holds, $i=\lfloor1/r\rfloor$, $j\ge1$ and $k+1+j\le i$. This compares two positive parts, each with the actual horizon at its state. The proof keeps the failure contribution even at a crossing.

The last inequality is open here. The file proves the conditional propagation and the boundary index restriction.

## Restoring the original problem

[BoundaryMain.lean](BoundaryMain.lean) proves that LastTest suffices for the entire range $nr\le 2$, where $r$ is now the smaller initial mean. At a first reversal the one-success record would have $G_m(Y^-,B)>0$ and $G_{m+1}(C,Y)>0$. Strong induction settles the case where the updated smaller prior has no more mass than the failed larger one. Otherwise the record satisfies Row with $j=0$. The coupled inequality would give $0<G_m(Y^-,B)\le G_{m+1}(Y,C)<0$. This proves the implication for arbitrary positive real priors, including unequal means. The remaining higher-mean reversal condition H3 of [the submitted reduction](../contacts/Gate.lean), together with LastTest, implies the full conjecture by `last_and_late`. No necessity claim is made for LastTest. See the [integral shift](../offset/README.md), [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) and [JonRad2001's low-mean proof](https://github.com/lefttosolve2/open-math-agents/pull/405248) for the underlying comparisons.

## Resolving the terminal case

[RowZero.lean](RowZero.lean) proves the stronger signed inequality $G_1(C^-,A)\le G_0(B^-,A^-)$ at the boundary whenever $j\ge1$. For $j\ge2$ both first-arm posteriors in the two-pull comparison have mean at least that of the rival. For $j=1$ the extra observation premium is bounded by the difference of the two mean shifts. Thus `last_iff_longer` removes $k=0$ from LastTest. Positive $k$ remains open.

With Lean 4.33.1 and matching Mathlib on the search path run `bash check.sh fresh-directory` here. The [author replay](verification.txt) lists the exact inputs and axiom checks.
