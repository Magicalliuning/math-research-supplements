# A weighted triangular layer and a padded lattice hull

Liuning Peng · Lean 4.33.1

These two lemmas support separate reductions of [Wang's Open Problem 5](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14). Neither asserts that all convex bodies are completely mixable.

## A common law on an auxiliary triangle

Take an integer $m\ge2$ and lengths $a,b>0$. Let $U$ be the sum of two specified coordinates of a point uniform on the standard simplex with $m+1$ coordinates. Conditionally on $U=u$, choose $T$ uniformly on $[-au,bu]$.

[SpindleLaw](SpindleLaw.lean) proves that $U$ has the beta law with parameters $(2,m-1)$. More importantly the pair $(U,T)$ admits a weighted coupling whenever the weights are nonnegative with positive sum $W$ and maximum at most $W/(m+1)$. The weighted sum of the pairs is almost surely

$$W\left(\frac{2}{m+1},\frac{b-a}{m+1}\right).$$

The marginal density of $T$ on $[-a,b]$ is

$$\frac m{a+b}\min(1+t/a,1-t/b)^{m-1}.$$

The joint support also gives $1-U\le \min(1+T/a,1-T/b)$. Retaining $U$ controls the total radius when gluing scaled sections to the height law. See the [weighted coupling definition](../src/Weighted.lean) and [section extension lemma](../src/Minorant.lean).

The starting point was the author's [earlier treatment of hidden heights](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/HIDDEN_HEIGHT.md). [Grunspan](https://zenodo.org/records/25603870) treats a related polynomial mixability problem for beta laws. Only the statements in the Lean files are asserted here.

## A volume allowance for rounding

Let $A$ be a nonempty finite subset of $\mathbb Z^d$, $d\ge1$. Then

$$|\operatorname{conv}(A)+[-1/2,1]^d|\ \ge\ |A|+1/2,$$

where the left-hand side is volume and the right-hand side uses cardinality. A half-cell at a site minimizing a coordinate is disjoint from the ordinary unit cells at all sites.

Also assume that every pair in $A$ has a midpoint that can be rounded coordinatewise to another site in $A$, with error at most $1/2$. For any $x$ in that padded hull, $v\in\mathbb R^d$ and $\delta\in[-1/2,0]^d$, the difference of coordinatewise floors

$$\lfloor v+x+\delta\rfloor-\lfloor v\rfloor$$

lies within $1+\lceil\log_2(d+1)\rceil$ of $A$ in the maximum norm. See [PaddedHull](PaddedHull.lean) and the [earlier hull bound](../src/LogRoundedHull.lean).

## Verification

The proof development used OpenAI Codex and Google Antigravity. Codex repaired the interval integral identities, prepared the lattice argument and performed the dependency and axiom checks. The replay also covers the [previously released bounds and symmetric families](../../2026-12-30/convex), including the sufficient counts $179$ in dimension three and $2013$ in dimension five. These are sufficient bounds only.

Use [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. Put the absolute paths of the compiled libraries in `LEAN_PATH` and run `bash replay.sh` here. The script checks [hashes](SHA256SUMS), recompiles every [listed source](modules.txt) in an empty output directory and compares the [transitive axiom reports](AuditLayers.lean) with [expected output](axioms.txt).

Clean replay on 2026-12-30 rebuilt 102 modules, including the audit. All 47 printed dependency lists contained exactly `propext`, `Classical.choice` and `Quot.sound`. The new sources in this release are SpindleLaw and PaddedHull. For related work with a different geometric hypothesis see the author's [separate pentagon development](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/27ab4056d0f7fe202fd6ac5ef83bf731f3c2967b/increments/pent).
