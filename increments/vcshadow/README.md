# Actual shadows of antichains of bounded VC dimension

Liuning Peng · 29 December 2026 · AI-assisted research and Lean formalization with OpenAI Codex.

We study [Zhao and Ge, Conjecture 4.1](https://arxiv.org/pdf/2611.24505#page=7). Write $r=d+1$, let $Q$ contain the union of the family, and let $H_j$ denote its actual shadow of order $j$. The family is a nonempty antichain of VC dimension at most $d$ and minimum size at least $r$, with $d\ge1$. Equality in the question allows the complete layer on a proper subset of the ambient ground set. The full question remains open here.

## A necessary condition for a row dependence

Assume $|Q|>2r$ and each member has size $r$ or at least $|Q|-r$. This rank condition is automatic for $|Q|=2d+3$. The following result strengthens the [previous no-opposite-pair criterion](../../partial-results-20261228/shadows/ShadowEndRanks.lean).

If the rational incidence rows on $H_d$ are dependent, **one and the same subfamily** $G$ must satisfy all three conditions below.

1. Some $r$-member and its complement in $Q$ both belong to $G$.
2. The $r$-shadow of $G$ shatters **every** $r$-member of $G$.
3. Every $d$-face of $G$ belongs to at least two members of $G$.

Take $G$ to be the support of a nonzero relation. The previous criterion gives the first condition. For the second, spread each weight $u_B$ evenly over the $r$-sets in $B$, giving each $u_B/(|B|-d)$. This preserves the vanishing moments of order $d$ and makes all lower moments vanish as well. By incomparability each original $r$-member keeps its nonzero coefficient. Inclusion-exclusion gives a nonzero signed mass at every trace on it. The third condition follows from the original equations.

Consequently full row rank, hence $|F|\le |H_d|$, holds if the $r$-shadow fails to shatter the smaller member of each opposite pair. For example two disjoint complementary members of sizes $r,r+1$ with $r\ge2$ satisfy this test. The criterion also permits peeling members using conditions 2 and 3 before checking condition 1. Existence of such a subfamily by itself would establish neither dependence nor a counterexample.

See [TraceCore](TraceCore.lean) and [ActiveRanks](ActiveRanks.lean), especially `VCShadow.dependence_collision`, `traceSafe_injective` and `short_traceSafe_bound`. The distinction between the rank strengthening and the cardinality problem is discussed in [Bai, §19](https://zenodo.org/records/25558364). The previously published formalization [here](../../partial-results-20261228/shadows) supplies the definitions and the disjointness argument.

## Checks

Run `python3 replay.py` here with Lean 4.33.1 on PATH and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. The script builds the local import closure in a fresh directory. The author-side build from source and the printed axiom checks use only `propext`, `Classical.choice` and `Quot.sound` for the named results. No independent review or platform acceptance is claimed.
