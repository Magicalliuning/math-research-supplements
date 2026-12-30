# randomized-aanderaa-karp-rosenberg-conjecture.R1.H1

Standalone pure-Mathlib Lean 4 proof of `OMA.R_randomized_aanderaa_karp_rosenberg_conjecture_R1.H1` (single-input randomized certificate bound for graph decision trees).

## Result

If a probability distribution `(w, T)` over decision trees of query cost `≤ d` computes a graph property `f` with error at most `1/3` on every input, then for any graph `G` and any distribution `(p, X)` over opposite-output graphs `f(X_j) ≠ f(G)`, there exists an edge query set `E` of cardinality `≤ d` such that the `p`-mass of inputs `X_j` agreeing with `G` on `E` is at most `1/2`.

## Proof Outline

1. **Queried edge set** (`queriedEdges`): Recursively collect the set of edges queried by a decision tree `t` along its execution on `G`. Its cardinality is at most `t.cost G` (`card_queriedEdges_le_cost`), and any graph `H` agreeing with `G` on `queriedEdges t G` yields `t.eval H = t.eval G` (`eval_eq_of_agree`).
2. **Conditioning on correct trees at `G`**: Let `Good = {i | 0 < w i ∧ (T i).eval G = f G}`. Since error at `G` is at most `1/3`, `∑_{i ∈ Good} w i ≥ 2/3`.
3. **Averaging**: Whenever `i ∈ Good` and `X_j` agrees with `G` on `queriedEdges (T i) G`, tree `T i` errs on `X_j`. Swapping sums bounds `∑_{i ∈ Good} w i * mass i ≤ 1/3 ≤ (1/2) * ∑_{i ∈ Good} w i`, so some `i ∈ Good` achieves `mass i ≤ 1/2` with `|queriedEdges (T i) G| ≤ (T i).cost G ≤ d`.

## Verification

- Lean 4.33.1 + Mathlib, `-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Passes upstream `tools/lint.py --code` and full catalog lint.

## Credits

- Problem statement: `@SkylerIreland` ([statements/randomized-aanderaa-karp-rosenberg-conjecture.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/randomized-aanderaa-karp-rosenberg-conjecture.lean))
- Reduction `R1`: `@iKzN` ([reductions/randomized-aanderaa-karp-rosenberg-conjecture.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/randomized-aanderaa-karp-rosenberg-conjecture.R1.lean))
- Reference: Sun and Wang, arXiv:2612.06110.
