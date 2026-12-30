# cut-valuation-three-agent-ef1-transfer-stability-complexity.R1.H1

Standalone pure-Mathlib Lean 4 proof of `OMA.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1.H1` (Lemma 1 of Hosseini, Pathak, and Zhou, *Fair and Stable Allocations under Non-Monotone Cut Valuations*, arXiv:2511.03629 / AAAI 2026).

## Result

For any finite simple undirected graph `G = (V, E)` on `n ≥ 3` vertices with minimum degree `δ(G) ≥ 1` and any 3-agent allocation `a : Fin n → Fin 3`, `a` is simultaneously EF1 and transfer stable under the graph cut valuation `v_G` if and only if:

1. Every vertex `v` has strictly fewer than half of its neighbors in its own bundle: `2 * m(v) < |N(v)|`.
2. There exists a common lower bound `t : ℕ` on all three bundle cut values `V(i)` such that for each agent `i : Fin 3`, either `V(i) ≤ t + 1` or there exists `v` with `a(v) = i` and `V(i) + 2 * m(v) ≤ t + |N(v)|`.

## Proof Outline

- **Marginal cut identities** (`cutVal_erase`, `cutVal_insert`): Removing `v ∈ S` satisfies `v_G(S \ {v}) + |N(v)| = v_G(S) + 2 * |N(v) ∩ S|`, and inserting `v ∉ S` satisfies `v_G(S ∪ {v}) + 2 * |N(v) ∩ S| = v_G(S) + |N(v)|`.
- **Transfer stability equivalence** (`isTS_iff`): Because there are 3 agents and `|N(v)| ≥ 1`, any vertex with `2 * m(v) ≥ |N(v)|` has one of the other two agents `j ≠ a(v)` satisfying `4 * m_j(v) ≤ |N(v)|`, hence `2 * m_j(v) < |N(v)|`, yielding a strictly improving transfer.
- **EF1 equivalence**: Taking `t = min(V(0), V(1), V(2))` gives the forward direction directly; conversely, when `V(i) < V(j) ≤ t + 1` we have `V(i) = t` and `V(j) = t + 1 > 0`, so `bundle a j` is nonempty and every `v ∈ bundle a j` satisfies `2 * m(v) + 1 ≤ |N(v)|`, giving `v_G(A_j \ {v}) ≤ t = V(i)`.

## Verification

- Lean 4.33.1 + Mathlib, `-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Passes upstream `tools/lint.py --code` and full catalog lint.

## Credits

- Problem statement: `@seionwon` ([statements/cut-valuation-three-agent-ef1-transfer-stability-complexity.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/cut-valuation-three-agent-ef1-transfer-stability-complexity.lean))
- Reduction `R1`: `@iKzN` ([reductions/cut-valuation-three-agent-ef1-transfer-stability-complexity.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/cut-valuation-three-agent-ef1-transfer-stability-complexity.R1.lean))
- Source paper: Hadi Hosseini, Shraddha Pathak, and Yu Zhou, arXiv:2511.03629 / AAAI 2026.
