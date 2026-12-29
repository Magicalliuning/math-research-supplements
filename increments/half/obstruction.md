# Simultaneous near-half precision, low binary digits, and fault tolerance without hitting half

Liuning Peng (Magicalliuning), with OpenAI Codex assistance (`DenseLoss`, `RowOrder`, `DenseNear`) and Antigravity/Gemini assistance (`DenseFamily`, `DenseObstruction`). Research increment 31, 29 December 2026 (UTC+8).

This tests the strength of the necessary conditions established in [robust.md](robust.md), [sublists.md](sublists.md), and [faults.md](faults.md) for [Weiss's problem](https://mathoverflow.net/questions/516850). **The exact unbounded-order conjecture remains open.**

## What is proved

For every choice of binary-precision parameter `p`, independent-set size `j`, degree floor `d`, edge-failure budget `t`, sublist-ratio denominator `q ≥ 1`, and deletion tolerance `ε > 0`, there exist `m ≥ 16`, a connected simple core `Hcore`, `j` pairwise distinct neighborhoods `L` in `Hcore` (each of size `> d`), the attached graph `H = Stars.attach Hcore L`, and its `j`-element independent tip set `I` such that **all** of the following hold simultaneously:

1. **Order, degree, and global edge-connectivity**: `j < order(H)`, `d < H.degree v` for every `v ∈ I`, and `H \ D` remains connected for every edge set `D` with `|D| ≤ t`.
2. **All fault-tolerance conditions of [faults.md](faults.md)**:
   - `Good H d j I` (independent `j`-set with all degrees `> d`),
   - `Joined H I` (connected core `H − I`),
   - `Protected H I t` (any two neighbors of any `v ∈ I` remain joined in `(H − D) − I` for every `|D| ≤ t`),
   - `Invariant H I t` (for every `|D| ≤ t` and every `J ⊆ I`, `H − D` is connected iff `(H − D) − J` is connected),
   - `pr H (Dom.changes I) < ε` (in fact `≤ 2^(−m) < ε`).
3. **All sublist proximity and low binary-digit conditions simultaneously**: for **every** sublist `W = L ∘ f` (`f : Fin j' ↪ Fin j`, including the empty sublist `Hcore` and the full graph `H`), writing `HW = Stars.attach Hcore W`:
   - `d < HW.minDegree`,
   - `|rel(HW) − 1/2| ≤ 2^(−m)` with `2^(−m) < 1/(2q)`, hence `q |2 score(Hcore, freq W) − stateCount(Hcore, W)| < stateCount(Hcore, W)`,
   - `2^(p+2) ∣ 2 score(Hcore, freq W)` and `2^(p+2) ∣ stateCount(Hcore, W)` (so the lowest `p+2` binary bits agree with exact half),
   - `2 score(Hcore, freq W) ≠ stateCount(Hcore, W)` and `¬IsHalfConnected HW`.

The stronger parametric theorem `simultaneous_family` works for any target reliability `y ∈ (1/3, 1]`. It chooses `m`, the tripartite core `K_{8m,8m,8m}`, the tuning fan list `T`, and the `j` pairwise distinct unit-marker neighborhoods `V` (each of size `8m + 1` and weight `≡ 1 mod 2^(p+1)`) **before** seeing `z : ℕ`. Then for every `z : ℕ` it supplies a fixed-degree test-avoiding fan list `U` (degree `8m`) such that every sublist `HW` lies in `[y − 2^(−m), y + 2^(−m))`, satisfies `connectingCount HW ≡ 2z [MOD 2^(p+1)]`, and strictly fails exact half. `misses_all_conditions` specializes to `y = 1/2`, `z = 0`, and transports the `fault_iff` properties across the associativity isomorphism `assocEquiv` onto `H = Stars.attach Hcore L`.

## Construction and proof outline

- [DenseLoss.lean](DenseLoss.lean): uniform error bound `error_bound` controlling the test vertices, adjustable vertices, and core disconnection risk by `2^(−m)`, plus minimum-degree lower bounds for `batch` and `stack`.
- [RowOrder.lean](RowOrder.lean): commutativity of fan ordering (`exact_reorder`), existence of unit markers `W ≡ 1 mod 2^(k+1)`, and preservation of both `¬IsHalfConnected` and the residue mod `2^(k+1)` when appending unit markers (`preserve`).
- [DenseNear.lean](DenseNear.lean): real-interval tuning via `choose_tune`, then choosing `U` via `regular_words` to hit every prescribed even residue `2z mod 2^(k+1)` without shifting the interval (`select_data`).
- [DenseFamily.lean](DenseFamily.lean): deletion-change probability bound `changes_bound` (`≤ 2^(−m)`), edge-deletion robustness of the tripartite core `K_{b,b,b}` (`core_protected`, `core_joined`, `core_invariant`, `global_edge_connected`), and `j` pairwise distinct unit markers of size `8m + 1` (`distinct_markers`).
- [DenseObstruction.lean](DenseObstruction.lean): associativity isomorphism `assoc_attach` identifying `host (stack A V)` with `Stars.attach (host A) (liftFan r' V)`, parameter selection `choose_param`, `simultaneous_family`, and `misses_all_conditions`.

## Interpretation and caveat

Every approximate sublist inequality, bounded edge-failure protection condition, deletion-stability condition, high minimum-degree condition, global `(t+1)`-edge-connectivity condition, and congruence modulo `2^(p+2)` proved in the earlier reductions can hold **simultaneously** on non-half graphs. Thus none of those conditions alone can yield a global order upper bound without genuinely using the exact equality `2 C(H) = 2^|E(H)|`. Note that the constructed tuning list `T` has size `r ≤ 2 · 2^s + 2m` (with `s = max 2 (max (d+1) (t+1))`), so the construction produces exponentially large graphs in `s` and does not construct an exact half-connected graph.

## Verification

Author-side Lean 4.33.1 check on `DenseLoss`, `RowOrder`, `DenseNear`, `DenseFamily`, and `DenseObstruction` passed with zero errors, zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]`; see [obstruction-verification.txt](obstruction-verification.txt) and [replay.sh](replay.sh). No independent review or upstream merge is claimed.
