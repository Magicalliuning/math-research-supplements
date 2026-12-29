# Equal-size integer blocks for all `m ≤ 4` (unrestricted `n, K, c`)

Liuning Peng with Antigravity, 30 December 2026.

[SmallBlocks.blocks_le_four](FourBlocks.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) **unconditionally for all `m ≤ 4`** (including [SmallBlocks.blocks_four](FourBlocks.lean) for `m = 4`), for all integers `n ≥ 2`, `K ≥ 1`, `c ≥ K`, and arbitrary nonincreasing count vectors `y_0 ≥ ⋯ ≥ y_K ≥ 0` with `∑ y_v = nm` and `∑ v y_v = cm`. There is **no** restriction on `c/n` or `K/n`. The unrestricted problem for `m ≥ 5` remains open here.

Together with the earlier proved ranges (`c ≤ 2n + floor(n/19)` in [shift.md](shift.md), `2K ≤ n ∧ c ≤ 3n` in [full-three.md](full-three.md), and `2K ≤ n ∧ c ≤ 4n ∧ K ≤ 11` / `K ≤ 8 ∧ 2K ≤ n` in [shift-two.md](shift-two.md)), every admissible instance is now settled whenever `m ≤ 4`, `c ≤ 2n + floor(n/19)`, `2K ≤ n ∧ c ≤ 3n`, or `2K ≤ n ∧ c ≤ 4n ∧ K ≤ 11`.

## Proof by minimal-energy unraveling (`E(B) = ∑ (B i).sum ^ 2`)

Minimize `E(B) = ∑_{i=0}^3 (B i).sum ^ 2` among all equal-size (`n`) partitions of `Y = countMultiset K y`, passing to the effective support `K' = max(Y) ≤ K ≤ c`:

* **Eliminating all gaps `≥ 2`**: Applying `no_gap_step` (from [ThreeBlocks.lean](ThreeBlocks.lean)) across the three sorted cuts `B_0 | B_1+B_2+B_3`, `B_0+B_1 | B_2+B_3`, and `B_0+B_1+B_2 | B_3` forces `B_{i+1}.sum ≤ B_i.sum + 1` for `i = 0, 1, 2`. Together with `∑ B_i.sum = 4c`, every energy minimizer has sorted sums either `(c, c, c, c)` or `(c − 1, c, c, c + 1)`.
* **Case 1 (bridging middle block: some `M_1` bridges both `S → M_1` via `u ↔ u + 1` and `M_1 → A` via `u + 1 ↔ u + 2`)**:
  * **Subcase A (`u + 1 ∈ M_2`)**: Stripping `(u, u + 1, u + 1, u + 2)` leaves four equal-size, equal-sum remainders `(S_0, M_{10}, M_{20}, A_0)`. Global energy minimality yields `S_4`-symmetry across the four remainders, forbidding all cross-block adjacencies `v ↔ v + 1`; `Y.count (u + 1) = 2` and monotonicity force a remainder strictly inside `[0, u]`, contradicting `c ≥ K'`.
  * **Subcase B (`u + 1 ∉ M_2`)**: Here `Y.count (u + 1) = 1`, so `Y.count w ≤ 1` for all `w ≥ u + 1`. Global minimality yields `S_3`-symmetry on `(S_0, M_{10}, A_0)` together with 2-for-2 swaps `{u, y + 1} ↔ {u + 2, y}` against `M_2`, which exhaustively eliminate every `(In(M_2), Out(M_2))` configuration via downward/upward closure and monotonicity of `Y.count 0`.
* **Case 2 (disjoint bridging middle blocks `M_1, M_2`)**: One-step and two-step energy-preserving swaps reduce either back to Case 1 or to a unique 4-chain `(u, u + 1, u + 2, u + 3)` across `(S, M_1, M_2, A)`. Stripping the chain leaves mutually non-adjacent remainders `M_{20}, A_0` that are downward closed on `[0, u]` and `[u + 4, K']`, forcing `c < u + 3 ≤ K'`, contradicting `K' ≤ c`.

## Verification

A clean isolated replay from scratch with Lean `4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib using `-DwarningAsError=true` produced [3 source hashes and 2 axiom checks](four-blocks-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero custom axioms, zero warnings). All proofs use pure integer arithmetic with no finite enumeration or external certificates.

In a fresh directory containing [ThreeBlocks.lean](ThreeBlocks.lean), [FourBlocks.lean](FourBlocks.lean), and [FourBlocksCheck.lean](FourBlocksCheck.lean) with the matching Mathlib on `LEAN_PATH`, run:

```sh
lean -j1 -DwarningAsError=true -o ThreeBlocks.olean ThreeBlocks.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DwarningAsError=true -o FourBlocks.olean FourBlocks.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DwarningAsError=true FourBlocksCheck.lean
```
