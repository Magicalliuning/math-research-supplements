# Equal-size integer blocks for all `m ≤ 3` (unrestricted `n, K, c`)

Liuning Peng with Antigravity, 29 December 2026.

[SmallBlocks.blocks_le_three](ThreeBlocks.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) **unconditionally for all `m ≤ 3`** (including [SmallBlocks.blocks_three](ThreeBlocks.lean) for `m = 3`), for all integers `n ≥ 2`, `K ≥ 1`, `c ≥ K`, and arbitrary nonincreasing count vectors `y_0 ≥ ⋯ ≥ y_K ≥ 0` with `∑ y_v = nm` and `∑ v y_v = cm`. There is **no** restriction on `c/n` or `K/n`. The unrestricted problem for `m ≥ 4` remains open here.

Note that together with the earlier proved ranges (`c ≤ 2n + floor(n/19)` in [shift.md](shift.md), and `2K ≤ n ∧ c ≤ 3n` in [full-three.md](full-three.md)), every admissible instance is now settled whenever `m ≤ 3`, `c ≤ 2n + floor(n/19)`, or (`2K ≤ n` and `c ≤ 3n`).

## Proof by `Φ`-preserving 1-step unraveling

Minimize the sum of squared block sums `E(B) = ∑ (B i).sum ^ 2` among all equal-size (`n`) partitions of `Y = countMultiset K y`. For any `X, Z` and `v ∈ X, v + 1 ∈ Z`, swapping `v ↔ v + 1` preserves cardinalities and total multiset, strictly lowers `E` whenever `X.sum + 2 ≤ Z.sum`, and swaps sums (preserving `E`) whenever `X.sum + 1 = Z.sum`.

* **Downward-induction lemma (`no_gap_step`)**: If a partition splits into `H` and `L` with no adjacent crossing `v + 1 ∈ H, v ∈ L`, then monotonicity of `y` forbids any `u ∈ L` strictly below any `v ∈ H`. Consequently, any gap `≥ 2` in the sorted block sums contradicts minimality of `E`. This immediately proves `m = 2` (`min_energy_two`).
* **Uniqueness of the `m = 3` residual profile**: Sorting block sums `B0.sum ≤ B1.sum ≤ B2.sum`, the no-gap-`≥ 2` bound forces either `B0 = B1 = B2 = c` or `(B0.sum, B1.sum, B2.sum) = (c - 1, c, c + 1)`.
* **Two-step `Φ`-preserving collapse (`no_triple_spread`)**: For `(S, M, A)` with sums `(c - 1, c, c + 1)`:
  1. Direct minimality forbids `A → S` (`v + 1 ∈ A ⇒ v ∉ S`).
  2. `no_gap_step` yields at least one `M → S` swap `(u, u + 1)` and at least one `A → M` swap `(v, v + 1)`.
  3. Applying `M → S` gives `(c, c - 1, c + 1)` and forbids `A → M'`, forcing `v = u + 1`, `u + 1 ∉ A ∪ S`, and `M.count (u + 1) = 1`. Thus `y_{u+1} = 1`, and monotonicity gives `y_w ≤ 1` for all `w ≥ u + 1`.
  4. Applying `M → S` then `A → S'` (`(c + 1, c - 1, c)`), and symmetrically `A → M` then `A' → S` (`(c, c + 1, c - 1)`), forbids `S → M` except at `w + 1 = u`, `M → S` except at `w = u`, and `M → A` except at `w ∈ {u, u + 2}`.
  5. Removing `(u, u + 1, u + 2)` leaves three equal-size, equal-sum multisets `S0, M0, A0` avoiding `{u + 1, u + 2}` and pairwise disjoint on `[u + 3, K]`. Downward induction on `[0, u]` and `[u + 3, K]` forces `S0.sum = M0.sum = A0.sum = 0`, so `S = {0^{n-1}, u}`, `M = {0^{n-1}, u + 1}`, `A = {0^{n-1}, u + 2}`, giving `c = u + 1 < u + 2 ≤ K`, contradicting `K ≤ c`.

## Verification

A clean isolated replay with Lean `4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib with `-DwarningAsError=true` produced [2 source hashes and 4 axiom checks](three-blocks-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `axiom`, zero warnings).

In a fresh directory with the matching Mathlib on `LEAN_PATH`, run:

```sh
lean -j1 -DwarningAsError=true -o ThreeBlocks.olean ThreeBlocks.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DwarningAsError=true ThreeBlocksCheck.lean
```
