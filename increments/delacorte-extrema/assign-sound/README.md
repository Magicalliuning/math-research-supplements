# Complementary Soundness Lemmas for `Assign.cpp` / `Weighted.cpp`

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This module formalizes additional invariants of Cameron-Lyons's [`Assign.cpp`](https://github.com/Cameron-Lyons/open-math-agents/blob/27c99fe64c166253d922feba1ef222e762385da2/supplements/delacorte-max-a261177/Assign.cpp) and [`Weighted.cpp`](https://github.com/Cameron-Lyons/open-math-agents/blob/62a1ff51db456fb08779044424b744bad2c095d3/supplements/delacorte-max-a261177/order-10/Weighted.cpp) branch-and-bound solvers for OEIS A261177 (see board notes [#3324512](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3324511), [#3326756](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3326755), and [#3328703](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3328702)).

## Relation to Cameron-Lyons's Lean modules

These 22 theorems complement (and partly overlap) Cameron-Lyons's [`DelacorteMax.lean`](https://github.com/Cameron-Lyons/open-math-agents/blob/62a1ff51db456fb08779044424b744bad2c095d3/supplements/delacorte-max-a261177/order-10/DelacorteMax.lean) and [`DelacorteWeighted.lean`](https://github.com/Cameron-Lyons/open-math-agents/blob/62a1ff51db456fb08779044424b744bad2c095d3/supplements/delacorte-max-a261177/order-10/DelacorteWeighted.lean):

- **Complementary results not stated in `DelacorteWeighted.lean`**:
  - `centerPot_num_nonneg`: nonnegativity of the numerator of the centered potential `m0`, showing C++ truncation toward zero matches Lean's Euclidean integer division.
  - `price_empty_col_reject`, `price_singleton_col_force`, `price_shift_conservation`, `price_renorm_nonneg`: invariants of `price()` (empty/singleton column forcing, midpoint shift conservation, and row renormalization).
  - `baseW_pack_exact`: carry-free base-`w` 2D coordinate packing in ternary arc propagation.
  - `orbit_skip_sound` and `symD4_dist_sq`: orbit-representative branching soundness under arbitrary asymmetric sound pruning, plus distance preservation for `symD4` matching `sym(b, p)`.
- **Overlapping results (independent re-proofs)**:
  - `capped_edge_exact`, `capped_sum_le_iff`, `capped_reject_sound` (compare `cappedBound`, `noMissing`).
  - `fwGuardStep_*` (single Floyd-Warshall guarded step; `DelacorteWeighted.lean` proves the full fold `pathsFacts`, `pathsEdge`, `viaSkip`, `pathPrice`).
  - `cycle_back_keep`, `centerPot_reduces_nonneg`, `centerPot_sum_invariant` (compare `returnPath`, `priceCenter`, `normalized`, `priceSum`).
  - `wShare_nonneg`, `wShare_sum_le`, `weighted_transfer_sound` (compare `shareNonneg`, `shareBound`, `weightedStep`, `zeroWeights`).

## Scope and boundaries

- This file proves **local soundness invariants only**. It does **not** formalize the C++ search trees or prove any new extremal value in Lean.
- `orbit_skip_sound` assumes a group action `act : G → Equiv.Perm P`; `symD4_dist_sq` proves distance preservation for the concrete `symD4` encoding without yet bundling it as a `Subgroup` instance in this file.
- Verified with Lean 4.33.1 (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) and `leanchecker -v AssignSoundness`; see [`verification.txt`](verification.txt) for SHA-256 and the full axiom audit (all 22 theorems use only standard axioms: `propext`, `Classical.choice`, `Quot.sound`, or subsets thereof).
