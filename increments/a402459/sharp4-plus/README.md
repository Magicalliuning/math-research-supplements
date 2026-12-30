# `sharp4-plus`: Mixed digit-type sharp four-block bounds (OEIS A402459)

Pure Mathlib Lean 4.33.1 package strengthening `sharp4/` by tracking the counts `(t₁, t₂)` of ternary digits `1` and `2` inside the four-block support decomposition of any dense ternary square `y² < 3^L` (`wt L (y²) = L`). Zero ABC, zero `sorry`/`axiom`/`admit`/`native_decide`.

## Main Theorems (`MixedFour.lean`)

- `wt_cross12`: `wt n (2 * A * B) + wt1 k A * wt1 l B ≤ 2 * wt k A * wt l B` (pairs of digit `1`s cost weight `1`, not `2`).
- `lower_mixed`, `upper_mixed`, `middle_both_mixed`, `budgets_mixed`: digit-type sharpened four-block window estimates.
- `core_opt_mixed_full`: un-relaxed integer inequality keeping `L₁ = a₁(a₁+2b₁)`, `R₁ = d₁(d₁+2c₁)`, and `2a₁d₁ + 2b₁c₁` intact.
- `core_opt_mixed`: for `Q := 6 * S² - S₁²`, `24 * M * Q + 48 * M² ≤ Q²`, yielding `336 * M ≤ 13 * Q` (`rational_mixed`).
- `dense_mixed`:
  `84 * L + 13 * t₁² ≤ 78 * (t + 1)² + 1428` (`t = support L y`, `t₁ = wt1 ((L+1)/2) y`).
  - Recovers `sharp4`'s `14 * L ≤ 13 * (t + 1)² + 238` (`14/13 ≈ 1.076923`) identically at `t₁ = 0`.
  - Strictly improves `sharp4` for every word with `t₁ > 0` (sharp to `0.08%` at `t₁/t = 1 - 1/√2 ≈ 0.2929`).
- `dense_mixed_summary`: bundles `dense_mixed` with `dense_digit_type` (`2 * L + t₁² ≤ 2 * t² + t₁ + 2 * t₂`, giving `t²/L ≥ 1.1429` at `t₁ = t/2`) and `dense_binary` (`t₂ = 0 → 28 * L ≤ 13 * (t + 1)² + 476`).

## Credits & Reuse

- `Support.lean`, `FourBlocks.lean`, `Density.lean`, `DigitType.lean`, `SharpFourBlocks.lean`, and `SharpDensity.lean` are copied verbatim from `sharp4/` (`publish` commit `860a362`, by Liuning Peng).

## Verification

```bash
chmod +x replay.sh && ./replay.sh
```
