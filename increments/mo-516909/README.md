# mo-516909.R1.H1

Standalone pure-Mathlib Lean 4 proof of `OMA.R_mo_516909_R1.H1` (Wolstenholme's theorem in rising factorial form modulo `p ^ 3`).

## Result

For every prime `p ≥ 5`:

$$\prod_{y=1}^{p-1} (y + p) \equiv \prod_{y=1}^{p-1} y \pmod{p^3}.$$

## Proof Outline

Let `P = (p : ZMod (p ^ 3))` (so `P ^ 3 = 0`) and `u y = (y : ZMod (p ^ 3))⁻¹` for `1 ≤ y < p`.

1. Factoring out `∏ y`, it suffices to prove `∏ y ∈ Ico 1 p, (1 + P * u y) = 1`.
2. By `Finset.induction_on` (`prod_one_add_mul_two`), `2 * ∏ y, (1 + P * u y) = 2 + 2 * P * S₁ + P ^ 2 * (S₁ ^ 2 - S₂)` where `S₁ = ∑ u y` and `S₂ = ∑ (u y) ^ 2`.
3. Since `p ≥ 5`, scaling by `2` in `ZMod p` gives `3 * ∑ x ^ 2 = 0`, hence `∑ (y : ZMod p)⁻² = 0`, so `P ^ 2 * S₂ = 0` in `ZMod (p ^ 3)`.
4. Reflection `y ↦ p - y` gives `P * (u y + u (p - y)) = P ^ 2 * u y * u (p - y) = -P ^ 2 * (u y) ^ 2`, so `2 * P * S₁ = -P ^ 2 * S₂ = 0`, hence `P * S₁ = 0` and `P ^ 2 * S₁ ^ 2 = (P * S₁) ^ 2 = 0`.
5. Canceling the unit `2` in `ZMod (p ^ 3)` completes the proof.

## Verification

- Lean 4.33.1 + Mathlib, `-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Passes upstream `tools/lint.py --code` and full catalog lint.

## Credits

- Problem statement: [statements/mo-516909.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-516909.lean)
- Reduction `R1`: `@Aranduil` ([reductions/mo-516909.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-516909.R1.lean))
- Original MathOverflow question: https://mathoverflow.net/questions/516909
