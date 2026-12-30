# `WignerMoments.lean` — Exact Discrete Wigner Moments, Mana L¹ Bound, 3×3 Hankel Obstruction & Gross Discrete Hudson Theorem

**Author**: Liuning Peng (`@Magicalliuning`), with Antigravity (Gemini Neon XHigh).  
**Target problem**: Two-ququint maximal stabilizer entropy (`purity ψ ≥ 49/625` on `(ℤ/5ℤ)²`, `lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy`).  
**Lean verification**: Lean `4.33.1` + Mathlib, compiled with `-DwarningAsError=true` (`ELAPSED=335.04s`, `MAXRSS=7061 MB`), all 15 exported theorems audited via [`WignerMomentsCheck.lean`](WignerMomentsCheck.lean) depending strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero warnings).

---

## Summary of Formally Proved Results

For any pure state `ψ : (Fin 2 → ZMod 5) → ℂ` with discrete Wigner function
`w(a) = (1/25) ∑_b χ(⟨a, b⟩) ⟨ψ | W_b | ψ⟩` (so `wignerVal ψ a = w(a) ∈ [-1, 1]`),
Wigner cubic moment `wignerM3 ψ = (1/25) ∑_{a ∈ F₄} w(a)³`, Wigner `L¹` norm
`wignerL1 ψ = ∑_{a ∈ F₄} |w(a)|`, and Wigner negativity `wignerNeg ψ = ∑_{a ∈ F₄} max(-w(a), 0)`:

1. **Exact Four Wigner Moments**:
   - `sum_wignerVal`: `∑ a, w(a) = 25` (for normalized `ψ`).
   - `sum_wignerVal_sq`: `∑ a, w(a)² = 25` (for normalized `ψ`).
   - `realign_cube_trace_eq_wignerM3`: `Re Tr(C(ψ)³) = (1/25) ∑ a, w(a)³ = wignerM3 ψ`, bridging the realignment spectrum (`Realignment.lean`) directly to the phase-space cubic moment.
   - `sum_wignerVal_pow_four`: `∑ a, w(a)⁴ = 25 * purity ψ`.

2. **Wigner Mana `L¹` Obstruction**:
   - `wignerL1_sq_mul_purity_ge`: `625 ≤ (wignerL1 ψ)² * purity ψ` (via Cauchy–Schwarz `∑ w² ≤ (∑ |w|)^(2/3) (∑ w⁴)^(1/3)` / Hölder!).
   - `purity_ge_49_625_of_wignerL1_le`: `wignerL1 ψ ≤ 625 / 7 → 49 / 625 ≤ purity ψ`.
   - `purity_ge_49_625_of_wignerNeg_le`: `wignerNeg ψ ≤ 225 / 7 → 49 / 625 ≤ purity ψ` (since `wignerL1 = 25 + 2 wignerNeg` for normalized `ψ`).

3. **Gross Discrete Hudson Bound**:
   - `purity_ge_one_of_wignerVal_nonneg`: `(∀ a, 0 ≤ w(a)) → 1 ≤ purity ψ` (forcing stabilizer states when `W ≥ 0`, with immediate corollary `49 / 625 ≤ purity ψ`).

4. **Exact 3×3 Hankel Moment Inequality & Cubic Moment Window**:
   - `hankel_wignerM3_le_Q`: `(25 * (wignerM3 ψ)² - 2 * wignerM3 ψ + 1) / 24 ≤ Q ψ` (`= Tr(C⁴)`), hence `≤ purity ψ`.
   - `purity_ge_49_625_of_wignerM3_out`: `wignerM3 ψ ≤ -19 / 125 ∨ 29 / 125 ≤ wignerM3 ψ → 49 / 625 ≤ purity ψ`.
   - Any hypothetical counterexample with `purity ψ < 49 / 625` is strictly confined to `-19 / 125 < wignerM3 ψ < 29 / 125`.

5. **Sharp Wigner Pointwise Floor & Two-Sided Minimum Window**:
   - `wignerVal_ge_neg_sqrt105`: for any `a` and normalized `ψ` with `purity ψ < 49 / 625`, `-(√105 - 5) / 50 < w(a)` (sharp 2-point Cauchy–Schwarz bound on the 624 other phase points).
   - `exists_wignerVal_lt_neg_threshold`: every state with `purity ψ < 49 / 625` must attain strict Wigner negativity below `-9 / 250` (and combined two-sided window `min_a w(a) ∈ (-(√105-5)/50, -9/250)`).

---

## Relation to Other Modules

- Builds directly on [`Realignment.lean`](Realignment.lean) (`realign`, `Q`, `purity`).
- Consumed by [`CubicMinimizers.lean`](CubicMinimizers.lean) (which proves `wignerM3 splitAlltop = 4/25 ≠ 1/25 = wignerM3 irredCubic`, establishing that the two `49/625` planar cubic minimizers lie in distinct `Clifford(2, 5)` orbits) and [`CliffordQuartics.lean`](CliffordQuartics.lean).
