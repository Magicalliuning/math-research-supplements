# `effective-abc-unified`: Explicit Effective-ABC Thresholds Across All OEIS A402459 Branches

Liuning Peng (@Magicalliuning), 29 December 2026.

Pure Mathlib on pinned **Lean 4.33.1** with **zero external ABC dependencies**, **zero `sorry`**,
**zero `native_decide`**, and **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only).

## Compatibility with `constantterm/gln`

`EffectiveABC.lean` defines `natRadical`, `NatAt`, `AbcQEff`, `tower`, and `AbcQTower`
**verbatim** to match `AbcVojtaHyperbolicity.{natRadical, NatAt, AbcQEff, tower, AbcQTower}`
in `constantterm/gln` (`AbcConjecture/NumberFields/Foundations/Statement.lean` and
`Statement/Explicit.lean`). Unlike earlier ineffective radical-cut packages (`radical-cuts`
and `r3h2-radical-cuts`, which required Lean `4.35.0-rc2` + `OAI.NumberTheory.ABC` and only
produced existential `∃ L₀` bounds on `R3.H2`), every theorem here yields an **explicit
closed-form threshold** natively in Lean 4.33.1 across **all three branches** (`R3.H1`, `R3.H2`,
and `R3.H3`).

## Main Theorems

### `EffectiveABC.lean`
- `effective_power_bound_nat`: under `NatAt (1 / (2 * m)) K` (`m ≥ 1`, `K ≥ 1`), any coprime
  triple `a + b = c` with `natRadical (a * b * c) ^ (m + 1) ≤ A * c ^ m` obeys
  `c ≤ A ^ 3 * K ^ (3 * m + 1)`.
- `effective_sq_radical_cut`: if `D ^ 2 * natRadical (a * b * c) ^ 2 ≤ B * c ^ 3` and
  `c ^ (m + 2) ≤ D ^ (2 * m + 2)`, then `NatAt (1 / (2 * (2 * m + 1))) K` forces
  `c ≤ B ^ (3 * m + 3) * K ^ (6 * m + 4)`.

### `UnifiedBounds.lean`
1. **General window (`window_y_joint_bound`, `window_valuation_bound`)**:
   for `2 * y^2 + 1 = 2 * x^2 + 3^L`, `3^k * d^2 ∣ 2 * y^2 + 1`, `t^2 ∣ y`,
   `(2 * y^2 + 1)^(m + 2) ≤ (3^k * d * t)^(2 * m + 2)` forces
   `2 * y^2 + 1 ≤ 18^(3 * m + 3) * K^(6 * m + 4)`.
2. **Odd-length `R3.H1` high-valuation branch (`r3h1_high_val_bound`, `r3h1_high_val_tower`)**:
   explicitly eliminates `2 * v ≥ (1 + 1 / (m + 1)) * (n + 1)` above
   `5 * 3^(2 * n) ≥ 18^(3 * m + 3) * (towerK (2 * m + 1))^(6 * m + 4)`, pinching the
   zero-remainder branch `R3.H1.R1.H2` (`n ≤ 2 * v`) into the critical band
   `n ≤ 2 * v < (1 + 1 / (m + 1)) * (n + 1)`.
3. **Unified even-length `R3.H2 + R3.H3` half-scale cuts (`r3_even_joint_bound`,
   `r3_even_valuation_bound`, `r3h2_valuation_tower`)**:
   simultaneously covers both `c = 0` (`R3.H2`) and `c > 0` (`R3.H3`) with explicit carry weight
   `2 * (c + 1) * 3^n`.
4. **Unified `R3.H2 + R3.H3` constant-block bound with exact `gcd`-cancellation
   (`core_two_sq_pow3_rad`, `r3_even_const_block_bound`, `r3h2_const_block_tower`,
   `r3_even_const_block_eff`)**:
   proves that any constant digit block `δ ∈ {0, 1}` of width `r` at position `i` (`i + r ≤ n`)
   in `b` (`u^2 + b + 1 = 3^n * (c + 1)`) satisfies `3^(n - i) ≤ 4 * 216^(3 * m + 3) * K^(6 * m + 4)`
   whenever `(2 * (c + 1) * 3^n)^(m + 2) ≤ 3^(2 * r * (m + 1))`, and packages a `Computable B`
   threshold directly from `AbcQEff`.

## Honest Status

Every theorem in this package is an **unconditional Lean 4.33.1 implication** from `NatAt` /
`AbcQEff` / `AbcQTower` (so its numerical consequences are conditional on effective `abc` in
standalone Lean 4.33.1, and become unconditional effective corollaries when instantiated with a
formal proof of `AbcQTower` / `AbcQEff`). This package does not settle OEIS A402459.

## Verification

```bash
chmod +x replay.sh && ./replay.sh
```
