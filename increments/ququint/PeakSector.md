# Removing the window restriction via two-shift peak concentration

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Peak.lean](Peak.lean), [PeakPair.lean](PeakPair.lean), [PeakEnergy.lean](PeakEnergy.lean), and [PeakSector.lean](PeakSector.lean) prove a **window-free** one-line coherence lower bound for [two-ququint stabilizer purity](https://arxiv.org/html/2607.07197v1#S4.E59). Unlike [FourShifts.lean](FourShifts.lean) and [LineForm.lean](LineForm.lean), the theorems below do **not** assume `QuquintFrame.window ψ` or any upper bound on `C ψ 0`.

## Main theorems

For any normalized state `ψ : F2 → ℂ` and any nonzero shift `u : F2`, define

- `term ψ u w x = star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))`,
- `concentrated ψ u`: for every nonzero `w ∈ S`, `(9/10) * ∑ x, ‖term ψ u w x‖^2 ≤ ‖G ψ u w‖^2`,
- `phaseLine ψ u`: for every nonzero `w ∈ S`, there exists a unit scalar `γ : ℂ` with `Real.sqrt (9/10) * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re` for all `x`.

The verified conclusions are:

- `QuquintPeak.of_cpeaks`: if `concentrated ψ u` and `concentrated ψ (u+u)` hold for some `u ≠ 0`, then `49/625 + 1/50000 ≤ purity ψ`.
- `QuquintPeak.sectors`: if `phaseLine ψ u` and `phaseLine ψ (u+u)` hold for some `u ≠ 0`, then `49/625 + 1/50000 ≤ purity ψ`.
- `QuquintPeak.arbitrary_rows`: if `ψ x = (m x : ℂ) * p (x 0)` with nonnegative `m` and unit row phases `p : ZMod 5 → ℂ`, then `49/625 + 1/50000 ≤ purity ψ` without any window hypothesis.

## Proof structure

1. [Peak.lean](Peak.lean) bounds the sum of two disjoint probability products `p x * p y + p z * p t ≤ (21/40) * c p - 99/20000` (`diffuse`) via a pointwise quadratic certificate over all 25 sites, and establishes the first and second moments of the five-coset sums `R p u x`.
2. [PeakPair.lean](PeakPair.lean) caps `R p u x ^ 2` (`lineCap`) to handle incident pairs (`compete`), giving the dichotomy `jointPeak` for the maxima `a = maxOn p u` and `b = maxOn p (u+u)`: either `a + b ≤ (21/40) * c p - 99/20000` or `a + b ≤ c p / 2 + (col p u + col p (u+u)) - 1/12`.
3. [PeakEnergy.lean](PeakEnergy.lean) bounds `rowE ψ v ≥ (9/10) * (C ψ v ^ 2 - a_v * C ψ v)` (`moment`), then closes both branches globally in `complete` by explicit sums of squares against the four-shift variance lower bound `4 * (F u + F (u+u)) ≤ V ψ`.
4. [PeakSector.lean](PeakSector.lean) derives `concentrated` from `phaseLine` (`fromPhase`) and discharges `phaseLine` on `u = ![0,1]` and `u+u` for arbitrary row-constant phases (`arbitrary_rows`).

The global conjecture `purity ψ ≥ 49/625` for arbitrary phases remains open.

## Verification and replay

Lean 4.33.1 with matching Mathlib (`logs/20261229T062830Z-6815.log`):

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector PeakCheck
```

All nine declarations audited in [PeakCheck.lean](PeakCheck.lean) depend only on `[propext, Classical.choice, Quot.sound]`.
