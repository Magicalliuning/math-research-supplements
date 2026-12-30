# Global and multi-line coherence bounds without window restrictions

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[GeneralPhase.lean](GeneralPhase.lean) extends [PeakSector.lean](PeakSector.lean) with window-free global energy/cross-correlation/sector criteria, a sharpened disjoint-pair bound, multi-line coherence bounds for `k = 1..5` disjoint lines, and all six linear phase foliations on `(ℤ/5ℤ)²`. None of the theorems below assume `QuquintFrame.window ψ` or any upper bound on `C ψ 0`.

## Main theorems

Using the notation `S`, `C ψ`, `V ψ`, `off ψ`, `term ψ u w x`, `rowE ψ u`, and `L u` from [PeakEnergy.lean](PeakEnergy.lean) and [PeakSector.lean](PeakSector.lean), define:

- `diag ψ = ∑ u ∈ S, ∑ w ∈ S, ∑ x, ‖term ψ u w x‖ ^ 2`,
- `cross ψ = ∑ u ∈ S, ∑ w ∈ S, ∑ x, ∑ y ≠ x, (term ψ u w x * star (term ψ u w y)).re`,
- `rowConcAt α ψ u`: `α * ∑ w ∈ S, ∑ x, ‖term ψ u w x‖ ^ 2 ≤ rowE ψ u`,
- `phaseLineAt α ψ u`: for every `w ∈ S`, there exists a unit scalar `γ : ℂ` with `Real.sqrt α * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re` for all `x`.

Verified declarations (`GeneralPhaseCheck.lean`):

| Theorem | Hypothesis (window-free) | Conclusion |
|---|---|---|
| `diag_eq`, `diag_lower` | `IsNormalized ψ` | Exact diagonal identity and `diag ψ ≥ (1-c)²/24 - (24/25)c² + V/2` |
| `off_eq_diag_add_cross` | none | `off ψ = diag ψ + cross ψ` |
| `global_energy` | `(2/39) * diag ψ ≤ off ψ` (`≈ 0.05128`) | `purity ψ ≥ 49/625 + 1/50000` |
| `global_cross` | `-(37/39) * diag ψ ≤ cross ψ` | `purity ψ ≥ 49/625 + 1/50000` |
| `global_phase` | pointwise sector half-angle `arccos(√(2/39)) ≈ 76.93°` on all `24 × 24` pairs | `purity ψ ≥ 49/625 + 1/50000` |
| `diffuse_sharp` | 4 distinct sites `x, y, z, t` | `p x * p y + p z * p t ≤ (63/110) * c p - 3/275` |
| `jointPeak_sharp` | `u ≠ 0`, coset maxima `a, b` | `a + b ≤ (63/110) c - 3/275 ∨ a + b ≤ c/2 + col u + col (2u) - 1/12` |
| `one_line_4_5`, `one_line_phase_4_5` | `rowConcAt (4/5)` / `phaseLineAt (4/5)` on `u, 2u` | `purity ψ ≥ 49/625 + 1/50000` |
| `multi_line_of_rowConc` | `k` pairwise disjoint lines `L u` (`u ∈ U`) with `rowConcAt α` and SOS scalar check | `purity ψ ≥ 49/625 + ε` |
| `two_lines` | `k = 2` (8 shifts), `α = 3/10` (`≈ 56.79°`) | `purity ψ ≥ 49/625 + 1/50000` |
| `three_lines` | `k = 3` (12 shifts), `α = 11/60` (`≈ 64.65°`) | `purity ψ ≥ 49/625 + 1/100000` |
| `four_lines` | `k = 4` (16 shifts), `α = 2/15` (`≈ 68.58°`) | `purity ψ ≥ 49/625 + 1/200000` |
| `five_lines` | `k = 5` (20 shifts), `α = 11/100` (`≈ 70.63°`) | `purity ψ ≥ 49/625 + 1/200000` |
| `arbitrary_linear` | `ψ x = (m x : ℂ) * p (dot a x)`, `a ≠ 0`, `m ≥ 0`, `‖p j‖ = 1` | `purity ψ ≥ 49/625 + 1/50000` |

Note that on the Fourier dual of the Alltop cubic-phase state `ψ(z) = ω^{Tr(z³)} / 5` (which attains `purity = 49/625` exactly), `off / diag = 0.04868...`, just `0.0026` below the `2/39` global threshold.

The universal conjecture `purity ψ ≥ 49/625` remains open.

## Replay

Lean 4.33.1 clean 32-file replay log: [generalphase-bipartite-verification.txt](generalphase-bipartite-verification.txt) (all 16 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector GeneralPhase GeneralPhaseCheck
```
