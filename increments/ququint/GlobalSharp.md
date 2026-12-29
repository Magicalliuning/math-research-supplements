# Sharpened diagonal lower bound and `c ≤ 1/13` coherence thresholds

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[GlobalSharp.lean](GlobalSharp.lean) strengthens `QuquintGeneral.diag_lower` in [GeneralPhase.lean](GeneralPhase.lean) by replacing the Cauchy–Schwarz bound `c²/25 ≤ ∑ x, ‖ψ x‖⁸` with the strictly sharper `c³ ≤ ∑ x, ‖ψ x‖⁸` (proved in two Cauchy–Schwarz steps in `sum_pow4_ge_cube`, strictly stronger whenever `c > 1/25` by `c²(c - 1/25) > 0`).

## Main theorems

All declarations below are verified in Lean 4.33.1 ([GlobalSharpCheck.lean](GlobalSharpCheck.lean)) with only `[propext, Classical.choice, Quot.sound]`:

| Theorem | Hypothesis | Conclusion |
|---|---|---|
| `sum_pow4_ge_cube` | `∀ x, 0 ≤ p x`, `∑ x, p x = 1` | `(∑ x, p x ^ 2) ^ 3 ≤ ∑ x, p x ^ 4` |
| `diag_lower_c3` | `IsNormalized ψ` | `(1 - c)²/24 + c³ - c² + V ψ / 2 ≤ diag ψ` |
| `global_energy_sharp` | window-free, `(501 / 10000) * diag ψ ≤ off ψ` (`5.01%`, vs. `2/39 ≈ 5.128%`) | `49/625 + 9/10000000 ≤ purity ψ` |
| `global_cross_sharp` | window-free, `-(9499 / 10000) * diag ψ ≤ cross ψ` | `49/625 + 9/10000000 ≤ purity ψ` |
| `global_phase_sharp` | window-free, pointwise half-angle `arccos(√0.0501) ≈ 77.07°` | `49/625 + 9/10000000 ≤ purity ψ` |
| `global_energy_minLag` | `C ψ 0 ≤ 1/13`, `(123 / 2500) * diag ψ ≤ off ψ` (`4.92%`) | `49/625 + 1/1000000 ≤ purity ψ` |
| `global_energy_minLag_5pct` | `C ψ 0 ≤ 1/13`, `(1 / 20) * diag ψ ≤ off ψ` (`5%`) | `49/625 + 1/40000 ≤ purity ψ` |
| `global_phase_minLag` | `C ψ 0 ≤ 1/13`, pointwise half-angle `arccos(√0.0492) ≈ 77.19°` | `49/625 + 1/1000000 ≤ purity ψ` |

Exact one-line `ring` certificates close all three cubic lower bounds (`cubic_global_501`, `cubic_minLag_492`, and the `1/20` identity). In the minimum-Lagrangian branch (`c ≤ 1/13`, realized for every normalized state via the 26-plane symplectic spread), the threshold `0.0492` sits just `0.00052` above the Fourier dual of the Alltop state (`off / diag ≈ 0.04868`).

The universal conjecture `purity ψ ≥ 49/625` remains open.

## Replay

Lean 4.33.1 verification log (with exact SHA-256 hashes and axiom audits): [globalsharp-parity-verification.txt](globalsharp-parity-verification.txt).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector GeneralPhase GlobalSharp GlobalSharpCheck
```
