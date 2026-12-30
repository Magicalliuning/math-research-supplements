# Odd-dimensional double-copy parity and Wigner-negativity window on `(ℤ/5ℤ)²`

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[ParityWindow.lean](ParityWindow.lean) establishes a sharp spectral lower bound on the stabilizer purity `purity ψ` from the parity decomposition `ψ = ψ₊ + ψ₋` and extends it by Weyl–Heisenberg covariance to all `625` discrete Wigner phase-space points `wignerVal ψ r = ⟨ψ | D_r P D_r† | ψ⟩`.

## Proof mechanism

For any normalized pure state `ψ : (ℤ/5ℤ)² → ℂ`, define the `25 × 25` double-copy matrix `B(x, y) = ψ(x + y) ψ(x - y)` and `K = Bᴴ B`.

1. **Exact trace and purity identities**: `Re Tr(K) = 1` (`Kmat_trace`) and `Re Tr(K²) = purity ψ` (`Kmat_trace_sq`), with `B` supported on the `13`-dimensional even-`y` subspace `H₊ = {v | v(-y) = v(y)}`.
2. **Odd-dimension skew-symmetry obstruction (`13` is odd)**: Writing `ψ = ψ₊ + ψ₋` with `s = ‖ψ₊‖²` and parity expectation `parityExp ψ = 2s - 1`, the matrix splits as `B = B₊₊ + B₋₋ + Bₒ`, where `B₋₋` is skew-symmetric (`Bmm_skew`) and maps `H₊ → H₊`. Pulling back via the isometric embedding `ι : Fin 13 → H₊` yields a `13 × 13` complex skew-symmetric matrix `Bmm13` with `det(Bmm13) = 0` (`Bmm13_det_zero`), guaranteeing a unit null vector `u₀ ∈ Fin 13` (`exists_unit_ker_Bmm13`).
3. **Rank-one spectral projection bound**: On the orthogonal decomposition `I₁₃ = P + Q` (`P = u₀ u₀ᴴ`, `Tr Q = 12`), `x = ⟨u₀, K13 u₀⟩` satisfies `0 ≤ x ≤ 2s - s²` and `x² + (1 - x)² / 12 ≤ purity ψ` (`hermitian13_quad_lower`, `exists_parity_param`).

Notice that the Alltop state (`purity = 49/625`) has `K13` eigenvalues `(1/25, 2/25, …, 2/25)`, saturating `x² + (1 - x)² / 12 = 49/625` at `x = 1/25` with equality.

## Main theorems

All `36` audited declarations in [ParityWindowCheck.lean](ParityWindowCheck.lean) compile cleanly in Lean 4.33.1 with only `[propext, Classical.choice, Quot.sound]`:

| Theorem | Hypothesis | Conclusion |
|---|---|---|
| `odd_parity_lower` | `∀ x, ψ (-x) = -ψ x` | `1 / 12 ≤ purity ψ` (`0.08333... > 49/625`) |
| `parity_exp_lower` | `parityExp ψ ≤ 1 - 2 * √(24 / 25)` | `49 / 625 ≤ purity ψ` |
| `parity_exp_neg24_25` | `parityExp ψ ≤ -24 / 25` | `49 / 625 ≤ purity ψ` |
| `wigner_lower_bound` | `∃ r : F4, wignerVal ψ r ≤ 1 - 2 * √(24 / 25)` | `49 / 625 ≤ purity ψ` |
| `wigner_min_gt` | `purity ψ < 49 / 625` | `∀ r : F4, 1 - 2 * √(24 / 25) < wignerVal ψ r` (`≈ -0.95959`) |
| `wigner_eq_neg_one_lower` | `∃ r : F4, wignerVal ψ r = -1` | `1 / 12 ≤ purity ψ` |

The universal conjecture `purity ψ ≥ 49/625` remains open.

## Replay

Lean 4.33.1 verification log (with exact SHA-256 hashes and axiom audits for `GlobalSharp` and `ParityWindow`): [globalsharp-parity-verification.txt](globalsharp-parity-verification.txt).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector GeneralPhase Bipartite ParityWindow ParityWindowCheck
```
