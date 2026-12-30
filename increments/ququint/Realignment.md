# Hermitian realignment matrix, quartic spectral bound, and antiunitary reflection energy on `(ℤ/5ℤ)²`

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[Realignment.lean](Realignment.lean) introduces the `25 × 25` Hermitian realignment matrix
$$C_{s,t} = \psi(2s + t)\,\overline{\psi(s + 2t)}, \qquad s, t \in (\mathbb{Z}/5\mathbb{Z})^2,$$
and the paired-line quartic energy
$$Q(\psi) = \frac{1}{25} \sum_{a \in (\mathbb{Z}/5\mathbb{Z})^4} w_\psi(a)\,w_\psi(2a).$$

## Main theorems

All `23` declarations audited in [RealignmentCheck.lean](RealignmentCheck.lean) compile in Lean 4.33.1 with only `[propext, Classical.choice, Quot.sound]`:

1. **Exact realignment and spectral identities** (`realign_isHermitian`, `realign_trace`, `realign_trace_sq`, `realign_weyl`, `realign_sq_weyl`, `Q_eq_purity_sub`, `Q_le_purity`, `realign_trace_pow4`):
   - `C` is Hermitian with `Tr(C) = 1`, `Tr(C²) = 1`, and `Re Tr(C⁴) = Q(ψ)`.
   - Exact gap identity: `Q(ψ) = purity ψ - (1/50) ∑ a, (w(a) - w(2a))² ≤ purity ψ`.

2. **Rank-13 quartic spectral obstruction and Frobenius tail lower bound** (`Qstar_bounds`, `realign_rank_gt_13`, `realign_purity_lt_Qstar_rank_ge_14`, `realign_tail_lower`):
   - With `Qstar = (1247 - 72√30) / 10985 ∈ (97/1250, 49/625)`:
     - `C.rank ≤ 13 → Qstar ≤ Q(ψ)`, hence `purity ψ < Qstar → 14 ≤ C.rank`.
     - If `purity ψ ≤ 1/13 + 1/60000`, then every Hermitian idempotent `P` of rank at most `13` satisfies `‖(1 - P) C‖_F² > 1/2500`.

3. **Antiunitary reflection overlap vector `qAnti`** (`qAnti_eq_sympFT_complex`, `qAnti_eq_sympFT`, `qAnti_rescaled_eq_sympFT`, `qAnti_nonneg`, `qAnti_le_one`, `qAnti_sum`, `qAnti_sum_sq`, `qAnti_sum_sq_le_purity`):
   - For `qAnti ψ g = ‖∑ x, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖²`, proves the exact symplectic Fourier identity, `0 ≤ qAnti ψ g ≤ 1`, `∑ g, qAnti ψ g = 25`, and `∑ g, qAnti ψ g ^ 2 = 25 * Q(ψ) ≤ 25 * purity ψ`.

The universal conjecture `purity ψ ≥ 49/625` remains open.
