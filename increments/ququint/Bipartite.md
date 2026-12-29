# `(ℤ/5ℤ)²`-specific bipartite purity window and 156 cyclic-subgroup decomposition

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[Bipartite.lean](Bipartite.lean) proves two exact identities and bounds that strictly use the structure of `(ℤ/5ℤ)²` and fail verbatim on cyclic `ℤ/25ℤ` (where a Weyl-Heisenberg SIC exists with `purity = 1/13 < 49/625`).

## Main theorems

Write `F4 = F2 × F2`, `S4 = univ.erase 0`, `weylPow ψ (u, v) = ‖∑ x, star (ψ (x + u)) * ω^(v · x) * ψ x‖²`, `lineSum ψ a = ∑_{j=1}^4 weylPow ψ (j • a)`, and `cutPurity ψ = Tr(ρ_A²)` for the coordinate splitting `ψ(x₀, x₁)`.

1. **156 cyclic-subgroup decomposition** (`cyclic_line_identity`, `cyclic_line_lower`):
   Because every nonzero element of `(ℤ/5ℤ)⁴` has order `5` and `weylPow ψ (-a) = weylPow ψ a`,
   $$25\,P(\psi) - \frac{49}{25} = \frac{1}{16}\sum_{a \in S_4} \left(s_\psi(a) - \frac{2}{13}\right)^2 + \frac{1}{4}\sum_{a \in S_4} \bigl(m_\psi(a) - m_\psi(2a)\bigr)^2 - \frac{12}{325}.$$
   In particular, `∑_{a ∈ S4} (lineSum ψ a - 2/13)² ≥ 192/325` implies `purity ψ ≥ 49/625`. On the Alltop cubic-phase state `ω^{Tr(z³)}/5`, `6` lines have `s = 0`, `150` lines have `s = 4/25`, every line satisfies `m(a) = m(2a)`, and the identity holds with equality.

2. **Bipartite entanglement-magic window** (`bipartition_lower`, `bipartition_window`, `bipartition_closed`, `product_lower`, `max_entangled_lower`, `bipartition_lower_linear`):
   Using `1D` Parseval along each factor (`sideA_eq_cutPurity`, `sideB_eq_cutPurity`) and Cauchy–Schwarz across the `1 + 24 + 24 + 576` partition of `F4`,
   $$\frac{25}{13} + \frac{13}{144}\left(5\gamma - \frac{25}{13}\right)^2 \le 25\,P(\psi),$$
   where `γ = cutPurity (ψ ∘ X)` for **any** additive bijection `X : (ℤ/5ℤ)² → (ℤ/5ℤ)²` (`purity_comp_linear` proves `purity (ψ ∘ X) = purity ψ`, covering all 15 linear coordinate splittings). Consequently:
   - any strict violation `purity ψ < 49/625` obeys `(5γ - 25/13)² < 1728/4225` (`0.2567 < γ < 0.5125`);
   - `γ ≤ 1/4 ∨ 13/25 ≤ γ` implies `purity ψ ≥ 49/625`;
   - product states (`γ = 1`) satisfy `purity ψ ≥ 1/9`;
   - maximally entangled states (`γ = 1/5`) satisfy `purity ψ ≥ 2/25`.

The universal conjecture `purity ψ ≥ 49/625` remains open.

## Replay

Lean 4.33.1 clean 32-file replay log: [generalphase-bipartite-verification.txt](generalphase-bipartite-verification.txt) (all 15 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm Peak PeakPair PeakEnergy PeakSector GeneralPhase Bipartite BipartiteCheck
```
