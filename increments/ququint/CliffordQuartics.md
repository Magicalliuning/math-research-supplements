# `CliffordQuartics.lean` — Exact 5-Dimensional `Clifford(2, 5)` Quartic Algebra on `Sym⁴(ℂ²⁵)`

**Author**: Liuning Peng (`@Magicalliuning`), with Antigravity (Gemini Neon XHigh).  
**Target problem**: Two-ququint maximal stabilizer entropy (`purity ψ ≥ 49/625` on `(ℤ/5ℤ)²`, `lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy`).

---

## Summary of Formally Proved Results

Establishes the complete Gross–Nezami–Walter `Sym⁴(ℂ²⁵)` Clifford-invariant quartic algebra for normalized two-ququint pure states `ψ : F₂ → ℂ`:

1. **Exact Quartic Sum-of-Squares Factorization of `Q ψ = Tr(C(ψ)⁴)` (`Q_eq_quartic_sos`)**:
   ```
   Q ψ = ∑_{U ∈ F₂} ∑_{V ∈ F₂} ‖∑_{t ∈ F₂} ψ(3t + V - 2U) ψ(t) ψ(V - t) ψ(2t - V + 3U)‖²
   ```
   proved via an explicit invertible `4 × 4` linear change of variables over `𝔽₅`.

2. **The Fifth `Clifford(2, 5)` Quartic Invariant `cliffordE2 ψ`**:
   - Symmetric Weyl expectations `symmWeyl ψ (u, v) = χ(3 u·v) ⟨ψ | W_{u,v} | ψ⟩` satisfy:
     - `norm_symmWeyl_sq`: `‖symmWeyl ψ a‖² = weylPow ψ a`,
     - `symmWeyl_neg`: `symmWeyl ψ (-a) = star (symmWeyl ψ a)`.
   - `cliffordE2 ψ = (1/25) Re(∑_{a ∈ F₄} (symmWeyl ψ a)³ symmWeyl ψ (2a))` has zero imaginary part (`cliffordE2_im_eq_zero`) and satisfies the sharp universal bound
     - `abs_cliffordE2_le_purity`: `|cliffordE2 ψ| ≤ purity ψ`.

3. **Explicit `Sym⁴(ℂ²⁵)` Householder Involution Realizations**:
   - `O3 : F₂⁴ ≃ F₂⁴` (`y_i = 3(x₀+x₁+x₂+x₃) - x_i`) and `O1_k : F₂⁴ ≃ F₂⁴` (`3`-index Householder reflection fixing index `k`):
     - `inner_ket4_O3`: `⟨ψ^{⊗ 4} | O3 | ψ^{⊗ 4}⟩ = purity ψ`,
     - `inner_ket4_O1_3`: `⟨ψ^{⊗ 4} | O1_3 | ψ^{⊗ 4}⟩ = wignerM3 ψ`,
     - `inner_ket4_O2_3`: `⟨ψ^{⊗ 4} | O3 ∘ O1_3 | ψ^{⊗ 4}⟩ = cliffordE2 ψ`.

4. **All Four Exact `Sym⁴(ℂ²⁵)` Clifford Spectral Inequalities**:
   From the exact orthogonal decomposition `Sym⁴(ℂ²⁵) = P₄ ⊕ P_{++} ⊕ P_{+-} ⊕ P_{-+} ⊕ P_{--}` (`325 + 3250 + 7800 + 7800 + 1300 = 20475`), proves for every normalized state `ψ`:
   - `clifford_sym4_bound_pp`: `0 ≤ 1 + 4 * wignerM3 ψ + 4 * cliffordE2 ψ + purity ψ`,
   - `clifford_sym4_bound_pm`: `0 ≤ 1 - 4 * wignerM3 ψ - 4 * cliffordE2 ψ + purity ψ`,
   - `clifford_sym4_bound_mp`: `0 ≤ 1 + 4 * wignerM3 ψ - 4 * cliffordE2 ψ - purity ψ` (equivalently `purity ψ + 4 * cliffordE2 ψ - 4 * wignerM3 ψ ≤ 1`),
   - `clifford_sym4_bound_mm`: `0 ≤ 1 - 4 * wignerM3 ψ + 4 * cliffordE2 ψ - purity ψ` (equivalently `purity ψ - 4 * cliffordE2 ψ + 4 * wignerM3 ψ ≤ 1`, which becomes an exact equality on single-ququint states `D = 5` and yields `4 * (cliffordE2 ψ - wignerM3 ψ) ≥ purity ψ - 1`).
