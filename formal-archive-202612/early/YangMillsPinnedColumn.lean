import Mathlib

namespace YangMillsPinnedColumn
open Finset
noncomputable section

/-- The denominator of the single-site Poincaré bound includes every
unrestricted boundary neighbor with the worst possible scalar product. -/
theorem cap_row {m : ℝ} (hm : 29/10 ≤ m) (d : Fin 3) :
    0 < m-(2-(d:ℝ)) ∧ (d:ℝ)/(m-(2-(d:ℝ))) ≤ 7/10 := by
  have hd : (d:ℝ) ≤ 2 := by exact_mod_cast (show d.val ≤ 2 by omega)
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have pos : 0 < m-(2-(d:ℝ)) := by linarith
  exact ⟨pos,(div_le_iff₀ pos).mpr (by linarith)⟩

/-- Nearest-neighbor conditional-transport inequalities propagate a
boundary perturbation one step at a time. An update is needed at
sites strictly beyond the perturbed left boundary. -/
theorem propagate (v : ℕ → ℝ) {q M : ℝ} (hq : 0 ≤ q) (n : ℕ)
    (cap : ∀ j ≤ n, v j ≤ M)
    (step : ∀ j, 0 < j → j ≤ n → v j ≤ q*max (v (j-1)) (v (min (j+1) n))) :
    ∀ k ≤ n, ∀ j, k ≤ j → j ≤ n → v j ≤ q^k*M := by
  intro k
  induction k with
  | zero => intro _ j _ hj; simpa using cap j hj
  | succ k ih =>
    intro hk j hj hjn
    have ha := ih (by omega) (j-1) (by omega) (by omega)
    have hb := ih (by omega) (min (j+1) n) (by omega) (by omega)
    exact (step j (by omega) hjn).trans <| (mul_le_mul_of_nonneg_left (max_le ha hb) hq).trans_eq (by ring)

/-- A uniform small probability for leaving the truncated path makes
the error in a log cross ratio small for arbitrary endpoint fields. -/
theorem restore {l₁ l₂ l₃ l₄ t₁ t₂ t₃ t₄ δ a : ℝ}
    (b₁ : l₁-t₁ ∈ Set.Icc 0 δ) (b₂ : l₂-t₂ ∈ Set.Icc 0 δ)
    (b₃ : l₃-t₃ ∈ Set.Icc 0 δ) (b₄ : l₄-t₄ ∈ Set.Icc 0 δ)
    (core : |t₁+t₂-t₃-t₄| ≤ a) : |l₁+l₂-l₃-l₄| ≤ a+2*δ := by
  rcases abs_le.mp core with ⟨x,y⟩
  exact abs_le.mpr ⟨by linarith [b₁.1,b₂.1,b₃.2,b₄.2],by linarith [b₁.2,b₂.2,b₃.1,b₄.1]⟩

/-- One bad block among a family forces a bad plaquette in its list.
Summing the exponential bounds over one witness per block gives this
finite counting factor. -/
theorem witness_cost {R p : ℝ} {k : ℕ} (Rpos : 0 ≤ R) (hp : 0 ≤ p) (ε : ℝ)
    (choice : ε ≤ R^k*p^k) (small : R*p ≤ Real.exp (-R)) :
    ε ≤ Real.exp (-R*(k:ℝ)) := by
  rw [←mul_pow] at choice
  exact choice.trans ((pow_le_pow_left₀ (mul_nonneg Rpos hp) small k).trans_eq (by rw [←Real.exp_nat_mul]; congr 1; ring))

end
end YangMillsPinnedColumn
