import Physical

/-!
# Each relaxed block fails the rank condition of genuine complex phases
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

def project (z : F2 → ℂ) : (F2 → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun f := (∑ x, f x, ∑ x, (z x).re * f x, ∑ x, (z x).im * f x)
  map_add' a b := by simp [mul_add, sum_add_distrib]
  map_smul' c a := by simp [mul_left_comm, mul_sum]

theorem nonphysical (u w : F2) (z : F2 → ℂ) : model u w ≠ realGram z := by
  intro h
  have inj : Function.Injective (project z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    change (∑ x, f x, ∑ x, (z x).re * f x, ∑ x, (z x).im * f x) = (0,0,0) at hf
    simp only [Prod.mk.injEq] at hf
    have zero : form (model u w) f = 0 := by
      rw [h,realGramForm,hf.2.1,hf.2.2]
      norm_num
    have eq : form (model u w) f = form (Y hot u w) f / (25+hot)^4 := by
      unfold form model
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    have hh := range_hot.1
    rw [eq,div_eq_zero_iff] at zero
    have hy := zero.resolve_right (by positivity)
    have bound := centered hot range_hot.1 range_hot.2 u w f hf.1
    funext x
    have hx : f x ^ 2 ≤ ∑ y, f y ^ 2 :=
      single_le_sum (f := fun y => f y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    change f x = 0
    nlinarith only [hy,hx,bound,sq_nonneg (f x)]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_prod] at dim
  norm_num [F2,ZMod.card] at dim

theorem no_state (z : F2 → ℂ) (u w : F2) : model u w ≠ physical z u w :=
  nonphysical u w (phaseTerm z u w)

theorem failure :
    ¬ (∀ p M, Relaxed p M → 1/25 < C p 0 → C p 0 < 37/325 → V p < Dgap p →
      Dgap p ≤ V p + E M) := by
  intro h
  obtain ⟨a,_,b,c,d,e,f,g⟩ := separation
  exact g.not_ge (h _ _ a b c (by linarith only [d,f]))

end
end QuquintRelaxation
