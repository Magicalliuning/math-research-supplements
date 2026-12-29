import Stability
import Seventeen

/-!
# An all-phase open neighbourhood of the seventeen-site family
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintStability
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintMinimum QuquintCoarse Finset
noncomputable section

theorem matchPhase (ψ : F2 → ℂ) :
    ∃ a : F2 → ℂ, (∀ x, ‖a x‖ = ‖plus x‖) ∧
      mass (a-ψ) = ∑ x, (‖plus x‖-‖ψ x‖)^2 := by
  let ξ := fun x => if ψ x = 0 then (1:ℂ) else ψ x / (‖ψ x‖:ℂ)
  have hu (x) : ‖ξ x‖ = 1 := by
    by_cases e : ψ x = 0
    · simp [ξ,e]
    · simp only [ξ,if_neg e,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr e)]
  have he (x) : ψ x = (‖ψ x‖:ℂ)*ξ x := by
    by_cases e : ψ x = 0
    · simp [e]
    · simp only [ξ,if_neg e,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e))]
  let a := fun x => (‖plus x‖:ℂ)*ξ x
  refine ⟨a,fun x => ?_,?_⟩
  · unfold a
    rw [norm_mul,hu,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_one]
  refine sum_congr rfl fun x _ => ?_
  have sub : (a-ψ) x = ((‖plus x‖-‖ψ x‖ : ℝ):ℂ)*ξ x := by
    rw [Pi.sub_apply,Complex.ofReal_sub,sub_mul,← he]
  rw [sub,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem stable (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hd : (∑ x, (‖plus x‖-‖ψ x‖)^2) ≤ (1/7000:ℝ)^2) :
    49/625 + 1/1000000 < purity ψ := by
  obtain ⟨a,ha,he⟩ := matchPhase ψ
  obtain ⟨hna,hp⟩ := QuquintSOS.all_phases a ha
  have h := transfer a ψ hna hn (3/200) (by norm_num)
  rw [he] at h
  linarith only [hp,h,hd]

end
end QuquintStability
