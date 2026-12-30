import Deficit

/-!
# From a row deficit to its entire Weyl spectrum
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The finite Fourier calculation follows @longvvy's fourth-moment argument
in https://github.com/lefttosolve2/open-math-agents/pull/388642.
-/
open private QuquintShear.χ QuquintShear.chi_zero QuquintShear.norm_chi
  QuquintShear.chi_add QuquintShear.star_chi QuquintShear.dot_sub_right
  QuquintShear.mul_star_eq_norm_sq from Shear
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

namespace QuquintDeficit
noncomputable section

def power (ψ : F2 → ℂ) (u v : F2) :=
  ‖∑ x : F2, star (ψ (x+u)) * ω ^ (dot v x).val * ψ x‖^2

lemma power_expansion (ψ : F2 → ℂ) (u v : F2) :
    (power ψ u v : ℂ) = ∑ w, G ψ u w * QuquintShear.χ (dot v w) := by
  unfold power
  rw [← QuquintShear.mul_star_eq_norm_sq, star_sum, sum_mul]
  calc
    _ = ∑ x, ∑ y, star (ψ (x+u)) * ψ x * (ψ (y+u) * star (ψ y)) *
          QuquintShear.χ (dot v (x-y)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change star (ψ (x+u)) * QuquintShear.χ (dot v x) * ψ x *
        star (star (ψ (y+u)) * QuquintShear.χ (dot v y) * ψ y) = _
      rw [QuquintShear.dot_sub_right, sub_eq_add_neg, QuquintShear.chi_add,
        star_mul, star_mul, QuquintShear.star_chi, star_star]
      ring
    _ = ∑ y, ∑ w, star (ψ (y+w+u)) * ψ (y+w) * (ψ (y+u) * star (ψ y)) *
          QuquintShear.χ (dot v w) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
      simp only [Equiv.subRight_apply,add_sub_cancel]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm

lemma G_zero (ψ : F2 → ℂ) (u : F2) : G ψ u 0 = (C ψ u : ℂ) := by
  unfold C G
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [add_zero, Complex.ofReal_mul, ← QuquintShear.mul_star_eq_norm_sq,
    ← QuquintShear.mul_star_eq_norm_sq]
  ring

theorem band (ψ : F2 → ℂ) (u v : F2) :
    d ψ u ≤ power ψ u v ∧ power ψ u v ≤ 2 * C ψ u - d ψ u := by
  have h : |power ψ u v - C ψ u| ≤ ∑ w ∈ S, ‖G ψ u w‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, power_expansion,
      ← add_sum_erase _ _ (mem_univ (0 : F2)), G_zero,
      show dot v 0 = 0 by simp [dot], QuquintShear.chi_zero, mul_one, add_sub_cancel_left]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun w _ =>
      by rw [norm_mul, QuquintShear.norm_chi, mul_one])
  rw [abs_le] at h
  unfold d
  constructor <;> linarith

theorem violated (ψ : F2 → ℂ) (hn : IsNormalized ψ) (bad : purity ψ < 49/625) :
    let M := 625/48 * (49/625 - purity ψ + residual ψ)
    0 < M ∧ ∃ u ∈ S, M ≤ d ψ u ∧
      (∀ v, M ≤ power ψ u v ∧ power ψ u v ≤ 2*C ψ u - M) ∧
      (∀ v w, 2*M ≤ power ψ u v + power ψ (u+u) w ∧
              power ψ u v + power ψ (u+u) w ≤ 2*(C ψ u + C ψ (u+u)) - 2*M) := by
  intro M
  have pos : 0 < M := by unfold M; linarith only [bad,residual_nonneg ψ]
  obtain ⟨u,hu,hd,hp⟩ := deficitPair ψ hn
  change M ≤ d ψ u at hd
  change 2*M ≤ d ψ u + d ψ (u+u) at hp
  refine ⟨pos,u,hu,hd,?_,?_⟩
  · intro v
    obtain ⟨h₁,h₂⟩ := band ψ u v
    constructor <;> linarith
  · intro v w
    obtain ⟨h₁,h₂⟩ := band ψ u v
    obtain ⟨h₃,h₄⟩ := band ψ (u+u) w
    constructor <;> linarith

end
end QuquintDeficit
