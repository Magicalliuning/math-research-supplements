import HalfPlane

/-!
# A transfer estimate about the universal Parseval floor
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit QuquintHalf
open QuquintMinimum Finset
open private QuquintShear.norm_omega from Shear
namespace QuquintStability
noncomputable section

lemma overlap_sq (a b : F2 → ℂ) (u v) :
    ‖amp a b u v‖^2 ≤ mass a * mass b := by
  have h : ‖amp a b u v‖ ≤ ∑ x, ‖a (x+u)‖ * ‖b x‖ := by
    unfold amp
    apply (norm_sum_le _ _).trans_eq
    simp only [norm_mul,norm_star,norm_pow,QuquintShear.norm_omega,one_pow,mul_one]
  have he : (∑ x, ‖a (x+u)‖^2) = mass a :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ (fun x => ‖a (x+u)‖) (fun x => ‖b x‖)).trans_eq
      (congrArg (fun t => t*mass b) he))

lemma variation (a b : F2 → ℂ) (ha : IsNormalized a) (hb : IsNormalized b)
    (u v : F2) :
    (power a u v - power b u v)^2 ≤ 8*mass (a-b)*(power a u v + power b u v) := by
  have h : amp a a u v - amp b b u v = amp (a-b) a u v + amp b (a-b) u v := by
    unfold amp
    rw [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.sub_apply,star_sub]; ring
  have h1 := overlap_sq (a-b) a u v
  have h2 := overlap_sq b (a-b) u v
  rw [show mass a = 1 from ha,mul_one] at h1
  rw [show mass b = 1 from hb,one_mul] at h2
  have inc : (‖amp a a u v‖ - ‖amp b b u v‖)^2 ≤ 4*mass (a-b) := by
    have e := abs_norm_sub_norm_le (amp a a u v) (amp b b u v)
    rw [h] at e
    have k := pow_le_pow_left₀ (abs_nonneg _) (e.trans (norm_add_le _ _)) 2
    rw [sq_abs] at k
    nlinarith only [k,h1,h2,sq_nonneg (‖amp (a-b) a u v‖-‖amp b (a-b) u v‖)]
  let x := ‖amp a a u v‖
  let y := ‖amp b b u v‖
  change (x^2-y^2)^2 ≤ 8 * mass (a-b) * (x^2+y^2)
  calc
    _ = (x-y)^2*(x+y)^2 := by ring
    _ ≤ (4*mass (a-b)) * (2*(x^2+y^2)) := by
      apply mul_le_mul inc _ (sq_nonneg _) (by unfold mass; positivity)
      nlinarith [sq_nonneg (x-y)]
    _ = _ := by ring

def energyAt (a : F2 → ℂ) (u v : F2) :=
  W a u v - if u=0 ∧ v=0 then W a 0 0 else 0

lemma totalAt (a : F2 → ℂ) (ha : IsNormalized a) :
    (∑ u, ∑ v, energyAt a u v) = 25*(purity a-1/13) := by
  have he (u : F2) : (∑ v : F2, if u=0 ∧ v=0 then W a 0 0 else 0) =
      if u=0 then W a 0 0 else 0 := by
    by_cases hu : u=0 <;> simp [hu]
  unfold energyAt
  simp_rw [sum_sub_distrib,he]
  rw [sum_ite_eq',if_pos (mem_univ _)]
  have t := total_eq a ha
  unfold total at t
  linarith

lemma young (t x y : ℝ) :
    t*(x-1/26)^2 ≤ (t+1)*(t*(y-1/26)^2 + (x-y)^2) := by
  nlinarith only [sq_nonneg (x-y-t*(y-1/26))]

theorem transfer (a b : F2 → ℂ) (ha : IsNormalized a) (hb : IsNormalized b)
    (t : ℝ) (ht : 0 < t) :
    t*(purity a - 1/13) ≤ (t+1)*(t*(purity b-1/13) + 16*mass (a-b)) := by
  have rowBound (u v) :
      t*energyAt a u v ≤ (t+1)*(t*energyAt b u v +
        8*mass (a-b)*(power a u v + power b u v)) := by
    by_cases h : u=0 ∧ v=0
    · rcases h with ⟨rfl,rfl⟩
      simp only [energyAt, if_true, and_self, sub_self,mul_zero,zero_add]
      unfold power mass
      positivity
    · simp only [energyAt,if_neg h,sub_zero]
      exact (young t (power a u v) (power b u v)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (variation a b ha hb u v)) (by positivity))
  have hx := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => rowBound u v
  simp only [sum_add_distrib,← mul_sum, totalAt a ha,totalAt b hb,massPower a ha,massPower b hb] at hx
  linarith only [hx]

end
end QuquintStability
