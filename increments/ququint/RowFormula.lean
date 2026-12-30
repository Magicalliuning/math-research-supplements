import HalfPlane

/-!
# A centered row identity
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintHalf
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open private QuquintShear.χ from Shear
noncomputable section

lemma rowFormula (ψ : F2 → ℂ) (u : F2) :
    row ψ u = 25 * ((C ψ u - 1/25)^2 + ∑ w ∈ S, ‖G ψ u w‖^2) := by
  have e (v) : (power ψ u v - 1/25)^2 =
      power ψ u v ^ 2 - (2/25)*power ψ u v + 1/625 := by ring
  have hr : (∑ v, power ψ u v) = 25 * C ψ u := by
    let g := fun x => star (ψ (x+u)) * ψ x
    have hg (v) : power ψ u v = ‖QuquintFrame.freq g v‖^2 := by
      unfold power QuquintFrame.freq
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold g
      ring
    simp_rw [hg]
    rw [QuquintFrame.parseval]
    simp [g,C,mul_pow]
  have hom (v) : power ψ u v ^ 2 = ‖QuquintFrame.freq (G ψ u) v‖^2 := by
    have hx : QuquintFrame.freq (G ψ u) v = (power ψ u v : ℂ) :=
      (power_expansion ψ u v).symm
    rw [hx,Complex.norm_real,Real.norm_of_nonneg (by unfold power; positivity)]
  have he : (∑ v, power ψ u v ^ 2) = 25 * (C ψ u^2 + ∑ w ∈ S, ‖G ψ u w‖^2) := by
    simp_rw [hom]
    rw [QuquintFrame.parseval, ← add_sum_erase _ _ (mem_univ (0:F2)), G_zero,
      Complex.norm_real,Real.norm_of_nonneg (by unfold C; positivity)]
    rfl
  unfold row
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hr,he,sum_const,card_univ,
    show Fintype.card F2 = 25 by simp [F2,ZMod.card],nsmul_eq_mul]
  ring

lemma window_iff (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    QuquintFrame.window ψ ↔
    (C ψ 0 - 1/13)^2 + (∑ u ∈ S, (C ψ u - 1/26)^2) < 6/105625 := by
  have m : (∑ u ∈ S, C ψ u) = 1-C ψ 0 :=
    (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 ψ hn).1
  have hm (t : ℝ) : (∑ x ∈ S, (C ψ x - t)^2) =
      (∑ x ∈ S, C ψ x ^ 2) - 2*t*(1-C ψ 0) + 24*t^2 := by
    have hx (x) : (C ψ x - t)^2 = C ψ x ^ 2 - 2*t*C ψ x + t^2 := by ring
    simp_rw [hx]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum, m, sum_const, sizeS,nsmul_eq_mul]
    norm_num
  change 25/24 * (C ψ 0 - 1/13)^2 + (∑ x ∈ S, (C ψ x - (1-C ψ 0)/24)^2) <
    6/105625 ↔ _
  rw [hm,hm]
  ring_nf
end
end QuquintHalf
