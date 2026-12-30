import Contact
import ListSpectral

/-! At any fixed failing state one may keep its spectrum and frame,
normalize the price to zero and make witness purity strictly below one.
Compare the identity shift of Li and Wang. No minimization over states
is required here. -/
noncomputable section
namespace Qutrit.FixedPrice
open Qutrit.CommonList

theorem fill_square (w : Spec) (r : ℝ) (h : total w = 1) :
    squareSum (fill w r) = (squareSum w+2*r+9*r^2)/(1+9*r)^2 := by
  have he (i : Fin 9) : (fill w r i)^2 =
      (w i^2 + 2*r*w i+r^2)/(1+9*r)^2 := by
    rw [fill,div_pow]
    congr 1;ring
  unfold squareSum
  unfold total at h
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,h,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]

theorem filled {V : Frame} {w : Spec} (hw : Actual V w) {r : ℝ} (hr : 0 < r) :
    Actual V (fill w r) ∧ StrictBlock V (fill w r) ∧ squareSum (fill w r) < 1 := by
  have ht : total w = 1 := hw.2.2.1
  have hs := fill_strict hw.2.2.2 hr
  have hp := unit_purity hw.1 ht hw.2.2.2
  refine ⟨⟨hw.1,fill_order hw.2.1 hr,fill_total ht hr,?_⟩,hs,?_⟩
  · obtain ⟨u,hu,hb⟩ := hs
    intro a b
    apply (hb a b).trans
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (sub_le_self _ hu.le) (Complex.normSq_nonneg _)
  · rw [fill_square _ _ ht,div_lt_iff₀ (by positivity : 0 < (1+9*r)^2)]
    linarith only [hp,hr,sq_nonneg r]

theorem at_zero {V : Frame} {w x : Spec} (hw : Actual V w) (ht : total x = 1)
    (hn : price x w < 0) :
    ∃ u, Actual V u ∧ StrictBlock V u ∧ squareSum u < 1 ∧ price x u = 0 := by
  obtain ⟨ha,hb,hc⟩ := filled hw (neg_pos.mpr hn)
  refine ⟨_,ha,hb,hc,?_⟩
  rw [fill_price,ht,one_mul,add_neg_cancel,zero_div]

theorem fixed_iff {x : Spec} (hx : Feasible x) (ht : total x = 1) :
    (¬ ASep x) ↔ ∃ V w, Actual V w ∧ StrictBlock V w ∧ squareSum w < 1 ∧ price x w = 0 := by
  constructor
  · intro hn
    obtain ⟨V,w,hv,ho,h₁,hb,hp⟩ := spectral_bad hx hn
    exact ⟨V,at_zero ⟨hv,ho,h₁,hb⟩ ht hp⟩
  · rintro ⟨V,w,ha,⟨ε,hε,hb⟩,_,hz⟩ h
    have hp : (∑ i, x i * (w i - ε)) < 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      change price x w - total x * ε < 0
      rw [hz,ht,one_mul,zero_sub]
      exact neg_neg_of_pos hε
    exact returns_bad ha.1 hb hp (h V ha.1)

theorem proximity {x w : Spec} (ht : total x = 1) (hw : total w = 1)
    (hz : price x w = 0) (hq : squareSum x ≤ 8001/64000)
    (hp : squareSum w ≤ 1) :
    999/1000 ≤ squareSum w ∧ distanceSq x w ≤ 1/1000 ∧
    ∀ j, |w j + 8*x j - 1| ≤ 32/1000 := by
  have he := slack_identity x w hw
  rw [ht,hz] at he
  have hn : 0 ≤ distanceSq x w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : distanceSq x w ≤ 1/1000 := by linarith only [he,hq,hp]
  refine ⟨by linarith only [he,hq,hn],h₁,?_⟩
  intro j
  have h : (w j+8*x j-1)^2 ≤ distanceSq x w := by
    unfold distanceSq
    simp only [ht,one_mul]
    exact Finset.single_le_sum (f := fun i => (w i+8*x i-1)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact h.trans (h₁.trans (by norm_num))

#print axioms fill_square
#print axioms filled
#print axioms at_zero
#print axioms fixed_iff
#print axioms proximity
end Qutrit.FixedPrice
