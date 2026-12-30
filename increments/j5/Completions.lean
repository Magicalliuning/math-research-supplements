import NegativeTriple

/-! Uniform completion for three leading increments. This uses the full
negative mass from the third entry onward, corresponding to the effect
version PB of Li–Wang's note 99d04970. -/
noncomputable section
open Matrix
namespace Qutrit.TailSix
open U117 U126

def FixedFour (a b d : ℝ) (x : Spec) : Prop :=
  Antitone x ∧ x 0 = 1+a ∧ x 1 = 1+b ∧ x 2 = 1+d ∧ x 8 = 1

theorem completion_psd {a b d : ℝ} (hf : Feasible (triple a b d))
    {x : Spec} (ho : Antitone x) (hx : x 0 = 1+a) (hy : x 1 = 1+b) (hw : x 2 = 1+d) (hz : x 8 = 1)
    {i j : Fin 9} (hi : 1 ≤ i) :
    (H x i j).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  let u : V := fun k => |z k|
  have h := (psd_iff hf.2.2.1.1).mp hf.2.2.1 u
  rw [gram] at h
  unfold u at h
  rw [sq_abs,sq_abs,sq_abs] at h
  have hg (k : Fin 9) : 1 ≤ x k := by rw [← hz]; exact ho (Fin.le_last k)
  have h4 := ho (show (2 : Fin 9) ≤ 4 by decide)
  have h7 := ho (show (0 : Fin 9) ≤ 7 by decide)
  have hi' := ho hi
  have hp (p q r s : ℝ) (hp : 0 ≤ p) (hq : p ≤ q) :
      p*r*s ≤ q * |r| * |s| := by
    rw [mul_assoc,mul_assoc,← abs_mul]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
      (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  have hp1 := hp (x 0 - x 7) a (z 0) (z 1) (sub_nonneg.mpr h7) (by linarith [hg 7])
  have hp2 := hp (x 1 - x i) b (z 0) (z 2) (sub_nonneg.mpr hi') (by linarith [hg i])
  have hp3 := hp (x 2 - x 4) d (z 1) (z 2) (sub_nonneg.mpr h4) (by linarith [hg 4])
  have he : z ⬝ᵥ (H x i j *ᵥ z) = 2*(x 8*z 0^2 + x j*z 1^2 + x 3*z 2^2 -
      (x 0-x 7)*z 0*z 1 - (x 1-x i)*z 0*z 2 - (x 2-x 4)*z 1*z 2) := by
    simp [H,mulVec,dotProduct,Fin.sum_univ_succ]; ring!
  rw [he,hz]
  linarith only [h,hp1,hp2,hp3,mul_le_mul_of_nonneg_right (hg j) (sq_nonneg (z 1)),
    mul_le_mul_of_nonneg_right (hg 3) (sq_nonneg (z 2))]

theorem all_pencils {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d) :
    (∀ x, FixedFour a b d x → Feasible x) ↔ a^2+b^2+d^2+a*b*d ≤ 4 := by
  rw [← triple_test ha hb hd]
  constructor
  · intro h
    apply h
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    apply sorted <;> norm_num [triple] <;> linarith
  · rintro hf x ⟨ho,hx,hy,hw,hz⟩
    exact ⟨ho,fun i => (show 0 ≤ x 8 by linarith).trans (ho (Fin.le_last i)),
      completion_psd hf ho hx hy hw hz (by decide),
      completion_psd hf ho hx hy hw hz (by decide)⟩

def loss (w : Spec) : ℝ := tailLoss w - negPart w 1

def tail (w : Spec) (i : Fin 9) : ℝ :=
  if i = 0 ∨ i = 1 then 0 else negPart w i

theorem loss_sum (w : Spec) : loss w = ∑ i, tail w i := by
  have he (i : Fin 9) :
      tail w i = tailWeight w i - (if i = 1 then negPart w 1 else 0) := by
    by_cases hi : i = 1
    · simp [tail,tailWeight,hi]
    simp [tail,tailWeight,hi]
  simp only [loss,tailLoss,he,Finset.sum_sub_distrib]
  simp

theorem third_neg {w : Spec} (ho : Monotone w) (hl : 0 < loss w) : w 2 < 0 := by
  by_contra! h
  have he (i : Fin 9) : tail w i = 0 := by
    unfold tail
    split
    · rfl
    · have hn := h.trans (ho (by omega : (2 : Fin 9) ≤ i))
      exact max_eq_left (neg_nonpos.mpr hn)
  simp [loss_sum,he] at hl

def charge (a b d : ℝ) (w : Spec) (i : Fin 9) : ℝ :=
  (if i = 0 then a*w 0 else 0) + (if i = 1 then b*w 1 else 0) - d*tail w i

theorem total_charge (a b d : ℝ) (w : Spec) :
    ∑ i, charge a b d w i = a*w 0 + b*w 1 - d*loss w := by
  simp [charge,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,loss_sum]

theorem lower_price {a b d : ℝ} {x : Spec} (hf : FixedFour a b d x) (w : Spec) :
    total w + a*w 0 + b*w 1 - d*loss w ≤ price x w := by
  obtain ⟨ho,h0,h1,h2,h8⟩ := hf
  rw [show total w + a*w 0 + b*w 1 - d*loss w =
      total w + (a*w 0 + b*w 1 - d*loss w) by ring,← total_charge,total,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i; simp [charge,tail,h0]; linarith
  by_cases hj : i = 1
  · subst i; simp [charge,tail,h1]; linarith
  have htop : x i ≤ 1+d := (ho (by omega : (2 : Fin 9) ≤ i)).trans_eq h2
  have hbot : 1 ≤ x i := h8.symm.trans_le (ho (Fin.le_last i))
  simp only [charge,tail,hi,hj,or_self,if_false,negPart]
  rcases le_total 0 (w i) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right hbot h]
  · rw [max_eq_right (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonpos_right htop h]

#print axioms all_pencils
#print axioms lower_price
end Qutrit.TailSix
