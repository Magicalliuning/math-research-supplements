import Mathlib

namespace YangMillsKineticBuffer
open MeasureTheory Finset Filter
noncomputable section

/-- The squared-character expansion at time 2 pays for the entire spectral
tail. At later times only the largest nonconstant multiplier remains. -/
theorem spectral_buffer (w b : ℕ → ℝ) {a A : ℝ} (ha : 0 ≤ a) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ a)
    (hi : Summable (fun j => w j*b j^2)) (budget : (∑' j, w j*b j^2) ≤ A) (s : ℕ) :
    Summable (fun j => w j*b j^(s+2)) ∧ (∑' j, w j*b j^(s+2)) ≤ a^s*A := by
  have lew (j) : w j*b j^(s+2) ≤ a^s*(w j*b j^2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb j).1 (hb j).2 s)
      (mul_nonneg (hw j) (sq_nonneg (b j)))]
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) (pow_nonneg (hb j).1 _)) lew (hi.mul_left (a^s))
  refine ⟨hs,?_⟩
  exact ((hs.tsum_le_tsum lew (hi.mul_left _)).trans_eq (tsum_mul_left)).trans
    (mul_le_mul_of_nonneg_left budget (pow_nonneg ha _))

/-- Product slice after a site gauge average. Each factor is a nonnegative
one-link return kernel. The comparison holds for all endpoints. -/
theorem product_buffer {I : Type*} [Fintype I] (p : I → ℝ) {δ : ℝ} (d0 : 0 ≤ δ)
    (hp : ∀ i, 0 ≤ p i) (near : ∀ i, |p i-1| ≤ δ) :
    |(∏ i, p i)-1| ≤ Real.exp (Fintype.card I*δ)-1 := by
  have hi := Finset.prod_le_prod (s := (univ : Finset I)) (fun i _ => hp i)
    (g := fun _ => 1+δ) (fun i _ => by linarith [(abs_le.mp (near i)).2])
  have top : (1+δ)^(Fintype.card I) ≤ Real.exp (Fintype.card I*δ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
  have low (s : Finset I) : 1-(s.card:ℝ)*δ ≤ ∏ i ∈ s, p i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      rw [prod_insert hs,card_insert_of_notMem hs,Nat.cast_add_one]
      by_cases dsmall : (s.card:ℝ)*δ ≤ 1
      · have m := mul_le_mul_of_nonneg_left ih (hp i)
        have q := mul_le_mul_of_nonneg_right (abs_le.mp (near i)).1 (sub_nonneg.mpr dsmall)
        nlinarith [mul_nonneg (show 0 ≤ (s.card:ℝ) by positivity) (sq_nonneg δ)]
      · have pr := Finset.prod_nonneg (s := s) (fun i _ => hp i)
        nlinarith [mul_nonneg (hp i) pr]
  have h := low (univ : Finset I)
  simp only [card_univ] at h
  simp only [prod_const,card_univ] at hi
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp ((Fintype.card I:ℝ)*δ)],by linarith [hi.trans top]⟩

/-- Elementary pigeonhole step on the gaps between occupied time layers. -/
theorem empty_arc {n k : ℕ} (steps : Fin (k+1) → ℕ) (total : n ≤ ∑ j, steps j) :
    ∃ j, n ≤ (k+1)*steps j := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (k+1)))) univ_nonempty
    (fun j _ => h j)
  simp only [← mul_sum, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  nlinarith [Nat.mul_le_mul_left (k+1) total]

/-- Splits the physical exponent between the return-kernel suppression
and growth in perturbation order. Uniform for all orders meeting the bounds. -/
theorem exponent_budget {u t κ h b n P : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hk : 0 < κ) (hn : 0 < n) (order : n*t ≤ κ*u) (arc : u^2 ≤ n*h)
    (scale : 0 < b) (coef : P ≤ n*t) (margin : 2*b*κ^2 ≤ t) :
    P - h/b ≤ -(t/(2*b*κ))*u := by
  have b1 : κ*u*h ≥ t*u^2 := by
    have hp : 0 ≤ h := by by_contra! neg; nlinarith [mul_neg_of_pos_of_neg hn neg,sq_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_right order hp,mul_le_mul_of_nonneg_left arc ht.le]
  have hlarge : t*u ≤ κ*h := by
    apply (mul_le_mul_iff_right₀ hu).mp
    nlinarith
  have mp := mul_le_mul_of_nonneg_right margin hu.le
  have ub := mul_le_mul_of_nonneg_right (coef.trans order) (show 0 ≤ 2*b*κ by positivity)
  field_simp [ne_of_gt scale,ne_of_gt hk]
  nlinarith
end
end YangMillsKineticBuffer
