import Units
/-! Arbitrarily small positive split coordinates on 17u²-4v²=16.
This proves the arithmetic step. The coordinates refer to no graph here. -/
namespace HalfUnits
open Real

theorem negative_norm (L : ℝ) (hL : 0 < L) :
    ∃ (n : ℕ) (A B : ℤ),
      0 < (A:ℝ) ∧ 0 < (B:ℝ) ∧ L * A < 2^n ∧
      17*(B:ℝ)^2 = ((2:ℝ)^n)^2 + (A:ℝ)^2 := by
  let p := 4 + √17
  have hp : 0 < p := by unfold p; positivity
  have hs : (√17)^2 = 17 := sq_sqrt (by norm_num)
  have hpinv : p⁻¹ = √17 - 4 := by
    apply inv_eq_of_mul_eq_one_right
    unfold p
    linarith only [hs]
  have hz : 0 < log (1+1/L) := log_pos (by linarith [one_div_pos.mpr hL])
  obtain ⟨r,hr,hlo,hhi⟩ := logs_dense.exists_between
    (show -log p < log (1+1/L) - log p by linarith)
  obtain ⟨n,a,b,h,k⟩ := hr
  let A : ℤ := 4*a+17*b
  let B : ℤ := a+4*b
  let u : ℝ := 2^n
  let t := r+log p
  have ht : 0 < t := by unfold t; linarith
  have hu : 0 < u := by unfold u; positivity
  have hlt : exp t < 1+1/L := by
    rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp]
    unfold t
    linarith
  have ha : exp t * u = A + B*√17 := by
    unfold t u
    rw [exp_add,exp_log hp,mul_right_comm,h]
    unfold A B p
    push_cast
    linear_combination (b:ℝ)*hs
  have hb : exp (-t) * u = B*√17 - A := by
    unfold t u
    rw [neg_add,exp_add,exp_neg (log p),exp_log hp,hpinv,mul_right_comm,k]
    unfold A B
    push_cast
    linear_combination -(b:ℝ)*hs
  have hA : 0 < (A:ℝ) := by
    linarith only [ha,hb,mul_lt_mul_of_pos_right (exp_lt_exp.mpr
      (show -t < t by linarith)) hu]
  have hb' : 0 < (B:ℝ) * √17 := by
    linarith only [hA,hb,mul_pos (exp_pos (-t)) hu]
  have hB := pos_of_mul_pos_left hb' (sqrt_nonneg 17)
  have norm : (B*√17 : ℝ)^2 = u^2+(A:ℝ)^2 := by
    have hm : (exp t*u)*(exp (-t)*u) = u^2 := by
      rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,one_mul,sq]
    rw [ha,hb] at hm
    linarith only [hm]
  have hu' : u ≤ B*√17 := by nlinarith only [norm,hu,hb',sq_nonneg (A:ℝ)]
  refine ⟨n,A,B,hA,hB,?_,?_⟩
  · have hsmall : (A:ℝ) < u/L := by
      linarith only [ha,hu',mul_lt_mul_of_pos_right hlt hu,
        show (1/L)*u = u/L by ring]
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hsmall
  · rw [mul_pow,hs,mul_comm] at norm
    exact norm

theorem small_points : ∀ M : ℕ, ∃ h x y : ℕ, 0 < y ∧ M*y < 2^h ∧ x < 2^h ∧
    17*x^2 = 16*(2^h)^2 + 4*y^2 := by
  intro M
  obtain ⟨n,A,B,hA,hB,hs,hn⟩ := negative_norm (8*(M+1)) (by positivity)
  have ai : 0 < A := by exact_mod_cast hA
  have bi : 0 < B := by exact_mod_cast hB
  have ae : (A.toNat:ℝ) = A := by rw [← Int.cast_natCast,Int.toNat_of_nonneg ai.le]
  have be : (B.toNat:ℝ) = B := by rw [← Int.cast_natCast,Int.toNat_of_nonneg bi.le]
  have h8 : 8*(A:ℝ) < 2^n := by nlinarith [show 0 ≤ (M:ℝ)*A by positivity]
  have hsq := mul_self_lt_mul_self (by positivity) h8
  have h4 : 4*(B:ℝ) < 2^n := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0:ℝ) ≤ 2^n by positivity) h
    nlinarith only [hn,hsq,hh,sq_nonneg (A:ℝ)]
  refine ⟨n,4*B.toNat,2*A.toNat,by omega,?_,?_,?_⟩
  · have ht : (M:ℝ) * (2*A.toNat) < 2^n := by
      rw [ae]
      nlinarith [show 0 ≤ (M:ℝ)*A by positivity]
    exact_mod_cast ht
  · rw [← be] at h4
    exact_mod_cast h4
  · have he : 17*(4*(B.toNat:ℝ))^2 = 16*(2^n)^2 + 4*(2*(A.toNat:ℝ))^2 := by
      rw [be,ae]
      linarith only [hn]
    exact_mod_cast he

#print axioms small_points
end HalfUnits
