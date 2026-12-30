import YangMillsTaylorTransfer
import Mathlib
namespace YangMillsAlternatingCuts
noncomputable section

/-- Magnetic and electric cuts act on opposite sides of the kinetic
square root. They are never commuted. -/
theorem two_cuts {A : Type*} [SeminormedRing A] (W L R : A) {a b : ℝ}
    (hl : ‖L‖≤1) (leakE : ‖W-L*W‖≤a) (leakM : ‖W-W*R‖≤b) :
    ‖W-L*W*R‖≤a+b := by
  have eqn : W-L*W*R=(W-L*W)+L*(W-W*R) := by rw [mul_sub,←mul_assoc]; abel
  rw [eqn]
  apply (norm_add_le _ _).trans
  apply add_le_add leakE
  exact (norm_mul_le L _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans leakM)

/-- Transfer powers at a physical time cost only their number of steps,
also when the two positive transfers have different spectral bases. -/
theorem physical_readout {A : Type*} [NormedRing A] [NormOneClass A]
    (S T : A) (n : ℕ) {δ : ℝ} (hs : ‖S‖≤1) (ht : ‖T‖≤1) (bd : ‖S-T‖≤δ) :
    ‖S^n-T^n‖ ≤ (n:ℝ)*δ :=
  (YangMillsTaylorTransfer.telescoping hs ht n).trans
    (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg _))

/-- A smaller-time heat reading bounded below by a fraction of the
actual input norm squared protects the quotient against normalization.
The later unperturbed heat reading lies between zero and the earlier one. -/
theorem heat_quotient {f g f' g' N a b c : ℝ} (hN : 0<N)
    (hc : a<c) (ha : 0≤a) (hb : 0≤b) (hg : 0≤g) (ord : g≤f)
    (floor : c*N≤f) (df : |f'-f|≤a*N) (dg : |g'-g|≤b*N) :
    |g'/f'-g/f| ≤ (a+b)/(c-a) := by
  have fp : 0<f := (mul_pos (ha.trans_lt hc) hN).trans_le floor
  have early : (c-a)*N ≤ f' := by linarith [(abs_le.mp df).1]
  have fp' := (mul_pos (sub_pos.mpr hc) hN).trans_le early
  have err : |g'-g-(g/f)*(f'-f)| ≤ (a+b)*N := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (div_nonneg hg fp.le)]
    have q := mul_le_mul_of_nonneg_right ((div_le_one fp).mpr ord) (abs_nonneg (f'-f))
    linarith only [q,df,dg]
  have same : g'/f'-g/f=(g'-g-(g/f)*(f'-f))/f' := by field_simp; ring
  rw [same,abs_div,abs_of_pos fp']
  apply (div_le_div_iff₀ fp' (sub_pos.mpr hc)).mpr
  have one := mul_le_mul_of_nonneg_right err (sub_nonneg.mpr hc.le)
  have two := mul_le_mul_of_nonneg_left early (add_nonneg ha hb)
  nlinarith only [one,two]

end
end YangMillsAlternatingCuts
