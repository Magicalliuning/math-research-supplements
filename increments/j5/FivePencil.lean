import FiveTail
/-! Exact scalar feasibility of the spectrum with its last five
entries equal. The top four increments need not be tied in pairs. -/
noncomputable section
open Matrix
namespace Qutrit.FiveTail
open TailSix

def fourthTest (x : Spec) : ℝ :=
  let a := increment x 0
  let b := increment x 1
  let d := increment x 2
  let e := increment x 3
  (1+e)*a^2+b^2+d^2+a*b*d-4*(1+e)

theorem scalar {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∀ p q r : ℝ, a*p*q + b*p*r + d*q*r ≤ p^2+q^2+(1+e)*r^2) ↔
      (1+e)*a^2+b^2+d^2+a*b*d ≤ 4*(1+e) := by
  have ht : 0 < 1+e := by linarith
  constructor
  · intro h
    have hl : a ≤ 2 := by linarith [h 1 1 0]
    have h4 : 0 ≤ 4-a^2 := by nlinarith
    rcases h4.eq_or_lt with hz|hp
    · have heq : a = 2 := by nlinarith
      have hh := h (1+e) (1+e) ((b+d)/2)
      rw [heq] at hh ⊢
      have hs : (b+d)^2 ≤ 0 := by
        apply le_of_mul_le_mul_left _ ht
        linarith only [hh]
      linarith
    apply le_of_mul_le_mul_left _ hp
    linarith only [h (2*b+a*d) (2*d+a*b) (4-a^2)]
  · intro h p q r
    have hm := mul_nonneg (mul_nonneg ha hb) hd
    have h4 : 0 ≤ 4-a^2 := by
      apply nonneg_of_mul_nonneg_right _ ht
      linarith only [h,hm,sq_nonneg b,sq_nonneg d]
    rcases h4.eq_or_lt with hz|hp
    · have heq : a = 2 := by nlinarith
      rw [heq] at h hm ⊢
      have h1 : b = 0 := by nlinarith [sq_nonneg d]
      have h2 : d = 0 := by nlinarith
      rw [h1,h2]
      linarith only [sq_nonneg (p-q),mul_nonneg ht.le (sq_nonneg r)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_nonneg hp.le (sq_nonneg (2*p-a*q-b*r)),
      sq_nonneg ((4-a^2)*q-(2*d+a*b)*r),mul_nonneg (sub_nonneg.mpr h) (sq_nonneg r)]

theorem fourth_gram (x : Spec) (hp : 0 < x 8) (z : Qutrit.V) :
    quad (H (flat x) 5 6) z =
      2*x 8 * (z 0^2+z 1^2+(1+increment x 3)*z 2^2 -
        (increment x 0*z 0*z 1 + increment x 1*z 0*z 2 + increment x 2*z 1*z 2)) := by
  norm_num [quad,Matrix.mulVec,dotProduct,H,flat,increment,Fin.sum_univ_succ,Fin.lt_def]
  field_simp
  ring!

theorem fourth_iff {x : Spec} (ho : Antitone x) (hp : 0 < x 8) :
    Feasible (flat x) ↔ fourthTest x ≤ 0 := by
  have hnn (i : Fin 9) : 0 ≤ increment x i := by
    rw [increment,sub_nonneg,← inv_mul_cancel₀ hp.ne']
    exact mul_le_mul_of_nonneg_left (ho (Fin.le_last _)) (inv_pos.mpr hp).le
  have ht : 0 < 2*x 8 := by positivity
  have he : H (flat x) 6 5 = H (flat x) 5 6 := by norm_num [H,flat,Fin.lt_def]
  rw [fourthTest,sub_nonpos,← scalar (hnn 0) (hnn 1) (hnn 2) (hnn 3)]
  constructor
  · intro h p q r
    have hz : 0 ≤ quad (H (flat x) 5 6) ![p,q,r] :=
      (psd_iff (H_symm ..)).mp h.2.2.1 _
    rw [fourth_gram x hp] at hz
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz ht)
  · intro h
    have hm : (H (flat x) 5 6).PosSemidef := by
      apply (psd_iff (H_symm ..)).mpr
      intro z
      change 0 ≤ quad _ _
      rw [fourth_gram x hp]
      exact mul_nonneg ht.le (sub_nonneg.mpr (h _ _ _))
    have hg := flat_completion ho
    exact ⟨hg.1,fun i => (hp.le.trans_eq hg.2.2.symm).trans (hg.1 (Fin.le_last i)),hm,
      he.symm ▸ hm⟩

theorem scalar_reduction :
    DensityQuestion ↔ OnFace (fun x => x 4 = x 8) ∧
      (∀ x, Feasible x → Residual x → 0 < fourthTest x → ASep x) := by
  rw [reduction]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro hr
  rw [fourth_iff hx.1 hr.2.2.2.1,not_le]

#print axioms scalar
#print axioms fourth_iff
#print axioms scalar_reduction
end Qutrit.FiveTail
