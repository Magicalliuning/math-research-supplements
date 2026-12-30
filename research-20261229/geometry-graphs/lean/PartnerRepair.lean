import PartnerSegments

/-! Complete the two overlapping translated intervals, while maintaining
a genuinely uniform first marginal. No density hypothesis is used. -/
noncomputable section
open Set
namespace CentralInterval
variable {R : ℝ} {f g : ℝ → ℝ}

private lemma inner_outer (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ R) :
    0 ≤ mass f (R-t) + 2*(mass g R - mass g t) := by
  let q := R-t
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q ≤ R := by unfold q; linarith
  have hqR : q+t=R := by unfold q; ring
  have a := segment_nonneg hf hg h (-q) q R t (-t) (-R)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) (by linarith)
  have b := segment_eval hf (-q) q
  have c := segment_eval hg R t
  have d := segment_eval hg (-t) (-R)
  rw [mass_neg] at b
  rw [mass_neg,mass_neg] at d
  change 0 ≤ mass f q + 2*(mass g R - mass g t)
  rw [show t-R = -q by linarith] at c
  rw [show -R- -t = -q by linarith] at d
  linarith only [b,c,d,mul_nonneg hq a]

private lemma outer_inner (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (t q : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q) (hqR : q+t=R) :
    0 ≤ mass f R - mass f q + mass g R - mass g q + mass g t := by
  have a := segment_nonneg hf hg h q R (-R) (-q) t (-t)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) (by linarith)
  have b := segment_eval hf q R
  have c := segment_eval hg (-R) (-q)
  have d := segment_eval hg t (-t)
  rw [show R-q=t by linarith] at b
  rw [mass_neg,mass_neg,show -q- -R=t by linarith] at c
  rw [mass_neg] at d
  linarith only [b,c,d,mul_nonneg ht a]

private lemma full_inner (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (t q : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q) (hqR : q+t=R) :
    0 ≤ R*q*(mass f R - mass f q) + t*q*mass g R + R*t*mass g q := by
  have a := segment_nonneg hf hg h (-q) (-R) 0 R q 0
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) (by linarith)
  have b := segment_eval hf (-q) (-R)
  have c := segment_eval hg 0 R
  have d := segment_eval hg q 0
  rw [mass_neg,mass_neg,show -R- -q= -t by linarith] at b
  rw [show mass g 0 = 0 by simp [mass]] at c d
  have hR : 0 ≤ R := by linarith
  linarith only [congrArg (fun x => R*q*x) b,congrArg (fun x => t*q*x) c,
    congrArg (fun x => R*t*x) d,mul_nonneg (show 0 ≤ R*t*q by positivity) a]

theorem ordinary_partners (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (hR : 0 ≤ R) : 0 ≤ mass f R + 2*mass g R := by
  simpa [sub_zero,show mass g 0 = 0 by simp [mass]] using inner_outer hf hg h 0 le_rfl hR

theorem repair_partners (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (hR : 0 < R) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ R) :
    2*R*(mass g R+mass g t) ≤ (R+t)*(mass f R+4*mass g R) := by
  have hq : 0 ≤ R-t := by linarith
  have a := inner_outer hf hg h t ht ht'
  have b := outer_inner hf hg h t (R-t) ht hq (by ring)
  have c := full_inner hf hg h t (R-t) ht hq (by ring)
  have d := ordinary_partners hf hg h hR.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*R-t by linarith)
  linarith only [mul_nonneg (sq_nonneg R) a,mul_nonneg (mul_nonneg hR.le ht) b,c,
    mul_nonneg (mul_nonneg ht hq) d]

#print axioms ordinary_partners
#print axioms repair_partners
end CentralInterval
