import Normals

/-! Replace the global supporting condition by eight prefix margins and
complementarity. This step constrains directions that split tied blocks,
as well as the block sums of the Li–Wang contact. -/
noncomputable section
open Set
namespace Qutrit

def headVec (i : Fin 8) : Spec := fun j => if j.val ≤ i.val then 1 else 0

theorem gap_head (i j : Fin 8) : gap (headVec i) j = if i = j then 1 else 0 := by
  simp only [gap,headVec, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

theorem gap_expansion (x : Spec) :
    x = x 8 • (1 : Spec) + ∑ i : Fin 8, gap x i • headVec i := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, gap, headVec] <;> ring!

def margin (w : Spec) (a b : Row) (t : ℝ) : Row :=
  cost w - ((1-t) • a + t • b)

theorem margin_value (w : Spec) (a b : Row) (t : ℝ) (d : Spec) :
    margin w a b t d = price d w - ((1-t)*a d + t*b d) := rfl

def Prefix (x : Spec) (r : Row) : Prop :=
  r 1 = 0 ∧ ∀ i : Fin 8, 0 ≤ r (headVec i) ∧ gap x i * r (headVec i) = 0

theorem prefix_iff (x : Spec) (r : Row) :
    Prefix x r ↔ ∀ d : Spec, Allowed x d → 0 ≤ r d := by
  constructor
  · rintro ⟨h1,h⟩ d hd
    conv_rhs => rw [gap_expansion d]
    simp only [map_add,map_sum,map_smul,smul_eq_mul,h1,mul_zero,zero_add]
    apply Finset.sum_nonneg
    intro i _
    rcases mul_eq_zero.mp (h i).2 with hi|hi
    · exact mul_nonneg (hd i hi) (h i).1
    · rw [hi,mul_zero]
  · intro h
    have hp := h 1 (fun i _ => by simp [gap])
    have hn := h (-1) (fun i _ => by simp [gap])
    rw [map_neg] at hn
    refine ⟨by linarith, fun i => ⟨h _ ?_, ?_⟩⟩
    · intro j _
      rw [gap_head]; split <;> norm_num
    · by_cases hi : gap x i = 0
      · rw [hi,zero_mul]
      have hu := h (headVec i) (by intro j _; rw [gap_head]; split <;> norm_num)
      have hl := h (-headVec i) (by
        intro j hj
        have he : i ≠ j := by rintro rfl; contradiction
        have hg : gap (headVec i) j = 0 := by rw [gap_head,if_neg he]
        change 0 ≤ -headVec i j.castSucc - -headVec i j.succ
        rw [sub_eq_zero.mp hg,sub_self])
      rw [map_neg] at hl
      rw [show r (headVec i) = 0 by linarith, mul_zero]

def NormalCertificate (x w : Spec) : Prop :=
  ∃ a b : Row, NormalAt x a ∧ NormalAt x b ∧
    ∃ t ∈ Icc (0 : ℝ) 1, Prefix x (margin w a b t)

theorem normal_certificate_iff {x w : Spec} (hx : Feasible x) (hs : x 7 < x 0)
    (h1 : total w = 1) :
    NormalCertificate x w ↔ Supports w ∧ price x w = 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,t,ht,h⟩
    have hm := (prefix_iff x _).mp h
    have hn : Supports w := by
      intro d hd
      have hle := hm d (fun i _ => gap_nn hd i)
      rw [margin_value] at hle
      exact le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha.nonneg hd))
        (mul_nonneg ht.1 (hb.nonneg hd))) (sub_nonneg.mp hle)
    refine ⟨hn, le_antisymm ?_ (hn x hx)⟩
    have he := hm (-x) (by
      intro i hi
      change 0 ≤ -x i.castSucc - -x i.succ
      rw [sub_eq_zero.mp hi, sub_self])
    rw [map_neg, margin_value, ha.vanish, hb.vanish, mul_zero, mul_zero, add_zero, sub_zero] at he
    exact neg_nonneg.mp he
  · rintro ⟨hw,hz⟩
    obtain ⟨a,b,ha,hb,t,ht,hm⟩ := supporting_mix hx hs hw hz h1
    exact ⟨a,b,ha,hb,t,ht,(prefix_iff x _).mpr fun d hd => sub_nonneg.mpr (hm d hd)⟩

def CertifiedContact (V : Frame) (w x : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ total w = 1 ∧ StrictBlock V w ∧
  x ∈ sectionOne ∧ Residual x ∧ (total x)^2 < 8 * squareSum x ∧
  NormalCertificate x w

theorem contact_certificate {V : Frame} {w x : Spec} :
    Contact V w x ↔ CertifiedContact V w x := by
  constructor
  · rintro ⟨hv,hw,h1,hb,hx,hr,hc,hn,hz⟩
    exact ⟨hv,hw,h1,hb,hx,hr,hc,
      (normal_certificate_iff hx.1 hr.2.2.2.2.1 h1).mpr ⟨hn,hz⟩⟩
  · rintro ⟨hv,hw,h1,hb,hx,hr,hc,hn⟩
    exact ⟨hv,hw,h1,hb,hx,hr,hc,
      (normal_certificate_iff hx.1 hr.2.2.2.2.1 h1).mp hn⟩

theorem certified_iff :
    (¬ Problem) ↔ ∃ V w x, CertifiedContact V w x := by
  simp only [contact_iff, contact_certificate]

#check certified_iff
#print axioms prefix_iff
#print axioms normal_certificate_iff
#print axioms certified_iff
end Qutrit
