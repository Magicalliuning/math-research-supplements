import TailSix

/-! Exact scalar selection for the A1116 subproblem of Li–Wang, note
99d04970, PA. A rank-one test with first component 1 gives a strict
threshold on the third negative magnitude before any maximization. -/
noncomputable section
open Matrix
open scoped Real
namespace Qutrit.TailSix

def score3 (m n l : ℝ) := m*n/l + m*l/n + n*l/m

theorem polar_test {a b d : ℝ} (hx : Feasible (triple a b d)) (s t r : ℝ) :
    a*s*t + b*s*r + d*t*r ≤ s^2+t^2+r^2 := by
  have hh := (psd_iff hx.2.2.1.1).mp hx.2.2.1 ![s,t,r]
  rw [gram] at hh
  change 0 ≤ 2*(s^2+t^2+r^2-a*s*t-b*s*r-d*t*r) at hh
  linarith

theorem third_gate {a b d m n l : ℝ}
    (hx : Feasible (triple a b d)) (hd : 0 ≤ d) (h2 : 4*(m^2+n^2) ≤ 1)
    (hbad : 1 < a*m+b*n+d*l) : 2*m*n < l := by
  by_contra! hn
  linarith only [polar_test hx 1 (2*m) (2*n),hbad,h2,mul_le_mul_of_nonneg_left hn hd]

theorem strict_score {a b d m n l : ℝ}
    (hx : Feasible (triple a b d)) (hm : 0 < m) (hn : 0 < n) (hl : 0 < l)
    (hbad : 1 < a*m+b*n+d*l) : 1 < score3 m n l := by
  let u := n/l
  let v := n/m
  let B := m*l/n
  have hB : 0 < B := by unfold B; positivity
  have hm' : B*u = m := by unfold B u; field_simp
  have hn' : B*u*v = n := by unfold B u v; field_simp
  have hl' : B*v = l := by unfold B v; field_simp
  have he : B*(u^2+1+v^2) = score3 m n l := by
    unfold B u v score3; field_simp
  have hq := mul_le_mul_of_nonneg_left (polar_test hx u 1 v) hB.le
  rw [← he]
  linarith only [hbad,hq,congrArg (fun z => a*z) hm',
    congrArg (fun z => b*z) hn',congrArg (fun z => d*z) hl']

def ac (u v : ℝ) := (u^2+1-v^2)/u
def bc (u v : ℝ) := (u^2+v^2-1)/(u*v)
def dc (u v : ℝ) := (1+v^2-u^2)/v

theorem extremal {u v : ℝ} (hu : 1 ≤ u) (hv : 0 < v) (hv1 : v ≤ 1)
    (hs : u^2 < 1+v^2) :
    bc u v ≤ ac u v ∧ dc u v ≤ bc u v ∧ 0 < dc u v ∧
      ac u v ^ 2 + bc u v ^ 2 + dc u v ^ 2 + ac u v * bc u v * dc u v = 4 := by
  have hu0 : 0 < u := by linarith
  refine ⟨?_,?_,div_pos (sub_pos.mpr hs) hv,?_⟩
  · have hq : 0 ≤ (1+v)^2-u^2 := by nlinarith
    rw [bc,ac,div_le_div_iff₀ (mul_pos hu0 hv) hu0]
    linarith only [mul_nonneg (mul_nonneg hu0.le (sub_nonneg.mpr hv1)) hq]
  · have hq : 0 ≤ (1+u)^2-v^2 := by nlinarith
    rw [dc,bc,div_le_div_iff₀ hv (mul_pos hu0 hv)]
    linarith only [mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hu)) hq]
  · unfold ac bc dc
    field_simp
    ring

theorem selected {m n l : ℝ} (hl : 0 < l) (hn : l ≤ n) (hm : n ≤ m)
    (h3 : 2*m*n < l) (hs : 1 < score3 m n l) :
    ∃ a b d, b ≤ a ∧ d ≤ b ∧ 0 < d ∧ a^2+b^2+d^2+a*b*d = 4 ∧
      a*m+b*n+d*l = score3 m n l := by
  have hn0 := hl.trans_le hn
  have hm0 := hn0.trans_le hm
  let u := n/l
  let v := n/m
  let B := m*l/n
  have hB : 0 < B := by unfold B; positivity
  have hu : 1 ≤ u := (one_le_div hl).mpr hn
  have hv : 0 < v := by unfold v; positivity
  have hv1 : v ≤ 1 := (div_le_one hm0).mpr hm
  have he : B*(u^2+1+v^2) = score3 m n l := by
    unfold B u v score3; field_simp
  have he' : B*u^2 = m*n/l := by unfold B u; field_simp
  have hlt : m*n/l < 1/2 := (div_lt_iff₀ hl).mpr (by linarith)
  have hu' : u^2 < 1+v^2 := by
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith
  obtain ⟨h1,h2,hd,hr⟩ := extremal hu hv hv1 hu'
  refine ⟨ac u v,bc u v,dc u v,h1,h2,hd,hr,?_⟩
  unfold ac bc dc score3 u v
  field_simp
  ring

theorem negative_iff {m n l : ℝ} (hl : 0 < l) (hn : l ≤ n) (hm : n ≤ m)
    (h2 : 4*(m^2+n^2) ≤ 1) :
    (∃ a b d, b ≤ a ∧ d ≤ b ∧ 0 ≤ d ∧ Feasible (triple a b d) ∧ 1 < a*m+b*n+d*l) ↔
    2*m*n < l ∧ 1 < score3 m n l := by
  constructor
  · rintro ⟨a,b,d,_,_,hd,hx,hbad⟩
    exact ⟨third_gate hx hd h2 hbad,
      strict_score hx ((hl.trans_le hn).trans_le hm) (hl.trans_le hn) hl hbad⟩
  · rintro ⟨h3,hs⟩
    obtain ⟨a,b,d,ha,hb,hd,hc,he⟩ := selected hl hn hm h3 hs
    exact ⟨a,b,d,ha,hb,hd.le,(triple_test ha hb hd.le).mpr hc.le,he.symm ▸ hs⟩

#print axioms negative_iff
end Qutrit.TailSix

namespace Qutrit.TailSix
open U117 U126

def Support123 : Prop :=
  ∀ a b d : ℝ, b ≤ a → d ≤ b → 0 ≤ d → Feasible (triple a b d) → ASep (triple a b d)

def WitnessGate : Prop :=
  ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 → Block V w →
    w 2 < 0 → 2*(-w 0)*(-w 1) < -w 2 → score3 (-w 0) (-w 1) (-w 2) ≤ 1

theorem gate_iff : Support123 ↔ WitnessGate := by
  constructor
  · intro h V w hv ho hw hb h2 h3
    have hn := neg_le_neg (ho (show (1 : Fin 9) ≤ 2 by decide))
    have hm := neg_le_neg (ho (show (0 : Fin 9) ≤ 1 by decide))
    by_contra! hs
    obtain ⟨a,b,d,hba,hdb,hd,he,hprice⟩ := selected (neg_pos.mpr h2) hn hm h3 hs
    have hx := (triple_test hba hdb hd.le).mpr he.le
    have hp : 0 ≤ price (triple a b d) w :=
      (spectral_iff hx).mp (h a b d hba hdb hd.le hx) V w hv ho hw hb
    rw [triple_price,hw] at hp
    linarith
  · intro h a b d ha hb hd hx
    by_contra hn
    obtain ⟨_,_,_,_,V,w,hv,ho,hw,hbl,h2,hneg⟩ := range_failure ha hb hd hx hn
    rw [triple_price,hw] at hneg
    have hbad : 1 < a*(-w 0)+b*(-w 1)+d*(-w 2) := by linarith
    have h1 := (ho (by decide : (1 : Fin 9) ≤ 2)).trans_lt h2
    have h0 := (ho (by decide : (0 : Fin 9) ≤ 1)).trans_lt h1
    have hdisk := disk V w hv ho hw hbl
    unfold negPart at hdisk
    rw [max_eq_right (neg_nonneg.mpr h0.le),max_eq_right (neg_nonneg.mpr h1.le)] at hdisk
    have h3 := third_gate hx hd hdisk hbad
    exact (h V w hv ho hw hbl h2 h3).not_gt
      (strict_score hx (neg_pos.mpr h0) (neg_pos.mpr h1) (neg_pos.mpr h2) hbad)

theorem all_effect_limit {V : Frame} {w : Spec} (hv : Unitary V) (ho : Monotone w)
    (hw : total w = 1) (hb : Block V w) (h2 : w 2 < 0) :
    2*(-w 0) + ((-w 1)+(-w 2))^2/(4*(-w 0)) ≤ 1 := by
  have h1 := (ho (by decide : (1 : Fin 9) ≤ 2)).trans_lt h2
  have h0 := (ho (by decide : (0 : Fin 9) ≤ 1)).trans_lt h1
  have hm := neg_pos.mpr h0
  let b := ((-w 1)+(-w 2))/(2*(-w 0))
  have hpos : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have htop : b ≤ 1 := (div_le_one (by positivity : 0 < 2*(-w 0))).mpr
    (by linarith [ho (by decide : (0 : Fin 9) ≤ 1),ho (by decide : (0 : Fin 9) ≤ 2)])
  have hneg : -w 1 + -w 2 ≤ tailLoss w := by
    have hf : ({1,2} : Finset (Fin 9)) ⊆ Finset.univ := Finset.subset_univ _
    have hn (i : Fin 9) : 0 ≤ tailWeight w i := by
      unfold tailWeight negPart; split <;> first | exact le_rfl | exact le_max_left _ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := tailWeight w) hf (fun i _ _ => hn i)
    have he (i : Fin 9) (hi : i ≠ 0) (h : w i < 0) : tailWeight w i = -w i := by
      rw [tailWeight,if_neg hi,negPart,max_eq_right (neg_nonneg.mpr h.le)]
    rw [Finset.sum_pair (by decide : (1 : Fin 9) ≠ 2),he 1 (by decide) h1,he 2 (by decide) h2] at hs
    exact hs
  have he : 2*(-w 0) + ((-w 1)+(-w 2))^2/(4*(-w 0)) =
      (2-b^2)*(-w 0) + b*((-w 1)+(-w 2)) := by
    unfold b
    field_simp [h0.ne]; ring
  rw [he]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hneg hpos) _).trans
    (all_negative hv hw hb hpos htop)

#print axioms gate_iff
#print axioms all_effect_limit
end Qutrit.TailSix

namespace Qutrit.TailSix
open U117

def FaceSix (x : Spec) : Prop := x 3 = x 8

theorem normalize_face {x : Spec} (hx : Feasible x) (he : FaceSix x) (hp : 0 < x 8) :
    ∃ a b d : ℝ, b ≤ a ∧ d ≤ b ∧ 0 ≤ d ∧ (x 8)⁻¹ • x = triple a b d := by
  let f := fun i => (x 8)⁻¹*x i - 1
  have h (i j : Fin 9) (hij : i ≤ j) : f j ≤ f i :=
    sub_le_sub (mul_le_mul_of_nonneg_left (hx.1 hij) (inv_pos.mpr hp).le) le_rfl
  have hf : f 8 = 0 := by unfold f; rw [inv_mul_cancel₀ hp.ne',sub_self]
  refine ⟨f 0,f 1,f 2,h 0 1 (by decide),h 1 2 (by decide),(hf.symm.trans_le (h 2 8 (by decide))),?_⟩
  funext i
  change (x 8)⁻¹ * x i = _
  by_cases hi : i = 0
  · subst i; simp [triple,f]
  by_cases hj : i = 1
  · subst i; simp [triple,f]
  by_cases hk : i = 2
  · subst i; norm_num [triple,f]
  have h1 : x i = x 8 := le_antisymm ((hx.1 (by omega : (3 : Fin 9) ≤ i)).trans_eq he)
    (hx.1 (Fin.le_last i))
  rw [h1,inv_mul_cancel₀ hp.ne',triple, if_neg (show i.val ≠ 0 by omega),
    if_neg (show i.val ≠ 1 by omega),if_neg (show i.val ≠ 2 by omega)]

theorem face_gate : OnFace FaceSix ↔ WitnessGate := by
  rw [← gate_iff]
  constructor
  · intro h a b d _ _ _ hf
    exact h _ hf (by unfold FaceSix; norm_num [triple])
  · intro h x hx he
    rcases (hx.2.1 8).eq_or_lt with hz|hp
    · exact singular hx hz.symm
    obtain ⟨a,b,d,ha,hb,hd,hf⟩ := normalize_face hx he hp
    have ht := hx.scale (inv_pos.mpr hp).le
    rw [hf] at ht
    have hsep := h a b d ha hb hd ht
    rw [← hf] at hsep
    simpa only [smul_smul,mul_inv_cancel₀ hp.ne',one_smul] using hsep.scale hp.le

theorem witness_to_counterexample {V : Frame} {w : Spec}
    (hv : Unitary V) (ho : Monotone w) (hw : total w = 1) (hb : Block V w)
    (h2 : w 2 < 0) (h3 : 2*(-w 0)*(-w 1) < -w 2)
    (hs : 1 < score3 (-w 0) (-w 1) (-w 2)) :
    ∃ x : Spec, Feasible x ∧ (∑ i, x i) = 1 ∧ ¬ Sep (orbit V x) := by
  have hn := neg_le_neg (ho (show (1 : Fin 9) ≤ 2 by decide))
  have hm := neg_le_neg (ho (show (0 : Fin 9) ≤ 1 by decide))
  obtain ⟨a,b,d,hba,hdb,hd,he,hprice⟩ := selected (neg_pos.mpr h2) hn hm h3 hs
  apply normalize_bad ((triple_test hba hdb hd.le).mpr he.le)
  apply returns_bad hv hb
  change price (triple a b d) w < 0
  rw [triple_price,hw]
  linarith

#check face_gate
#print axioms face_gate
#print axioms witness_to_counterexample
end Qutrit.TailSix
