import Purity

/-! Strict contact via a global supporting functional. We take the largest
coordinate equal to one, then optimize the ratio to the trace. -/
noncomputable section
open Matrix Set Filter Topology
namespace Qutrit

theorem continuous_H (d e : Fin 9) : Continuous (fun x => H x d e) := by
  change Continuous (fun x : Spec => fun i j => H x d e i j)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [H] <;> fun_prop

theorem closed_pencil (d e : Fin 9) : IsClosed {x : Spec | (H x d e).PosSemidef} := by
  simp_rw [psd_iff (H_symm _ d e), ofPred_forall]
  apply isClosed_iInter
  intro u
  apply isClosed_le continuous_const
  have hc (i j : Tri) : Continuous (fun x => H x d e i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_H d e))
  simp only [dotProduct, mulVec]
  fun_prop

def sectionOne : Set Spec := {x | Feasible x ∧ x 0 = 1}

theorem section_compact : IsCompact sectionOne := by
  apply (isCompact_Icc (a := (0 : Spec)) (b := 1)).of_isClosed_subset
  · simp only [sectionOne, Feasible, Fin.antitone_iff_succ_le, ofPred_and, ofPred_forall]
    refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun i => isClosed_le
      (continuous_apply _) (continuous_apply _)) (IsClosed.inter (isClosed_iInter fun i =>
        isClosed_le continuous_const (continuous_apply _)) (IsClosed.inter
        (closed_pencil _ _) (closed_pencil _ _)))) (isClosed_eq (continuous_apply _) continuous_const)
  · rintro x ⟨hx,ht⟩
    exact ⟨hx.2.1, fun i => (hx.1 (Fin.zero_le i)).trans_eq ht⟩

theorem section_pos {x : Spec} (hx : x ∈ sectionOne) : 0 < total x :=
  Finset.sum_pos' (fun i _ => hx.1.2.1 i) ⟨0, Finset.mem_univ _, by rw [hx.2]; norm_num⟩

theorem price_scale (x w : Spec) (t : ℝ) : price (t • x) w = t * price x w := by
  simp [price, Finset.mul_sum, mul_assoc]

theorem total_scale (x : Spec) (t : ℝ) : total (t • x) = t * total x := by
  simp [total, Finset.mul_sum]

theorem cap_section {x : Spec} (hx : Feasible x) (h0 : 0 < x 0) :
    (x 0)⁻¹ • x ∈ sectionOne :=
  ⟨hx.scale (inv_pos.mpr h0).le, inv_mul_cancel₀ h0.ne'⟩

theorem first_pos_of_bad {x w : Spec} (hx : Feasible x) (hn : price x w < 0) :
    0 < x 0 := by
  by_contra! he
  have hz : x = 0 := funext fun i =>
    le_antisymm ((hx.1 (Fin.zero_le i)).trans he) (hx.2.1 i)
  simp [hz, price] at hn

def fill (w : Spec) (r : ℝ) : Spec := fun i => (w i + r) / (1 + 9*r)

theorem fill_price (x w : Spec) (r : ℝ) :
    price x (fill w r) = (price x w + total x * r) / (1+9*r) := by
  simp only [price, fill, total, ← mul_div_assoc, mul_add, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_mul]

theorem fill_total {w : Spec} (hw : total w = 1) {r : ℝ} (hr : 0 < r) :
    total (fill w r) = 1 := by
  unfold total at *
  simp only [fill, ← Finset.sum_div, Finset.sum_add_distrib, hw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  positivity

theorem fill_order {w : Spec} (hw : Monotone w) {r : ℝ} (hr : 0 < r) :
    Monotone (fill w r) := fun _ _ hij =>
  div_le_div_of_nonneg_right (add_le_add_left (hw hij) r) (by positivity)

def StrictBlock (V : Frame) (w : Spec) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ Block V (fun i => w i - ε)

theorem fill_strict {V : Frame} {w : Spec} (hb : Block V w) {r : ℝ} (hr : 0 < r) :
    StrictBlock V (fill w r) := by
  refine ⟨r / (1+9*r), by positivity, ?_⟩
  intro a b
  have h (k : Fin 9) : fill w r k - r / (1+9*r) = w k / (1+9*r) := by
    rw [fill, ← sub_div, add_sub_cancel_right]
  simp_rw [h, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_nonneg (hb a b) (by positivity)

def Supports (w : Spec) : Prop := ∀ x : Spec, Feasible x → 0 ≤ price x w

theorem fill_min {x w : Spec} (hx : Feasible x) (hneg : price x w < 0) :
    ∃ r : ℝ, 0 < r ∧ Supports (fill w r) ∧
      ∃ y ∈ sectionOne, price y (fill w r) = 0 := by
  let f := fun y : Spec => price y w / total y
  have hc : ContinuousOn f sectionOne := by
    refine ContinuousOn.div (f := fun y => price y w) (g := total) ?_ ?_
      (fun y hy => (section_pos hy).ne')
    · apply Continuous.continuousOn; unfold price; fun_prop
    · apply Continuous.continuousOn; unfold total; fun_prop
  have h0 := first_pos_of_bad hx hneg
  have hn := cap_section hx h0
  obtain ⟨z,hz,hm⟩ := section_compact.exists_isMinOn ⟨_,hn⟩ hc
  have hf : f z < 0 := lt_of_le_of_lt (hm hn)
    (div_neg_of_neg_of_pos (by rw [price_scale]; exact mul_neg_of_pos_of_neg (inv_pos.mpr h0) hneg)
      (section_pos hn))
  refine ⟨-f z, neg_pos.mpr hf, ?_, z, hz, ?_⟩
  · intro y hy
    rw [fill_price]
    apply div_nonneg _ (by linarith)
    rcases (hy.2.1 0).eq_or_lt with he|hp
    · have he' : y = 0 := funext fun i =>
        le_antisymm ((hy.1 (Fin.zero_le i)).trans_eq he.symm) (hy.2.1 i)
      simp [he',price,total]
    have hmn := (le_div_iff₀ (section_pos (cap_section hy hp))).mp (hm (cap_section hy hp))
    rw [total_scale, price_scale] at hmn
    have hl : f z * total y ≤ price y w :=
      le_of_mul_le_mul_left (by rwa [mul_left_comm]) (inv_pos.mpr hp)
    linarith
  · rw [fill_price]
    have hh : f z * total z = price z w := div_mul_cancel₀ _ (section_pos hz).ne'
    rw [show price z w + total z * -f z = 0 by linarith, zero_div]

theorem price_move (x v w : Spec) (t : ℝ) :
    price (move x v t) w = price x w + t * price v w := by
  simp [price,move,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

theorem peak_rigid {w : Spec} (hs : Supports w)
    (hmin : ∃ y ∈ sectionOne, price y w = 0) :
    ∃ y ∈ sectionOne, price y w = 0 ∧ Rigid y := by
  let S := sectionOne ∩ {x | price x w = 0}
  have hc : IsCompact S := section_compact.inter_right
    (isClosed_eq (show Continuous (fun x => price x w) by unfold price; fun_prop) continuous_const)
  obtain ⟨y,hy,hy0⟩ := hmin
  obtain ⟨z,⟨hz,hz0⟩,hm⟩ := hc.exists_isMaxOn ⟨y,hy,hy0⟩
    (show Continuous squareSum by unfold squareSum; fun_prop).continuousOn
  change price z w = 0 at hz0
  refine ⟨z,hz,hz0,?_⟩
  intro v hv
  by_contra hne
  have ht := local_line hz.1 hv
  have ht' : ∀ᶠ t : ℝ in 𝓝 0, Feasible (move z v (-t)) := by
    have hf : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    exact hf.eventually ht
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht0,hp1,hm1⟩ := (hp.and ((ht.and ht').filter_mono nhdsWithin_le_nhds)).exists
  have hp2 := hs _ hp1
  have hm2 := hs _ hm1
  rw [price_move,hz0] at hp2 hm2
  have hp3 : move z v t ∈ S := by
    exact ⟨⟨hp1,by simp [move,hv.1,hz.2]⟩, show price (move z v t) w = 0 by
      rw [price_move,hz0]; linarith⟩
  have hm3 : move z v (-t) ∈ S := by
    exact ⟨⟨hm1,by simp [move,hv.1,hz.2]⟩, show price (move z v (-t)) w = 0 by
      rw [price_move,hz0]; linarith⟩
  have hvp : 0 < squareSum v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have he : squareSum (move z v t) + squareSum (move z v (-t)) =
      2 * squareSum z + 2 * t^2 * squareSum v := by
    unfold squareSum
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [move]; ring
  have hpp : 0 < 2 * t^2 * squareSum v := by positivity
  have hu : squareSum (move z v t) ≤ squareSum z := hm hp3
  have hvv : squareSum (move z v (-t)) ≤ squareSum z := hm hm3
  linarith only [hu,hvv,he,hpp]

#print axioms peak_rigid
#print axioms fill_min
end Qutrit

namespace Qutrit
open Matrix

theorem forced_ray {x : Spec} (hx : x ∈ sectionOne) (hp : 0 < x 8)
    (hr : Rigid x) (v : Spec) (hg : ∀ i, gap x i = 0 → gap v i = 0)
    (ha : H v 5 6 = 0) (hb : H v 6 5 = 0) : v = v 0 • x := by
  have h : move v x (-(v 0)) ∈ directions x := by
    refine ⟨by simp [move,hx.2], fun he => (hp.ne' he).elim, fun i hi => ?_,
      fun u hu => ?_, fun u hu => ?_⟩
    · simp [gap_move,hg i hi,hi]
    · simp only [H_move,zero_add,smul_zero,ha,smul_mulVec,hu]
    · simp only [H_move,zero_add,smul_zero,hb,smul_mulVec,hu]
  exact sub_eq_zero.mp (by simpa [move,sub_eq_add_neg] using hr _ h)

theorem forced_corner {x : Spec} (hx : x ∈ sectionOne) (hp : 0 < x 8)
    (hr : Rigid x) : Corner x := by
  constructor
  · by_contra hn
    unfold EdgeFace at hn
    push Not at hn
    have hg : ∀ i, gap x i = 0 → gap edge i = 0 := by
      intro i
      fin_cases i <;> simp [edge,gap,sub_eq_zero,hn.1,hn.2.1,hn.2.2]
    have h := forced_ray hx hp hr edge hg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [H,edge])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [H,edge])
    exact hp.ne (by simpa [edge] using congrFun h 8)
  · by_contra hn
    unfold MidFace at hn
    push Not at hn
    have hg : ∀ i, gap x i = 0 → gap middle i = 0 := by
      intro i
      fin_cases i <;> simp [middle,gap,sub_eq_zero,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
    have h := forced_ray hx hp hr middle hg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [H,middle])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [H,middle])
    simpa [middle] using congrFun h 2

theorem strict_bad {x w : Spec} {V : Frame} (hx : x ∈ sectionOne) (hv : Unitary V)
    (hb : StrictBlock V w) (hz : price x w = 0) : ¬ Sep (orbit V x) := by
  obtain ⟨r,hr,hs⟩ := hb
  apply returns_bad hv hs
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change price x w - total x * r < 0
  rw [hz]
  exact sub_neg.mpr (mul_pos (section_pos hx) hr)

theorem bad_residual {x : Spec} (hx : x ∈ sectionOne) (hr : Rigid x)
    (hb : ¬ ASep x) : Residual x ∧ (total x)^2 < 8 * squareSum x := by
  have hc : total x < 8*x 0 :=
    lt_of_not_ge (fun h => hb (capped hx.1.1 h))
  have hs : x 7 < x 0 := (hx.1.1 (show (0 : Fin 9) ≤ 7 by decide)).lt_of_ne
    fun he => hc.not_ge (flat_cap hx.1 he.symm)
  have hp := bottom_pos hx.1 hs
  have hg := forced_corner hx hp hr
  exact ⟨⟨dispatch hx.1 hg.1 hr,hg, hr, hp, hs, hc, rank_budget hx.1 hs hr⟩,
    lt_of_not_ge fun h => hb (ball hx.1 h)⟩

/-- A uniform positive margin on product vectors, but zero on a supporting
spectrum. No block duality or regularity assumption remains. -/
def Contact (V : Frame) (w x : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ total w = 1 ∧ StrictBlock V w ∧
  x ∈ sectionOne ∧ Residual x ∧ (total x)^2 < 8 * squareSum x ∧
  Supports w ∧ price x w = 0

theorem contact_iff :
    (¬ Problem) ↔ ∃ V w x, Contact V w x := by
  constructor
  · intro hn
    unfold Problem at hn
    push Not at hn
    obtain ⟨a,ha,_,hbad⟩ := hn
    obtain ⟨V,w,hv,hw,h1,hb,hneg⟩ := spectral_bad ha hbad
    obtain ⟨r,hr,hs,hm⟩ := fill_min ha hneg
    obtain ⟨x,hx,hz,hg⟩ := peak_rigid hs hm
    have hst := fill_strict hb hr
    have hnx : ¬ ASep x := fun he => strict_bad hx hv hst hz (he V hv)
    obtain ⟨hres,hc⟩ := bad_residual hx hg hnx
    exact ⟨V,fill w r,x,hv,fill_order hw hr,fill_total h1 hr,hst,hx,hres,hc,hs,hz⟩
  · rintro ⟨V,w,x,hv,_,_,hb,hx,_,_,_,hz⟩ hp
    exact strict_bad hx hv hb hz (homogeneous.mp hp x hx.1 V hv)

#print axioms contact_iff
end Qutrit
