import Shrink

/-! Existence of a maximal joint cut. The extra scalar constraint is
closed and excludes spurious positive cuts at a singular state. -/
noncomputable section
open Matrix Filter Topology Set
open scoped Matrix.Norms.Elementwise ComplexConjugate
namespace Qutrit.Joint

def Witness (V : Frame) (w : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ total w = 1 ∧ Block V w

theorem Witness.bound {V : Frame} {w : Spec} (h : Witness V w) (i : Fin 9) :
    -1 ≤ w i ∧ w i ≤ 1 := by
  have he := cap h.1 h.2.2.1 h.2.2.2 i
  constructor <;> nlinarith

theorem frame_bound {V : Frame} (h : Unitary V) : ‖V‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have he : star (V.col j) ⬝ᵥ V.col j = 1 := by
    change overlap (V.col j) (V.col j) = 1
    rw [overlap_matrix,h.1,Matrix.one_apply_eq]
  rw [U117.sqLen_dot,U117.sqLen_sum] at he
  have he' : ∑ k, ‖V.col j k‖ ^ 2 = 1 := by exact_mod_cast he
  have hs : ‖V i j‖^2 ≤ 1 := le_trans
    (Finset.single_le_sum (f:=fun k => ‖V.col j k‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)) he'.le
  nlinarith

theorem frame_closed : IsClosed {V : Frame | Unitary V} := by
  simp only [Unitary,ofPred_and]
  apply IsClosed.inter
  all_goals exact isClosed_eq (by fun_prop) continuous_const

theorem witness_compact : IsCompact {p : Frame × Spec | Witness p.1 p.2} := by
  have hf := (isCompact_closedBall (0 : Frame) 1).of_isClosed_subset frame_closed
    (by intro V h; rw [Metric.mem_closedBall,dist_zero_right]; exact frame_bound h)
  apply (hf.prod (isCompact_Icc (a:=(-1:Spec)) (b:=1))).of_isClosed_subset
  · simp only [Witness,Fin.monotone_iff_le_succ,Block,ofPred_and,ofPred_forall]
    refine (frame_closed.preimage continuous_fst).inter
      ((isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (by unfold total; fun_prop) continuous_const).inter ?_))
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    apply isClosed_le continuous_const
    simp only [overlap,dotProduct,Pi.star_apply,Matrix.col_apply]
    fun_prop
  · rintro ⟨V,w⟩ h
    exact ⟨h.1,fun i => (Witness.bound h i).1,fun i => (Witness.bound h i).2⟩

abbrev Item := (Frame × Spec) × Spec × ℝ

def choices : Set Item :=
  ({p : Frame × Spec | Witness p.1 p.2} ×ˢ (sectionOne ×ˢ Icc 0 1)) ∩
    {p | p.2.2 * p.2.1 7 ≤ p.2.1 0 - p.2.1 7 ∧ price p.2.1 (cut p.2.2 p.1.2) ≤ 0}

theorem compact_choices : IsCompact choices := by
  apply (witness_compact.prod (section_compact.prod isCompact_Icc)).inter_right
  rw [ofPred_and]
  apply IsClosed.inter
  · apply isClosed_le <;> fun_prop
  · apply isClosed_le _ continuous_const
    unfold price cut
    fun_prop

theorem move_cut {V : Frame} {w x : Spec} (h : Witness V w) (hx : x ∈ sectionOne)
    {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) (hn : price x (cut s w) < 0) :
    ∃ r : ℝ, s < r ∧ ((V,w),x,r) ∈ choices := by
  have hc : Continuous (fun r => price x (cut r w)) := by unfold price cut; fun_prop
  have he : ∀ᶠ r in 𝓝[>] s, price x (cut r w) < 0 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds hn)
  have hl : ∀ᶠ r in 𝓝[>] s, s < r := self_mem_nhdsWithin
  have hu : ∀ᶠ r in 𝓝[>] s, r < 1 := (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr1,hr2⟩ := (hl.and (hu.and he)).exists
  have hr0 := hs.trans hr.le
  have hb := cut_negative h.2.1 h.2.2.1 (h.bound 8).2 hx.1 hr0 hr2
  exact ⟨r,hr,⟨h,hx,hr0,hr1.le⟩,hb.le,hr2.le⟩

def Universal (s : ℝ) : Prop :=
  ∀ V w, Witness V w → Supports (cut s w)

theorem maximal (hn : ¬ Problem) :
    ∃ (V : Frame) (w x : Spec) (s : ℝ), Witness V w ∧ x ∈ sectionOne ∧
      0 < s ∧ s < 1 ∧ Universal s ∧ price x (cut s w) = 0 ∧ 0 < x 8 := by
  unfold Problem at hn
  push Not at hn
  obtain ⟨a,ha,_,hb⟩ := hn
  obtain ⟨B,z,hB,hz,h1,hbl,hneg⟩ := spectral_bad ha hb
  have hp := first_pos_of_bad ha hneg
  have he : cut 0 z = z := by funext i; simp [cut]
  obtain ⟨r,hr,hmem⟩ := move_cut (V:=B) (w:=z) ⟨hB,hz,h1,hbl⟩ (cap_section ha hp)
    le_rfl zero_lt_one (by rw [he,price_scale]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) hneg)
  obtain ⟨⟨⟨V,w⟩,x,s⟩,hm,hmax⟩ := compact_choices.exists_isMaxOn ⟨_,hmem⟩
    (show Continuous (fun p : Item => p.2.2) by fun_prop).continuousOn
  have hs : 0 < s := hr.trans_le (hmax hmem)
  have h : Witness V w := hm.1.1
  have hx : x ∈ sectionOne := hm.1.2.1
  have hx' : 0 < x 8 := by
    have h7 : s*x 7 ≤ x 0-x 7 := hm.2.1
    exact bottom_pos hx.1 (by linarith [mul_pos hs (positive_seventh hx)])
  have hle : price x (cut s w) ≤ 0 := hm.2.2
  have hs1 : s < 1 := by
    refine (show s ≤ 1 from hm.1.2.2.2).lt_of_ne ?_
    intro heq
    rw [heq] at hle
    have hp' (i : Fin 9) : 0 ≤ cut 1 w i := le_trans
      (by norm_num : (0 : ℝ) ≤ (1-1)*w i) (le_max_right _ _)
    exact hle.not_gt (Finset.sum_pos' (fun i _ => mul_nonneg (hx.1.2.1 i) (hp' i))
      ⟨8,Finset.mem_univ _,mul_pos hx' ((top_positive h.2.1 h.2.2.1).trans_le (le_max_left _ _))⟩)
  have hu : Universal s := by
    intro U u hw y hy
    by_contra! hbad
    have hy0 := first_pos_of_bad hy hbad
    obtain ⟨v,hv,hmv⟩ := move_cut hw (cap_section hy hy0) hs.le hs1
      (by rw [price_scale]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hy0) hbad)
    exact hv.not_ge (hmax hmv)
  exact ⟨V,w,x,s,h,hx,hs,hs1,hu,hle.antisymm (hu V w h _ hx.1),hx'⟩

#print axioms witness_compact
#print axioms maximal
end Qutrit.Joint
