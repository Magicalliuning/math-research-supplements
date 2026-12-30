import DenseCylinder
import Mathlib.Analysis.Convex.Measure

/-! A certificate involving only a finite alphabet for the point
containment test. All balls have one common radius. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n : ℕ} {K A : Set (V d)} {B : Set (V d × ℝ)}

def balls (S : Finset (V d × ℝ)) (r : ℝ) := ⋃ z ∈ S, closedBall z r

def Letters (n : ℕ) (K A : Set (V d)) : Prop :=
  ∀ (S : Finset (V d × ℝ)) (r : ℝ), 0 < r →
    balls S r ⊆ K ×ˢ interval →
    ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real (balls S r) →
    ∃ w : Fin n → V d × ℝ, (∀ i, w i ∈ S ∨ ((w i).1 ∈ K ∩ A ∧ (w i).2 = 1)) ∧
      dist (∑ i, (w i).1) (n • center K) ≤ n*r ∧
      (n:ℝ)-1 ≤ (∑ i, (w i).2) + n*r

lemma balls_compact (S : Finset (V d × ℝ)) (r : ℝ) : IsCompact (balls S r) :=
  S.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

lemma hit_letters (hk : IsConvexBody K) (ha : IsClosed A) (h : Hit n K A) :
    Letters n K A := by
  intro S r hr hs hv
  let C := (K ∩ A) ×ˢ interval
  let D := balls S r ∪ C
  have hc : IsCompact D :=
    (balls_compact S r).union ((hk.1.inter_right ha).prod isCompact_Icc)
  have hd : D ⊆ K ×ˢ interval := union_subset hs (prod_mono inter_subset_left Subset.rfl)
  have hle : volume.real (balls S r) ≤ volume.real D :=
    measureReal_mono subset_union_left hc.measure_lt_top.ne
  obtain ⟨p,hp,he⟩ := h D hc subset_union_right hd
    (hv.trans_le (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)))
  have choose (i : Fin n) : ∃ z : V d × ℝ, (z ∈ S ∨ (z.1 ∈ K ∩ A ∧ z.2 = 1)) ∧
      dist z.1 (p i).1 ≤ r ∧ (p i).2 ≤ z.2 + r := by
    rcases hp i with ht|ht
    · obtain ⟨z,hz,hh⟩ := mem_iUnion₂.mp ht
      rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq] at hh
      exact ⟨z,Or.inl hz,(dist_comm _ _).trans_le hh.1,
        by linarith [(abs_le.mp hh.2).2]⟩
    · exact ⟨((p i).1,1),Or.inr ⟨ht.1,rfl⟩,by simp [hr.le],
        (show (p i).2 ≤ 1 from ht.2.2).trans (le_add_of_nonneg_right hr.le)⟩
  choose w hw h1 h2 using choose
  have hl : (∑ i, (p i).1) = n • center K := by
    rw [← Prod.fst_sum]
    exact congrArg Prod.fst he
  have hu : (∑ i, (p i).2) = (n:ℝ)-1 := by
    rw [← Prod.snd_sum]
    exact congrArg Prod.snd he
  refine ⟨w,hw,?_,?_⟩
  · rw [← hl,dist_eq_norm,← Finset.sum_sub_distrib]
    have hh := (norm_sum_le (Finset.univ : Finset (Fin n))
      (fun i => (w i).1 - (p i).1)).trans (Finset.sum_le_sum
        fun i _ => (dist_eq_norm _ _).symm.le.trans (h1 i))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
    rw [hu,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh
    exact hh

lemma inner_large (hk : IsConvexBody K) (hn : 0 < n) (hb : IsCompact B)
    (hs : B ⊆ K ×ˢ interval)
    (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) :
    ∃ D ⊆ B, IsCompact D ∧ D ⊆ interior (K ×ˢ interval) ∧
      ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real D := by
  let C := K ×ˢ interval
  have hC : Convex ℝ C := hk.2.1.prod (convex_Icc _ _)
  have hvol : (volume : Measure (V d × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hf : ∀ᵐ p ∂volume, p ∉ frontier C := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hC.addHaar_frontier volume
  have he : (B ∩ interior C : Set (V d × ℝ)) =ᵐ[volume] B := by
    filter_upwards [hf] with p hp
    exact propext ⟨fun h => h.1,fun h => ⟨h,by
      by_contra hh
      exact hp ⟨subset_closure (hs h),hh⟩⟩⟩
  have hpos : 0 < (n:ℝ) := by positivity
  have hnn : 0 ≤ ((n:ℝ)-1)*volume.real K / (n:ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) measureReal_nonneg) hpos.le
  have hm : ((n:ℝ)-1)*volume.real K / (n:ℝ) < volume.real (B ∩ interior C) := by
    rw [measureReal_congr he,div_lt_iff₀ hpos,mul_comm (volume.real B)]
    exact hl
  have ht : volume (B ∩ interior C) ≠ ⊤ := by
    rw [measure_congr he]; exact hb.measure_lt_top.ne
  obtain ⟨D,hD,hd,hbig⟩ := (hb.measurableSet.inter isOpen_interior.measurableSet
    ).exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal hnn ht).mpr hm)
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal hnn hd.measure_lt_top.ne).mp hbig
  rw [div_lt_iff₀ hpos] at hh
  exact ⟨D,hD.trans inter_subset_left,hd,hD.trans inter_subset_right,
    by rw [mul_comm (n:ℝ) (volume.real D)]; exact hh⟩

lemma finite_cover (hk : IsConvexBody K) (hn : 0 < n) (hb : IsCompact B)
    (hs : B ⊆ K ×ˢ interval)
    (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (V d × ℝ)) (r : ℝ), 0 < r ∧ r ≤ ε ∧ (S : Set (V d × ℝ)) ⊆ B ∧
      balls S r ⊆ K ×ˢ interval ∧
      ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real (balls S r) := by
  obtain ⟨D,hD,hd,hi,hbig⟩ := inner_large hk hn hb hs hl
  obtain ⟨δ,hδ,hu⟩ := hd.exists_thickening_subset_open isOpen_interior hi
  let r := min ε (δ/2)
  have hr : 0 < r := lt_min hε (by linarith)
  have hrs : r < δ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨S,hS,hf,hcov⟩ := hd.finite_cover_balls hr
  let T := hf.toFinset
  have he : (T : Set (V d × ℝ)) = S := hf.coe_toFinset
  have hsub : D ⊆ balls T r := by
    intro x hx
    obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨p,hf.mem_toFinset.mpr hp,ball_subset_closedBall hh⟩
  refine ⟨T,r,hr,min_le_left _ _,he.subset.trans (hS.trans hD),?_,
    hbig.trans_le (mul_le_mul_of_nonneg_left
      (measureReal_mono hsub (balls_compact T r).measure_lt_top.ne) (Nat.cast_nonneg _))⟩
  intro x hx
  obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp hx
  exact interior_subset (hu (mem_thickening_iff.mpr
    ⟨p,hS (hf.mem_toFinset.mp hp),(mem_closedBall.mp hh).trans_lt hrs⟩))

end Wang.Layer
