import WidthLaw
import ThreeCopies

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

lemma Body.translate {d : ℕ} {K : Set (V d)} (hk : Body K) (z : V d) :
    Body ((fun x => z + x) '' K) := by
  refine ⟨hk.1.image (continuous_const.add continuous_id),hk.2.1.translate z,?_⟩
  change (interior ((Homeomorph.addLeft z) '' K)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hk.2.2.image _

lemma translate_law {d : ℕ} {K : Set (V d)} (hk : IsConvexBody K) (z : V d) :
    (uniformOn K).map (fun x => z+x) = uniformOn ((fun x => z+x) '' K) := by
  have h := measurePreserving_add_left volume z
  have := uniformOn_probability hk
  have : IsProbabilityMeasure ((uniformOn K).map (fun x => z+x)) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  have he : (volume.restrict K).map (fun x => z+x) =
      volume.restrict ((fun x => z+x) '' K) := by
    have hm := (hk.1.image (show Continuous (fun x => z+x) by fun_prop)).measurableSet
    have hh := Measure.restrict_map (μ := volume) h.measurable hm
    rw [h.map_eq,preimage_image_eq _ (add_right_injective z)] at hh
    exact hh.symm
  apply uniform_unique (a := (volume K)⁻¹)
  rw [uniformOn,Measure.map_smul,he]

lemma Asymmetric.translate {d : ℕ} {K : Set (V d)} (hk : Asymmetric K) (z : V d) :
    Asymmetric ((fun x => z+x) '' K) := by
  intro c hc
  apply hk (c-z)
  intro x hx
  obtain ⟨y,hy,he⟩ := hc _ (mem_image_of_mem (fun x => z+x) hx)
  have hh : c-z+(c-z)-x = y := by
    apply add_left_cancel (a := z)
    change z + y = _ at he
    rw [he]
    abel
  rwa [hh]

namespace Strip
variable {g : ℝ → ℝ} {n : ℕ}

def region (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ g p.1}

lemma Width.region_eq (h : Width g) : region g = strip g := by
  ext ⟨x,y⟩
  change (x ∈ Icc (0:ℝ) 1 ∧ |y| ≤ g x) ↔ (x,y) ∈ strip g
  constructor
  · rintro ⟨hx,hy⟩
    rcases (h.nn hx).eq_or_lt with he|hp
    · rw [← he] at hy
      refine ⟨(x,0),⟨hx,by simp [unitSegment]⟩,?_⟩
      simp [stretch,abs_nonpos_iff.mp hy]
    · have hz : |y/g x| ≤ 1 := by
        rw [abs_div,abs_of_pos hp]
        exact (div_le_one hp).mpr hy
      refine ⟨(x,y/g x),⟨hx,abs_le.mp hz⟩,?_⟩
      simp only [stretch,zero_add,smul_eq_mul,mul_div_cancel₀ _ hp.ne']
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,he⟩
    change (t,(0:ℝ)+g t • u) = (x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨ht,?_⟩
    rw [zero_add,smul_eq_mul,abs_mul,abs_of_nonneg (h.nn ht)]
    exact mul_le_of_le_one_right (h.nn ht) (abs_le.mpr hu)

theorem Width.body (h : Width g) : Body (region g) := by
  refine ⟨?_,?_,?_⟩
  · rw [h.region_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image (stretch_cont h.cont continuous_const)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨u,v⟩ ⟨hu,hv⟩ a b ha hb hab
    refine ⟨h.conc.1 hx hu ha hb hab,?_⟩
    change |a*y + b*v| ≤ g (a*x + b*u)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans (h.conc.2 hx hu ha hb hab)
  · let O := {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1} ∩ {p | |p.2| < g p.1}
    have ho : IsOpen O :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_snd.abs
        (h.cont.comp continuous_fst))
    have hs : O ⊆ region g := fun _ hp => ⟨Ioo_subset_Icc_self hp.1,hp.2.le⟩
    refine ⟨(1/2,0),interior_maximal hs ho ?_⟩
    exact ⟨by change (1/2:ℝ) ∈ Ioo (0:ℝ) 1;constructor <;> norm_num,
      by change |(0:ℝ)| < g (1/2);rw [abs_zero]; exact h.pos ⟨by norm_num,by norm_num⟩⟩

theorem Width.asymmetric (h : Width g) (h1 : g 1 < 1) : Asymmetric (region g) := by
  rintro ⟨a,b⟩ hc
  have htop : ((1:ℝ),0) ∈ region g := ⟨right_mem_Icc.mpr zero_le_one,by simpa using h.finish⟩
  have hp : ((0:ℝ),1) ∈ region g := ⟨left_mem_Icc.mpr zero_le_one,by simpa using h.start.ge⟩
  have hn : ((0:ℝ),-1) ∈ region g := ⟨left_mem_Icc.mpr zero_le_one,by simpa using h.start.ge⟩
  have hlu : 0 ≤ a+a-1 := (hc _ htop).1.1
  have hhu : a+a-0 ≤ 1 := (hc _ hp).1.2
  have he : a+a-0 = 1 := by linarith
  have hq : |b+b-1| ≤ g (a+a-0) := (hc _ hp).2
  have hr : |b+b-(-1)| ≤ g (a+a-0) := (hc _ hn).2
  rw [he] at hq hr
  linarith [(abs_le.mp hq).1,(abs_le.mp hr).2]

theorem Width.exact (h : Width g) (e : (ℝ × ℝ) ≃L[ℝ] V 2) (z : V 2)
    (hn : 3 ≤ n) : Exact n ((fun p => z + e p) '' region g) := by
  let K := e '' region g
  have hk : Body K := h.body.image e
  rw [← image_image]
  apply (exact_iff _ (hk.translate z) n).mpr
  let T : ℝ × ℝ → V 2 := fun p => z + e p
  have hm : (uniform (volume.prod volume) (strip g)).map T =
      uniformOn ((fun x => z+x) '' K) := by
    rw [← h.region_eq, ← translate_law hk z,show T = (fun x => z+x) ∘ e from rfl,
      ← Measure.map_map (show Measurable (fun x => z+x) by fun_prop) e.continuous.measurable,
      uniform_image h.body _ volume e]
    rfl
  let s := n • z + e ((n:ℝ) * mean g,(0:ℝ))
  let L := {x : Fin n → V 2 | ∑ i, x i = s}
  have hl : MeasurableSet L := (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).measurableSet
  have hj : Joint L (fun _ => uniformOn ((fun x => z+x) '' K)) := by
    rw [← hm]
    apply (strip_coupling h hn).push (fun _ => T) (fun _ =>
      (continuous_const.add e.continuous).measurable) hl
    intro x hx
    change (∑ i, (1:ℝ) • x i) = ((n:ℝ)*mean g,0) at hx
    simp only [one_smul] at hx
    change ∑ i, (z + e (x i)) = s
    rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,← map_sum,hx]
  obtain ⟨π,hπ,hs,hm'⟩ := hj
  exact ⟨π,hπ,hm',s,hs⟩

end Strip
end Wang
