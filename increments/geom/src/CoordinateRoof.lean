import RadialLaw
import SteinerMeasure

/-! The upper endpoint of a coordinate slice. Horizontal lower
endpoints need not vanish. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open Wang.Steiner
namespace Wang.Radial

variable {k : ℕ} {K : Set (Vec (k+1))}

def omitCoord (i : Fin (k+1)) (x : Vec (k+1)) : Vec k :=
  fun j => x (i.succAbove j)

lemma omit_cont (i : Fin (k+1)) : Continuous (omitCoord i) :=
  continuous_pi fun _ => continuous_apply _

lemma omit_line (i : Fin (k+1)) (u : Vec k) (t : ℝ) :
    omitCoord i (line i u t) = u := funext (other i u t)

lemma restore (i : Fin (k+1)) (x : Vec (k+1)) :
    line i (omitCoord i x) (x i) = x := by
  funext j
  refine i.succAboveCases (same i _ _) (fun l => ?_) j
  exact other i _ _ l

def high (K : Set (Vec (k+1))) (i : Fin (k+1)) (u : Vec k) :=
  sSup (Insert.insert (0:ℝ) (line i u ⁻¹' K))

def roof (K : Set (Vec (k+1))) (i : Fin (k+1)) (x : Vec (k+1)) :=
  line i (omitCoord i x) (high K i (omitCoord i x))

lemma high_meas (hk : IsCompact K) (i : Fin (k+1)) : Measurable (high K i) := by
  apply measurable_of_Ici
  intro t
  have hc (u : Vec k) := (slice_compact hk i u).insert (0:ℝ)
  by_cases ht : t ≤ 0
  · have hu : high K i ⁻¹' Ici t = univ := by
      ext u
      exact iff_of_true (ht.trans (le_csSup (hc u).bddAbove (mem_insert _ _))) trivial
    rw [hu]
    exact MeasurableSet.univ
  have he : high K i ⁻¹' Ici t = omitCoord i '' (K ∩ {x | t ≤ x i}) := by
    ext u
    constructor
    · intro hu
      have hh : high K i u ∈ Insert.insert (0:ℝ) (line i u ⁻¹' K) :=
        (hc u).sSup_mem ⟨_,mem_insert _ _⟩
      rcases hh with h|h
      · exact (ht ((show t ≤ high K i u from hu).trans_eq h)).elim
      refine ⟨line i u (high K i u),⟨h,?_⟩,omit_line _ _ _⟩
      change t ≤ line i u _ i
      rwa [same]
    · rintro ⟨x,⟨hx,hxi⟩,rfl⟩
      have hx' : x i ∈ line i (omitCoord i x) ⁻¹' K := by rwa [mem_preimage,restore]
      exact (show t ≤ x i from hxi).trans (le_csSup (hc _).bddAbove (mem_insert_of_mem _ hx'))
  rw [he]
  exact ((hk.inter_right (isClosed_le continuous_const (continuous_apply _))).image
    (omit_cont i)).measurableSet

lemma roof_meas (hk : IsCompact K) (i : Fin (k+1)) : Measurable (roof K i) := by
  apply measurable_pi_lambda
  intro j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp only [roof,same]
    exact (high_meas hk i).comp (omit_cont i).measurable
  · simp only [roof,other,omitCoord]
    exact measurable_pi_apply _

lemma roof_bound (hk : IsCompact K) (i : Fin (k+1)) {x y : Vec (k+1)}
    (hy : y ∈ K) (he : omitCoord i x = omitCoord i y) : y ≤ roof K i x := by
  intro j
  unfold roof
  rw [he]
  refine i.succAboveCases ?_ (fun l => ?_) j
  · rw [same]
    exact le_csSup ((slice_compact hk i _).insert 0).bddAbove
      (mem_insert_of_mem _ (by rwa [mem_preimage,restore]))
  · rw [other]; exact le_rfl

lemma roof_line (K : Set (Vec (k+1))) (i : Fin (k+1)) (u : Vec k) (t : ℝ) :
    roof K i (line i u t) = line i u (high K i u) := by rw [roof,omit_line]

lemma slice_bounds (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (i : Fin (k+1)) (u : Vec k) (hne : (line i u ⁻¹' K).Nonempty) :
    ∃ a, 0 ≤ a ∧ a ≤ high K i u ∧ line i u ⁻¹' K = Icc a (high K i u) := by
  let S := line i u ⁻¹' K
  have hc := slice_compact hk i u
  let a := sInf S
  let b := sSup S
  have ha : a ∈ S := hc.sInf_mem hne
  have hb : b ∈ S := hc.sSup_mem hne
  have ha0 : 0 ≤ a := by simpa only [same,Pi.zero_apply] using hn _ ha i
  have hab : a ≤ b := csInf_le hc.bddBelow hb
  have he : high K i u = b := by
    apply le_antisymm
    · apply csSup_le ⟨_,mem_insert _ _⟩
      rintro x (rfl | hx)
      · exact ha0.trans hab
      · exact le_csSup hc.bddAbove hx
    · exact le_csSup (hc.insert 0).bddAbove (mem_insert_of_mem _ hb)
  rw [he]
  exact ⟨a,ha0,hab,subset_antisymm
    (fun _ hx => ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩)
    ((slice_convex hv i u).ordConnected.out ha hb)⟩

lemma split_lines (hk : IsCompact K) (i : Fin (k+1)) {g : Vec (k+1) → ℝ}
    (hg : IntegrableOn g K) :
    (∫ x in K, g x) = (∫ u : Vec k, ∫ t in line i u ⁻¹' K, g (line i u t)) ∧
    Integrable (fun u : Vec k => ∫ t in line i u ⁻¹' K, g (line i u t)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).symm
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).symm
  have hi := (hm.integrable_comp_emb e.measurableEmbedding).mpr
    (hg.integrable_indicator hk.measurableSet)
  let G := fun z : ℝ × Vec k => K.indicator g (line i z.2 z.1)
  have hi' : Integrable G ((volume : Measure ℝ).prod (volume : Measure (Vec k))) := hi
  have he (u : Vec k) : (∫ t in line i u ⁻¹' K, g (line i u t)) =
      ∫ t, G (t,u) := by
    rw [← integral_indicator (hk.measurableSet.preimage (line_cont i u).measurable)]
    rfl
  simp only [he]
  refine ⟨?_,hi'.integral_prod_right⟩
  rw [← integral_indicator hk.measurableSet,← hm.integral_comp e.measurableEmbedding,
    ← integral_prod_symm G hi']
  rfl

end Wang.Radial
