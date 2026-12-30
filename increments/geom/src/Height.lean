import Weighted
import WeightedTest
import SimplexSlice

/- Weighted coupling of all the heights needed for pyramids, including
the interval. The frame and simplex distribution lemmas come from SimplexCone. -/
noncomputable section
open MeasureTheory Set Filter SimplexCone
namespace Wang

variable {m d n : ℕ}

lemma frame_joint (hm : 2 ≤ m) (w : Vec n) {T : ℝ} (ht : 0 < T)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) T) (hs : ∑ i, w i = (m:ℝ)*T) :
    Joint (level w (fun _ : Fin m => T)) (fun _ => simple m) := by
  let C : Set (Fin n → Vec m) :=
    {x | ∀ i, x i ∈ Δ m} ∩ level w (fun _ : Fin m => T)
  have hc : IsCompact C :=
    (isCompact_pi_infinite fun _ : Fin n => isCompact_stdSimplex ℝ (Fin m)).inter_right
      (level_closed _ _)
  have hne : C.Nonempty := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    refine ⟨fun _ _ => 1 / (m:ℝ), fun i => ⟨fun j => by dsimp; positivity, ?_⟩, ?_⟩
    · simp [Finset.sum_const, nsmul_eq_mul, hm']
    · change (∑ i, w i • (fun _ : Fin m => 1 / (m:ℝ))) = _
      rw [← Finset.sum_smul, hs]
      funext j
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
  have := (simple_law hm).prob
  suffices h : Joint C (fun _ => simple m) by
    obtain ⟨π,hπ,hC,hp⟩ := h
    exact ⟨π,hπ,hC.mono fun _ ht => ht.2,hp⟩
  apply JointMoment.joint hc
  intro f
  have hcont : Continuous (fun x : Fin n → Vec m => ∑ i, f i (x i)) :=
    continuous_finsetSum _ fun i _ => (f i).continuous.comp (continuous_apply i)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  refine ⟨x,hx,weighted_test hm w ht hw hs (fun i => f i) (fun i => (f i).continuous) ?_⟩
  intro z hz hz'
  refine hmin (show z ∈ C from ⟨hz,?_⟩)
  change (∑ i, w i • z i) = _
  funext j
  rw [Finset.sum_apply]
  exact hz' j

private lemma law_exists (hd : 0 < d) : ∃ μ : Measure (Vec d), Law μ := by
  by_cases h : 2 ≤ d
  · exact ⟨_,simple_law h⟩
  have : d = 1 := by omega
  subst d
  let z : Vec 1 := fun _ => 1
  refine ⟨Measure.dirac z, inferInstance, ?_, ?_⟩
  · have hz : z ∈ Δ 1 := ⟨fun _ => zero_le_one, by simp [z]⟩
    simp [hz]
  · intro a _ ha
    have hz : z ∈ Ici a := by
      intro j
      rw [Fin.sum_univ_one] at ha
      rwa [Subsingleton.elim j 0]
    rw [Measure.real, Measure.dirac_apply_of_mem hz]
    simp

lemma beta_projection (hd : 0 < d) (j : Fin (d+1)) :
    (simple (d+1)).map (fun z => z j) = beta d := by
  obtain ⟨μ,hμ⟩ := law_exists hd
  have := hμ.prob
  rw [(simple_law (show 2 ≤ d+1 by omega)).ext (insert_law hμ hd j),
    Measure.map_map (measurable_pi_apply j) (insert_cont j).measurable]
  have he : (fun z : Vec (d+1) => z j) ∘ (fun p : ℝ × Vec d =>
      SimplexCone.insert j p.1 p.2) = Prod.fst :=
    funext fun p => insert_same j p.1 p.2
  rw [he, Measure.map_fst_prod, measure_univ, one_smul]

theorem height_joint (hd : 0 < d) (w : Vec n) {T : ℝ} (ht : 0 < T)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) T) (hs : ∑ i, w i = ((d+1:ℕ):ℝ)*T) :
    Joint (level w T) (fun _ => beta d) := by
  have hj := frame_joint (m := d+1) (by omega) w ht hw hs
  rw [← beta_projection hd 0]
  apply hj.push (fun _ z => z 0) (fun _ => measurable_pi_apply _)
    (level_closed _ _).measurableSet
  intro x hx
  have hz := congrFun (show ∑ i, w i • x i = fun _ : Fin (d+1) => T from hx) 0
  rw [Finset.sum_apply] at hz
  exact hz

theorem height_weighted (hd : 0 < d) :
    Weighted (beta d) (d+1) (1 / ((d:ℝ)+1)) := by
  intro n w T ht hw hs
  rw [smul_eq_mul, hs, Nat.cast_add, Nat.cast_one,
    show ((d:ℝ)+1) * T * (1 / (d+1)) = T by field_simp]
  exact height_joint hd w ht hw hs

end Wang
