import SimplexDomination
import RowGluing

/-! The solid simplex comparison holds simultaneously in any number
of rows. The bodies may differ from row to row. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {d n : ℕ} {K : Fin n → Set (Vec d)} {w : Vec n} {T : ℝ}

def rows (K : Fin n → Set (Vec d)) (j : Fin (d+1)) (w : Vec n) (T : ℝ) :
    Set (Fin n → Vec (d+1) × Vec d) :=
  {p | ∀ i, Linked (K i) j (p i)} ∩
    {p | (fun i => (p i).1) ∈ level w (fun _ : Fin (d+1) => T)}

lemma rows_compact (h : ∀ i, Orthant (K i)) (j : Fin (d+1)) :
    IsCompact (rows K j w T) := by
  apply (isCompact_pi_infinite (fun i => linked_compact (h i) j)).inter_right
  exact (level_closed w _).preimage
    (continuous_pi (fun i => (continuous_apply i).fst))

theorem spare_rows (hd : 0 < d) (h : ∀ i, Orthant (K i))
    (j : Fin (d+1)) (ht : 0 < T) (hw : ∀ i, w i ∈ Icc (0:ℝ) T)
    (hs : ∑ i, w i = ((d+1:ℕ):ℝ)*T) :
    ∃ π : Measure (Fin n → Vec (d+1) × Vec d), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun p => (p i).1) = simple (d+1)) ∧
      (∀ i, π.map (fun p => (p i).2) = uniform volume (K i)) ∧
      ∀ᵐ p ∂π, p ∈ rows K j w T := by
  have hd' : 2 ≤ d+1 := by omega
  choose ρ hρ hx hy hl using fun i => simplex_domination (h i) hd j (simple_law hd')
  have he : (fun i => (ρ i).fst) = fun _ => simple (d+1) := funext hx
  have hf := frame_joint hd' w ht hw hs
  rw [← he] at hf
  have hj := joint_rows ρ hf (fun i => {p | Linked (K i) j p}) hl
    (rows_compact h j) (fun _ hu _ hv => ⟨hv,hu⟩)
  obtain ⟨π,hπ,ha,hm⟩ := hj
  refine ⟨π,hπ,fun i => ?_,fun i => ?_,ha⟩
  · rw [← hx i,← hm i,Measure.map_map measurable_fst (measurable_pi_apply _)]
    rfl
  · rw [← hy i,← hm i,Measure.map_map measurable_snd (measurable_pi_apply _)]
    rfl

def Capacity (K : Fin n → Set (Vec d)) (w : Vec n) (T : ℝ)
    (y : Fin n → Vec d) (s : Vec n) : Prop :=
  (∀ i, y i ∈ K i ∧ s i ∈ Icc (0:ℝ) 1 ∧
    (∃ u ∈ K i, y i = (1-s i) • u) ∧ ∀ v ∈ K i, y i + s i • v ∈ K i) ∧
  ∑ i, w i * s i = T ∧
  ∀ l, T ≤ ∑ i, w i * y i l

lemma rows_capacity (hw : ∀ i, w i ∈ Icc (0:ℝ) T) {j : Fin (d+1)}
    {p : Fin n → Vec (d+1) × Vec d} (hp : p ∈ rows K j w T) :
    Capacity K w T (fun i => (p i).2) (fun i => (p i).1 j) := by
  have hcol (l : Fin (d+1)) : ∑ i, w i * (p i).1 l = T := by
    have he := congrFun (show ∑ i, w i • (p i).1 = fun _ : Fin (d+1) => T from hp.2) l
    rwa [Finset.sum_apply] at he
  refine ⟨fun i => ⟨(hp.1 i).2.1,mem_unit (hp.1 i).1 j,(hp.1 i).2.2.2⟩,hcol j,fun l => ?_⟩
  exact (hcol (j.succAbove l)).symm.trans_le (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((hp.1 i).2.2.1 l) (hw i).1)

/-- Both the vector and the spare amount are random. The vector columns
have lower bounds, whereas the spare amount has a prescribed sum. -/
theorem capacity_coupling (hd : 0 < d) (h : ∀ i, Orthant (K i))
    (ht : 0 < T) (hw : ∀ i, w i ∈ Icc (0:ℝ) T)
    (hs : ∑ i, w i = ((d+1:ℕ):ℝ)*T) :
    ∃ π : Measure ((Fin n → Vec d) × Vec n), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun p => p.1 i) = uniform volume (K i)) ∧
      (∀ i, π.map (fun p => p.2 i) = beta d) ∧
      ∀ᵐ p ∂π, Capacity K w T p.1 p.2 := by
  let j : Fin (d+1) := 0
  obtain ⟨ρ,hρ,hx,hy,ha⟩ := spare_rows hd h j ht hw hs
  let F (p : Fin n → Vec (d+1) × Vec d) :=
    ((fun i => (p i).2),(fun i => (p i).1 j))
  have hf : Continuous F := by unfold F; fun_prop
  refine ⟨ρ.map F,Measure.isProbabilityMeasure_map hf.measurable.aemeasurable,fun i => ?_,
    fun i => ?_,?_⟩
  · rw [Measure.map_map (by fun_prop) hf.measurable]
    exact hy i
  · rw [Measure.map_map (by fun_prop) hf.measurable,← beta_projection hd j,← hx i,
      Measure.map_map (measurable_pi_apply j) (by fun_prop)]
    rfl
  · have hu : ∀ᵐ p ∂ρ.map F, p ∈ F '' rows K j w T := by
      apply (ae_map_iff hf.measurable.aemeasurable
        ((rows_compact h j).image hf).measurableSet).mpr
      exact ha.mono fun _ hp => mem_image_of_mem F hp
    apply hu.mono
    rintro _ ⟨q,hq,rfl⟩
    exact rows_capacity hw hq

end Wang.Radial
