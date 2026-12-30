import YangMillsRegionalCurvature

namespace YangMillsRegionSelection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsRegionalCurvature MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem self_neighborhood (p : Face l) : p ∈ neighborhood (pivot p) := by
  obtain ⟨x,d⟩ := p
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,Finset.mem_insert_self ..⟩

/-- Removing later faces that touch just the chosen base pivot costs at most
six faces. There is no requirement that the chosen faces be edge-disjoint. -/
theorem select_faces (R : Finset (Face l)) :
    ∃ ps : List (Face l), (∀ p ∈ ps, p ∈ R) ∧ R.card ≤ 6*ps.length ∧
      ps.Pairwise (fun p a => a ∉ neighborhood (pivot p)) ∧
      ∀ U : Configuration g l, total ps U ≤ ∑ p ∈ R, cost U p := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ne
    · exact ⟨[],by simp,by simp,by simp,by simp [total]⟩
    obtain ⟨p,hp⟩ := ne
    let s := R \ neighborhood (pivot p)
    have sub : s ⊆ R := Finset.sdiff_subset
    have absent : p ∉ s := fun h => (Finset.mem_sdiff.mp h).2 (self_neighborhood p)
    have proper : s ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => absent (h ▸ hp)⟩
    obtain ⟨ps,inS,count,sep,weight⟩ := ih s proper
    refine ⟨p::ps,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact sub (inS a ha)
    · have split := Finset.card_sdiff_add_card_inter R (neighborhood (pivot p))
      have cap := (Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := neighborhood (pivot p)))).trans (neighborhood_card_le _)
      change R.card ≤ 6*(ps.length+1)
      dsimp only [s] at count
      omega
    · exact List.pairwise_cons.mpr ⟨fun a ha => (Finset.mem_sdiff.mp (inS a ha)).2,sep⟩
    · intro U
      have small : insert p s ⊆ R := Finset.insert_subset hp sub
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg small (fun i _ _ => (unitary_trace_cost_bounds
        (plaquette U i.1 i.2.val.1 i.2.val.2)).1)
      rw [Finset.sum_insert absent] at hsum
      exact (add_le_add (le_refl (cost U p)) (weight U)).trans hsum

/-- Uniform large-deviation bound for any specified nonrandom region;
the size and shape of the region are unrestricted. -/
theorem region_lower_tail (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 1 ≤ β)
      (R : Finset (Face l)),
      (∫ U, if ∑ p ∈ R, cost U p ≤ c*R.card/β then (1:ℝ) else 0 ∂wilsonLaw g l β C.haar) ≤
        Real.exp (-(Real.log 2/6)*(R.card:ℝ)) := by
  obtain ⟨c,cp,tail⟩ := regional_tail hg
  refine ⟨c/6,by positivity,?_⟩
  intro C l hl β hb R
  have bp : 0 < β := by linarith
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := YangMillsReplica.law_probability C bp.le
  obtain ⟨ps,_,card,sep,sw⟩ := select_faces (g := g) R
  have n : (R.card:ℝ) ≤ 6*ps.length := by exact_mod_cast card
  have hcut : c/6*R.card/β ≤ c*ps.length/β := by
    apply div_le_div_of_nonneg_right _ bp.le
    nlinarith [mul_le_mul_of_nonneg_left n cp.le]
  have scont (s : List (Face l)) : Continuous (total (g := g) s) := by
    induction s with
    | nil => exact continuous_const
    | cons p s ih => exact (YangMillsPlaquette.cost_cont p).add ih
  let A := {U : Configuration g l | total ps U ≤ c*ps.length/β}
  have hA : MeasurableSet A := (isClosed_le (scont ps) continuous_const).measurableSet
  have integ : Integrable (fun U => if U ∈ A then (1:ℝ) else 0) (wilsonLaw g l β C.haar) :=
    (integrable_const (1:ℝ)).indicator hA
  have h := integral_mono_of_nonneg (μ := wilsonLaw g l β C.haar)
    (f := fun U => if ∑ p ∈ R, cost U p ≤ c/6*R.card/β then (1:ℝ) else 0)
    (Filter.Eventually.of_forall fun U => by dsimp only; split <;> norm_num) integ
    (Filter.Eventually.of_forall fun U => by
      dsimp only
      split_ifs with h h' h'
      · rfl
      · exact False.elim (h' ((sw U).trans (h.trans hcut)))
      · norm_num
      · rfl)
  refine h.trans ((tail C l hl β hb ps sep).trans ?_)
  rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left n (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

end
end YangMillsRegionSelection
