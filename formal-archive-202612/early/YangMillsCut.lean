import YangMillsGibbs
namespace YangMillsCut
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem compact_image (g : GaugeGroup) : CompactSpace g.image := by
  let I := Fin (g.n+1)
  let B : Set (I → I → ℂ) := univ.pi fun _ => univ.pi fun _ => Metric.closedBall (0:ℂ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hU : IsCompact (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) := by
    have hclosed : IsClosed (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) :=
      isClosed_unitary (R := Matrix I I ℂ)
    apply hB.of_isClosed_subset hclosed
    intro A hA i _ j _
    let M : Matrix I I ℂ := A
    have hu : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hA
    have row : ∑ k, Complex.normSq (M i k) = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.re_sum] using
        congrArg (fun M : Matrix I I ℂ => (M i i).re) hu
    have h := Finset.single_le_sum (f := fun k => Complex.normSq (M i k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    rw [row, Complex.normSq_eq_norm_sq] at h
    change dist (M i j) 0 ≤ 1
    rw [dist_zero_right]
    nlinarith [norm_nonneg (M i j)]
  let : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.mp hU
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact


def side (m : Mask l) (b : Bool) (U : Configuration g l) : ℝ :=
  ∑ p : Face l, if m (bottom p) = b ∧ m (topTime p) = b then cost U p else 0

def seams (m : Mask l) := Finset.univ.filter fun p : Face l => m (bottom p) ≠ m (topTime p)
def seam (m : Mask l) (U : Configuration g l) := ∑ p ∈ seams m, cost U p

theorem partition_action (m : Mask l) (U : Configuration g l) :
    side m true U+side m false U+seam m U = wilsonEnergy U := by
  unfold side seam seams
  rw [Finset.sum_filter]
  change _ = ∑ p, cost U p
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases m (bottom p) <;> cases m (topTime p) <;> simp

theorem side_cont (m : Mask l) (b : Bool) : Continuous (side (g := g) m b) := by
  unfold side
  apply continuous_finsetSum
  intro p _
  by_cases h : m (bottom p) = b ∧ m (topTime p) = b
  · simpa only [if_pos h] using cost_cont (g := g) p
  · simp only [if_neg h]
    exact continuous_const

theorem seam_cont (m : Mask l) : Continuous (seam (g := g) m) :=
  continuous_finsetSum _ fun p _ => cost_cont p

theorem side_agrees (m : Mask l) (b : Bool) (U V : Configuration g l)
    (ha : ∀ e : Edge l, m (e.1 timeAxis) = b → U e = V e) : side m b U = side m b V := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : m (bottom p) = b ∧ m (topTime p) = b
  · simp only [if_pos h]
    have hn : p.2.val.1 ≠ timeAxis := ne_of_lt (p.2.property.trans_le (Fin.le_last _))
    have hh : (p.1+Pi.single p.2.val.1 1 : Site l) timeAxis = bottom p := by simp [bottom, Ne.symm hn]
    have h1 := ha (p.1,p.2.val.1) h.1
    have h2 := ha (p.1+Pi.single p.2.val.1 1,p.2.val.2) (by simpa only [hh] using h.1)
    have h3 := ha (p.1+Pi.single p.2.val.2 1,p.2.val.1) h.2
    have h4 := ha (p.1,p.2.val.2) h.1
    simp only [cost,plaquette,h1,h2,h3,h4]
  · simp only [if_neg h]

theorem prior_independent (C : WilsonFamily g) (m : Mask l) (F G : Configuration g l → ℂ)
    (hf : Supported F m true) (hg : Supported G m false) (cf : Continuous F) (cg : Continuous G) :
    (∫ U, F U*G U ∂prior C l) = (∫ U, F U ∂prior C l) * ∫ U, G U ∂prior C l := by
  let : IsProbabilityMeasure C.haar := C.probability
  have h := connected_continuous C (β := 0) le_rfl [m] (by simp) F G
    (fun n hn => by simpa using List.mem_singleton.mp hn ▸ hf)
    (fun n hn => by simpa using List.mem_singleton.mp hn ▸ hg) cf cg
  simpa [factors, bias, wilsonLaw, prior, sub_eq_zero] using h

theorem wilson_complex (C : WilsonFamily g) (β : ℝ) (F : Configuration g l → ℂ) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) =
      (∫ U, (raw β U:ℂ)*F U ∂prior C l) / (part C l β:ℂ) := by
  have hd : Measurable (fun U : Configuration g l => raw β U / part C l β) :=
    ((Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _).measurable
  change (∫ U, F U ∂(prior C l).withDensity (fun U => ENNReal.ofReal (raw β U / part C l β))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F, ← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  have hz : 0 ≤ raw β U / part C l β := div_nonneg (Real.exp_pos _).le (part_pos C l β).le
  rw [ENNReal.toReal_ofReal hz, Complex.real_smul, Complex.ofReal_div]
  ring

end
end YangMillsCut
