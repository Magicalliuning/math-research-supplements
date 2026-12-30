import YangMillsGibbs

/-! A finite Wilson estimate for center flips on an arbitrary set of links.
Parity of incidence counts multiplicity, including on short periodic tori. -/
namespace YangMillsCenterSheet

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev Links (l : ℕ+) := Edge l → Bool

def oddFace (a : Links l) (p : Face l) : Bool :=
  let x := p.1
  let i := p.2.1.1
  let j := p.2.1.2
  xor (a (x,i)) (xor (a (x+Pi.single i 1,j)) (xor (a (x+Pi.single j 1,i)) (a (x,j))))

def flip (z : g.image) (a : Links l) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrRight fun e => MeasurableEquiv.mulLeft (if a e then z else 1)

private theorem prior_flip (C : WilsonFamily g) (z : g.image) (a : Links l) :
    MeasurePreserving (flip z a) (prior C l) (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  exact measurePreserving_pi (α := fun _ : Edge l => g.image) (β := fun _ : Edge l => g.image)
    _ _ (fun e => measurePreserving_mul_left C.haar (if a e then z else 1))

private abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
private def signed (b : Bool) (x : Mat g) := if b then -x else x

private theorem signed_mul (b c : Bool) (x y : Mat g) :
    signed b x * signed c y = signed (xor b c) (x*y) := by
  cases b <;> cases c <;> simp [signed]

private theorem star_signed (b : Bool) (x : Mat g) :
    star (signed b x) = signed b (star x) := by
  cases b <;> simp [signed]

private theorem flip_entry (z : g.image) (hz : z.val.val = -1)
    (a : Links l) (U : Configuration g l) (e : Edge l) :
    ((flip z a U) e).val.val = signed (a e) (U e).val.val := by
  change (((if a e then z else 1)*U e).val.val) = _
  cases a e
  · simp [signed]
  · simp only [if_true]
    change z.val.val * (U e).val.val = -(U e).val.val
    simp [hz]

private theorem face_flip (z : g.image) (hz : z.val.val = -1)
    (a : Links l) (U : Configuration g l) (p : Face l) :
    (plaquette (flip z a U) p.1 p.2.1.1 p.2.1.2).val.val =
      signed (oddFace a p) (plaquette U p.1 p.2.1.1 p.2.1.2).val.val := by
  let e := (p.1,p.2.1.1)
  let f := (p.1+Pi.single p.2.1.1 1,p.2.1.2)
  let h := (p.1+Pi.single p.2.1.2 1,p.2.1.1)
  let k := (p.1,p.2.1.2)
  change ((flip z a U) e).val.val * (((flip z a U) f).val.val *
    (star ((flip z a U) h).val.val * star ((flip z a U) k).val.val)) =
    signed (oddFace a p) ((U e).val.val * ((U f).val.val * (star (U h).val.val * star (U k).val.val)))
  simp only [flip_entry z hz, star_signed, signed_mul]
  rfl

def flux (a : Links l) (U : Configuration g l) : ℝ :=
  ∑ p : Face l, if oddFace a p then 1-cost U p else 0

private theorem cost_flip (z : g.image) (hz : z.val.val = -1)
    (a : Links l) (U : Configuration g l) (p : Face l) :
    cost (flip z a U) p = if oddFace a p then 2-cost U p else cost U p := by
  unfold cost
  rw [face_flip z hz]
  cases oddFace a p <;> simp [signed]
  ring

theorem action_flip (z : g.image) (hz : z.val.val = -1) (a : Links l) (U : Configuration g l) :
    wilsonEnergy (flip z a U) - wilsonEnergy U = 2 * flux a U := by
  change (∑ p : Face l, cost (flip z a U) p) - ∑ p : Face l, cost U p = _
  rw [← Finset.sum_sub_distrib, flux, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [cost_flip z hz]
  cases oddFace a p <;> simp
  ring

theorem flux_flip (z : g.image) (hz : z.val.val = -1) (a : Links l) (U : Configuration g l) :
    flux a (flip z a U) = - flux a U := by
  unfold flux
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [cost_flip z hz]
  cases oddFace a p <;> simp
  ring

/-- The finite-law tail identity allows arbitrary invariant weights, also on odd tori. -/
theorem weighted_tail (C : WilsonFamily g) (z : g.image) (hz : z.val.val = -1)
    (a : Links l) (β h : ℝ) (B : Configuration g l → ℝ)
    (hB : ∀ U, B (flip z a U) = B U) :
    (∫ U, if flux a U ≤ -h then B U else 0 ∂wilsonLaw g l β C.haar) =
      ∫ U, if h ≤ flux a U then Real.exp (-2*β*flux a U)*B U else 0 ∂wilsonLaw g l β C.haar := by
  rw [gibbs_integral, gibbs_integral]
  congr 1
  rw [← (prior_flip C z a).integral_comp' (fun U => raw β U * (if flux a U ≤ -h then B U else 0))]
  apply integral_congr_ae
  filter_upwards with U
  simp only [flux_flip z hz, neg_le_neg_iff, hB]
  by_cases ht : h ≤ flux a U
  · simp only [ht, if_true]
    have hw := action_flip z hz a U
    have he : -β * wilsonEnergy (flip z a U) = -β * wilsonEnergy U + (-2*β*flux a U) := by
      rw [sub_eq_iff_eq_add.mp hw]
      ring
    simp [raw, he, Real.exp_add, mul_assoc]
  · simp [ht]

theorem weighted_tail_le (C : WilsonFamily g) (z : g.image) (hz : z.val.val = -1)
    (a : Links l) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (B : Configuration g l → ℝ)
    (hB : ∀ U, B (flip z a U) = B U) (hpos : ∀ U, 0 ≤ B U)
    (hi : Integrable B (wilsonLaw g l β C.haar)) :
    (∫ U, if flux a U ≤ -h then B U else 0 ∂wilsonLaw g l β C.haar) ≤
      Real.exp (-2*β*h) * ∫ U, B U ∂wilsonLaw g l β C.haar := by
  rw [weighted_tail C z hz a β h B hB, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · refine Filter.Eventually.of_forall fun U => ?_
    change 0 ≤ if h ≤ flux a U then Real.exp (-2*β*flux a U)*B U else 0
    split
    · exact mul_nonneg (Real.exp_pos _).le (hpos U)
    · exact le_rfl
  · exact hi.const_mul _
  · refine Filter.Eventually.of_forall fun U => ?_
    change (if h ≤ flux a U then Real.exp (-2*β*flux a U)*B U else 0) ≤ Real.exp (-2*β*h)*B U
    split_ifs with ht
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht (by linarith))) (hpos U)
    · exact mul_nonneg (Real.exp_pos _).le (hpos U)

end
end YangMillsCenterSheet
