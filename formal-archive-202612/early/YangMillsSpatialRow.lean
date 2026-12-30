import YangMillsSpatialOscillation
import YangMillsCut
import YangMillsResponse

namespace YangMillsSpatialOscillation
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsPlaquette
open MeasureTheory Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private instance imageSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem half_cont (β : ℝ) : Continuous (halfWeight (g := g) (l := l) β) := by
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  unfold spatialEnergy
  apply continuous_finsetSum
  intro p _
  apply penalty_cont.comp
  change Continuous (fun U : Slice g l => spatialFace U p.1 p.2.1.1 p.2.1.2)
  unfold spatialFace
  exact (continuous_apply _).mul ((continuous_apply _).mul
    ((continuous_apply _).inv.mul (continuous_apply _).inv))

def row (C : WilsonFamily g) (β : ℝ) (U : Slice g l) :=
  halfWeight β U * ∫ V, slabWeight C β U V * halfWeight β V ∂boundaryHaar C l

private def incrementProduct (β : ℝ) (X : Slice g l) : ℝ :=
  ∏ e, incrementWeight β (X e)

private theorem increments_cont (β : ℝ) :
    Continuous (incrementProduct (g := g) (l := l) β) := by
  apply continuous_finsetProd
  intro e _
  apply Real.continuous_exp.comp
  exact continuous_const.mul (penalty_cont.comp (continuous_apply e).inv)

private theorem row_convolution (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (Z : Slice g l) :
    row C β Z = halfWeight β Z * ∫ X, incrementProduct β X *
        halfWeight β (X*Z) ∂boundaryHaar C l := by
  change _ = halfWeight β Z * ∫ X, (∏ e, incrementWeight β (X e)) *
    halfWeight β (fun e => X e * Z e) ∂boundaryHaar C l
  simpa only [row, mul_one] using
    wilson_spatial_transfer C hb Z (fun _ => 1) (fun _ _ => rfl)
      measurable_const (b := 1) (fun _ => by simp)

/-- In the genuine finite-volume symmetric kernel, the constant test does
not map to a constant for any positive coupling. -/
theorem row_nonconstant (C : WilsonFamily g) (hg : g.IsSimple) (l : ℕ+)
    {β : ℝ} (hb : 0 < β) :
    ∃ U V : Slice g l, row C β U < row C β V := by
  classical
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : OpensMeasurableSpace (Slice g l) :=
    Pi.opensMeasurableSpace (ι := SpatialEdge l) (X := fun _ => g.image)
  let μ := boundaryHaar C l
  let h := halfWeight (g := g) (l := l) β
  let k := incrementProduct (g := g) (l := l) β
  have ch : Continuous h := half_cont β
  have ck : Continuous k := increments_cont β
  have pk (X : Slice g l) : 0 < k X := Finset.prod_pos (fun e _ => Real.exp_pos _)
  have ph (U : Slice g l) : 0 < h U := (halfWeight_bounds hb.le U).1
  obtain ⟨c,hc,hwit⟩ := simple_halfWeight_oscillation hg
  obtain ⟨V,W,hw⟩ := hwit l
  have hV : halfWeight β V = 1 := (hw β).1
  have hW : halfWeight β W < 1 := by
    rw [(hw β).2, Real.exp_lt_one_iff]
    have hl : 0 < (l.val : ℝ) := by exact_mod_cast l.property
    exact neg_neg_of_pos (mul_pos (mul_pos hc hb) (pow_pos hl _))
  obtain ⟨U,_,hU⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ch.continuousOn
  have low (Z : Slice g l) : halfWeight β U ≤ halfWeight β Z := hU (Set.mem_univ Z)
  have up (Z : Slice g l) : halfWeight β Z ≤ halfWeight β V := by rw [hV]; exact (halfWeight_bounds hb.le Z).2
  have uv : halfWeight β U < halfWeight β V := (low W).trans_lt (hW.trans_eq hV.symm)
  let B (Z : Slice g l) (X : Slice g l) := halfWeight β (X * Z)
  have cB (Z : Slice g l) : Continuous (B Z) := ch.comp (continuous_id.mul continuous_const)
  have rowEq (Z : Slice g l) : row C β Z = halfWeight β Z * ∫ X, k X * B Z X ∂μ :=
    row_convolution C hb.le Z
  have ltmean (Z : Slice g l) :
      halfWeight β U * (∫ X, k X ∂μ) < ∫ X, k X * B Z X ∂μ := by
    have cont := ck.mul ((cB Z).sub (continuous_const (y := halfWeight β U)))
    have hp := integral_pos_of_integrable_nonneg_nonzero (μ := μ) cont
      (YangMillsResponse.compact_int μ cont)
      (fun X => mul_nonneg (pk X).le (sub_nonneg.mpr (low (X*Z))))
      (x := V*Z⁻¹) (by
        change k _ * (halfWeight β ((V*Z⁻¹)*Z)-halfWeight β U) ≠ 0
        rw [inv_mul_cancel_right]
        exact mul_ne_zero (pk _).ne' (sub_ne_zero.mpr uv.ne'))
    change 0 < ∫ X, k X * (B Z X - halfWeight β U) ∂μ at hp
    simp_rw [mul_sub] at hp
    have i₁ : Integrable (fun X => k X * B Z X) μ := YangMillsResponse.compact_int μ (ck.mul (cB Z))
    have i₂ : Integrable (fun X => k X * halfWeight β U) μ := (YangMillsResponse.compact_int μ ck).mul_const _
    rw [integral_sub i₁ i₂, integral_mul_const] at hp
    linarith
  have lemean (Z : Slice g l) : (∫ X, k X * B Z X ∂μ) ≤
      halfWeight β V * (∫ X, k X ∂μ) := by
    rw [mul_comm, ← integral_mul_const]
    exact integral_mono (YangMillsResponse.compact_int μ (ck.mul (cB Z)))
      ((YangMillsResponse.compact_int μ ck).mul_const _) (fun X =>
        mul_le_mul_of_nonneg_left (up (X*Z)) (pk X).le)
  refine ⟨U,V,?_⟩
  rw [rowEq, rowEq]
  calc
    _ ≤ halfWeight β U * (halfWeight β V * (∫ X, k X ∂μ)) :=
      mul_le_mul_of_nonneg_left (lemean U) (ph U).le
    _ = halfWeight β V * (halfWeight β U * (∫ X, k X ∂μ)) := by ring
    _ < _ := mul_lt_mul_of_pos_left (ltmean V) (ph V)

/-- The genuine Wilson row is continuous; Haar almost-everywhere equality
to a constant would therefore be pointwise equality. -/
theorem continuous_row (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (l : ℕ+) :
    Continuous (row (l := l) C β) := by
  classical
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : OpensMeasurableSpace (Slice g l) :=
    Pi.opensMeasurableSpace (ι := SpatialEdge l) (X := fun _ => g.image)
  let f (Z X : Slice g l) := incrementProduct β X * halfWeight β (X*Z)
  have cf : Continuous f.uncurry :=
    ((increments_cont β).comp continuous_snd).mul
      ((half_cont β).comp (continuous_snd.mul continuous_fst))
  have ci : Continuous (fun Z => ∫ X, f Z X ∂boundaryHaar C l) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := boundaryHaar C l) cf (s := Set.univ) isCompact_univ
  have eq : row (l := l) C β = fun Z => halfWeight β Z * ∫ X, f Z X ∂boundaryHaar C l :=
    funext (row_convolution C hb)
  rw [eq]
  exact (half_cont β).mul ci

/-- Even as Haar equivalence classes, the constant test and its Wilson
transfer image are not proportional at positive coupling. -/
theorem row_not_ae_constant (C : WilsonFamily g) (hg : g.IsSimple) (l : ℕ+)
    {β : ℝ} (hb : 0 < β) :
    ¬ ∃ r : ℝ, row C β =ᵐ[boundaryHaar C l] fun _ => r := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : OpensMeasurableSpace (Slice g l) :=
    Pi.opensMeasurableSpace (ι := SpatialEdge l) (X := fun _ => g.image)
  obtain ⟨U,V,huv⟩ := row_nonconstant C hg l hb
  rintro ⟨r,hr⟩
  have eq := ((continuous_row C hb.le l).ae_eq_iff_eq (boundaryHaar C l) continuous_const).mp hr
  rw [eq] at huv
  exact (lt_irrefl r) huv

/-- A positive ground-state transform cannot make the global effective spatial
weight uniformly comparable to a constant. Any two global bounds for its
pointwise representative have ratio at least exponential in the spatial volume. -/
theorem ground_effective_weight_range (C : WilsonFamily g) (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ (l : ℕ+) (β ρ L H : ℝ) (ψ : Slice g l → ℝ),
      0 ≤ β → 0 < ρ → 0 < L →
      (∀ U, L ≤ halfWeight β U * ψ U ∧ halfWeight β U * ψ U ≤ H) →
      (∀ U, halfWeight β U * (∫ V, slabWeight C β U V * (halfWeight β V * ψ V)
        ∂boundaryHaar C l) = ρ * ψ U) →
      Real.exp (c*β*(l.val:ℝ)^3) * L ≤ H := by
  classical
  obtain ⟨c,hc,hwit⟩ := simple_halfWeight_oscillation hg
  refine ⟨c,hc,?_⟩
  intro l β ρ L H ψ hb hr hL hw he
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : OpensMeasurableSpace (Slice g l) :=
    Pi.opensMeasurableSpace (ι := SpatialEdge l) (X := fun _ => g.image)
  let μ := boundaryHaar C l
  let w := fun V => halfWeight β V * ψ V
  let A (U : Slice g l) := ∫ V, slabWeight C β U V * w V ∂μ
  let Z := ∫ X, incrementProduct (g := g) (l := l) β X ∂μ
  have zpos : 0 < Z := integral_pos_of_integrable_nonneg_nonzero
    (increments_cont β) (YangMillsResponse.compact_int μ (increments_cont β))
    (fun X => (Finset.prod_pos fun e _ => Real.exp_pos _).le)
    (x := (1 : Slice g l)) (Finset.prod_pos fun e _ => Real.exp_pos _).ne'
  have mass (S : Slice g l) : (∫ V, slabWeight C β S V ∂μ) = Z := by
    change (∫ V, slabWeight C β S V ∂boundaryHaar C l) =
      ∫ X, ∏ e, incrementWeight β (X e) ∂boundaryHaar C l
    simpa only [mul_one] using slab_convolution C hb S (fun _ => 1)
      (fun _ _ => rfl) measurable_const (b := 1) (fun _ => by simp)
  have hS (S V : Slice g l) : 0 ≤ slabWeight C β S V :=
    (Real.exp_pos _).le.trans (slabWeight_bounds C hb S V).1
  have eqn (S : Slice g l) : halfWeight β S ^ 2 * A S = ρ * w S := by
    dsimp only [A,w,μ]
    calc
      _ = halfWeight β S * (halfWeight β S * ∫ V, slabWeight C β S V *
        (halfWeight β V * ψ V) ∂boundaryHaar C l) := by ring
      _ = halfWeight β S * (ρ*ψ S) := congrArg (halfWeight β S * ·) (he S)
      _ = _ := by ring
  have hi0 (S : Slice g l) : Integrable (slabWeight C β S) μ := by
    by_contra hn
    exact zpos.ne (by rw [← mass S, integral_undef hn])
  have hi (S : Slice g l) : Integrable (fun V => slabWeight C β S V * w V) μ := by
    by_contra hn
    have hz : A S = 0 := integral_undef hn
    have eq := eqn S
    rw [hz,mul_zero] at eq
    exact (mul_pos hr (hL.trans_le (hw S).1)).ne eq
  have bounds (S : Slice g l) : Z*L ≤ A S ∧ A S ≤ Z*H := by
    rw [← mass S]
    constructor
    · rw [← integral_mul_const]
      exact integral_mono ((hi0 S).mul_const _) (hi S) (fun V =>
        mul_le_mul_of_nonneg_left (hw V).1 (hS S V))
    · rw [← integral_mul_const]
      exact integral_mono (hi S) ((hi0 S).mul_const _) (fun V =>
        mul_le_mul_of_nonneg_left (hw V).2 (hS S V))
  obtain ⟨F,B,hFB⟩ := hwit l
  let t := c*β*(l.val:ℝ)^3
  let d := Real.exp (-t)
  have hd : 0 < d := Real.exp_pos _
  have hH : 0 < H := hL.trans_le ((hw F).1.trans (hw F).2)
  have hiF : Z*L ≤ ρ*H := by
    have eq := eqn F
    rw [(hFB β).1, one_pow, one_mul] at eq
    exact ((bounds F).1.trans_eq eq).trans (mul_le_mul_of_nonneg_left (hw F).2 hr.le)
  have loB : ρ*L ≤ d^2*(Z*H) := by
    have eq := eqn B
    rw [(hFB β).2] at eq
    exact ((mul_le_mul_of_nonneg_left (hw B).1 hr.le).trans_eq eq.symm).trans
      (mul_le_mul_of_nonneg_left (bounds B).2 (sq_nonneg d))
  have hs : Z*(L*L) ≤ Z*((d*H)*(d*H)) := calc
    _ = (Z*L)*L := by ring
    _ ≤ (ρ*H)*L := mul_le_mul_of_nonneg_right hiF hL.le
    _ = H*(ρ*L) := by ring
    _ ≤ H*(d^2*(Z*H)) := mul_le_mul_of_nonneg_left loB hH.le
    _ = _ := by ring
  have hs' := le_of_mul_le_mul_left hs zpos
  have hLH : L ≤ d*H := by
    by_contra! bad
    nlinarith only [mul_pos (sub_pos.mpr bad) (add_pos hL (mul_pos hd hH)), hs']
  change Real.exp t * L ≤ H
  calc
    _ ≤ Real.exp t * (d*H) := mul_le_mul_of_nonneg_left hLH (Real.exp_pos t).le
    _ = H := by rw [← mul_assoc, show Real.exp t*d=1 by
                    change Real.exp t*Real.exp (-t)=1
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero], one_mul]


end
end YangMillsSpatialOscillation
#print axioms YangMillsSpatialOscillation.row_nonconstant
#print axioms YangMillsSpatialOscillation.continuous_row
#print axioms YangMillsSpatialOscillation.row_not_ae_constant
#print axioms YangMillsSpatialOscillation.ground_effective_weight_range
