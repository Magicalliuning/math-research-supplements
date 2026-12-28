import HeightFubini

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def vec (t : V) : E := WithLp.toLp 2 ![t.p.x,t.p.y,t.z]
def unpack (x : E) : V := ⟨⟨x 0,x 1⟩,x 2⟩

theorem recoverV (t : V) : unpack (vec t) = t := rfl

theorem recoverE (x : E) : vec (unpack x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Standard Cartesian order to height first. -/
def chart3 : E ≃ᵐ Stack :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem chartFormula (x : E) : chart3 x=(x 2,(x 0,x 1)) := rfl

theorem chartVolume : MeasurePreserving chart3 volume volume := by
  have a := PiLp.volume_preserving_ofLp (Fin 3)
  have b := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have c := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact c.comp (b.comp a)

def chartLinear : E →ₗ[ℝ] Stack where
  toFun := chart3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (w : ℕ → P) (n : ℕ) (t : V)

def vertices3 : Set E :=
  insert (vec t) (Set.range (fun i : Fin (n+1) => vec ⟨w i,0⟩))

def pyramid : Set E := convexHull ℝ (vertices3 w n t)

theorem pyramidCompact : IsCompact (pyramid w n t) :=
  ((Set.finite_range _).insert _).isCompact_convexHull ℝ

theorem chartPyramid : pyramid w n t = chart3 ⁻¹' cone w n t := by
  have e : chartLinear '' vertices3 w n t = generators w n t := by
    rw [vertices3,Set.image_insert_eq,← Set.range_comp,generators,points,← Set.range_comp]
    rfl
  have h : chart3 '' pyramid w n t = cone w n t :=
    (chartLinear.image_convexHull _).trans (congrArg (convexHull ℝ) e)
  rw [← h,Set.preimage_image_eq _ chart3.injective]

theorem memPyramid (x : E) : x ∈ pyramid w n t ↔ Solid w n t (unpack x) := by
  rw [chartPyramid]
  exact coneSolid w n t (chart3 x)

def affine3 (F : Form) (d : ℝ) (x : E) := F.eval ⟨x 0,x 1⟩ + d*x 2

theorem finiteMass : volume (pyramid w n t) ≠ ⊤ :=
  (pyramidCompact w n t).measure_lt_top.ne

theorem integrableAffine (F : Form) (d : ℝ) :
    IntegrableOn (affine3 F d) (pyramid w n t) := by
  apply ContinuousOn.integrableOn_compact (pyramidCompact w n t)
  apply Continuous.continuousOn
  unfold affine3 Form.eval
  fun_prop

theorem euclideanMass (high : 0<t.z) : volume.real (pyramid w n t)=vol w n t := by
  rw [chartPyramid,Measure.real,
    chartVolume.measure_preimage (coneCompact w n t).measurableSet.nullMeasurableSet]
  exact stackMass w n t high

theorem euclideanMoment (high : 0<t.z) (F : Form) (d : ℝ) :
    (∫ x in pyramid w n t, affine3 F d x)=total w n t F d := by
  rw [chartPyramid,← stackMoment w n t high F d]
  exact chartVolume.setIntegral_preimage_emb chart3.measurableEmbedding (test3 F d) (cone w n t)

end
end Ambient
