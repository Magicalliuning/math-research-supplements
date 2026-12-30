import YangMillsWilsonGram
import YangMillsKineticHaar

namespace YangMillsTemporalMark
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonTransfer YangMillsWilsonSlab YangMillsWilsonGram MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] {g : GaugeGroup} {l : ℕ+}

theorem half_square (β : ℝ) (u : g.image) :
    incrementWeight β u=incrementWeight (β/2) u*incrementWeight (β/2) u := by
  unfold incrementWeight
  rw [← Real.exp_add]
  congr 1
  ring

omit [Fintype I] in
/-- Subtraction of a Haar constant from a positive Gram factor before
Schur multiplication. The centered-factor premise is explicit. -/
theorem Schur_floor (K : Matrix I I ℝ) (z : ℝ) (hK : K.PosSemidef)
    (centered : (Matrix.of fun i j => K i j-z).PosSemidef) :
    (Matrix.of fun i j => K i j*K i j-z*K i j).PosSemidef := by
  simpa [Matrix.hadamard,sub_mul] using centered.hadamard hK

/-- Reuse the actual Wilson slice Gram theorem on configurations with
only a single edge switched on. -/
theorem one_gram (β : ℝ) (hb : 0 ≤ β) (V : I → g.image) (e : SpatialEdge l) :
    (Matrix.of fun i j => incrementWeight β (V j*(V i)⁻¹)).PosSemidef := by
  classical
  let W (i : I) : Slice g l := fun f => if f=e then V i else 1
  have h := fixed_gram hb W
  have iden (i j : I) : fixedKernel β (W i) (W j) = incrementWeight β (V j*(V i)⁻¹) := by
    unfold fixedKernel
    rw [Finset.prod_eq_single e]
    · simp [W]
    · intro a _ an
      simp [W,an,incrementWeight,show (g.n:ℝ)+1 ≠ 0 by positivity]
    · simp
  simpa only [iden] using h

private theorem ones : (Matrix.of fun (_ _ : I) => (1:ℝ)).PosSemidef := by
  simpa [Matrix.vecMulVec] using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1:ℝ))

/-- The marked electric kernel on one actual spatial edge and all its
unmarked neighbors. Left/right half magnetic weights may be applied next. -/
theorem slice_floor (β : ℝ) (hb : 0 ≤ β) (V : I → Slice g l) (e : SpatialEdge l) (z : ℝ)
    (hc : (Matrix.of fun i j => incrementWeight (β/2) (V j e*(V i e)⁻¹)-z).PosSemidef) :
    (Matrix.of fun i j =>
      (incrementWeight β (V j e*(V i e)⁻¹)-z*incrementWeight (β/2) (V j e*(V i e)⁻¹))*
      ∏ f ∈ Finset.univ.erase e, incrementWeight β (V j f*(V i f)⁻¹)).PosSemidef := by
  classical
  have tensor (B : Finset (SpatialEdge l)) : (Matrix.of fun i j =>
      ∏ f ∈ B, incrementWeight β (V j f*(V i f)⁻¹)).PosSemidef := by
    induction B using Finset.induction_on with
    | empty => simpa using (ones (I := I))
    | insert f B notin ih =>
      simpa [Finset.prod_insert notin,Matrix.hadamard] using (one_gram β hb (fun i => V i f) f).hadamard ih
  have h := Schur_floor _ z (one_gram (β/2) (by positivity) (fun i => V i e) e) hc
  have ans := h.hadamard (tensor (Finset.univ.erase e))
  simpa only [Matrix.hadamard,Matrix.of_apply,← half_square] using ans

/-- Reversibility turns the mass at a marked endpoint into a marked
correlation plus half its squared one-step difference. -/
theorem symmetric_mark {X : Type*} [MeasurableSpace X] (μ : Measure X) (x y m : X → ℝ)
    (xx : Integrable (fun u => m u*x u^2) μ) (yy : Integrable (fun u => m u*y u^2) μ)
    (xy : Integrable (fun u => m u*(x u*y u)) μ)
    (swap : (∫ u, m u*x u^2 ∂μ) = ∫ u, m u*y u^2 ∂μ) :
    (∫ u, m u*y u^2 ∂μ) = (∫ u, m u*(x u*y u) ∂μ) +
      (∫ u, m u*(x u-y u)^2 ∂μ)/2 := by
  have hp (u : X) : m u*(x u-y u)^2 = (m u*x u^2+m u*y u^2)-2*(m u*(x u*y u)) := by ring
  simp_rw [hp]
  have sumInt : Integrable (fun u => m u*x u^2+m u*y u^2) μ := xx.add yy
  rw [integral_sub sumInt (xy.const_mul 2),integral_add xx yy,integral_const_mul,swap]
  ring

end
end YangMillsTemporalMark
