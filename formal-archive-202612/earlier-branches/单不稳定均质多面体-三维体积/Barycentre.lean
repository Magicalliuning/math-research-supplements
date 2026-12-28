import Cartesian

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

/-- Uniform centre of mass in Euclidean coordinates. Geometric uses
below establish positivity before interpreting the normalization. -/
def centre3 (K : Set E) : E := (volume.real K)⁻¹ • ∫ x in K, x

theorem coord (K : Set E) (hK : IsCompact K) (i : Fin 3) :
    centre3 K i = (∫ x in K, x i) / volume.real K := by
  have h : IntegrableOn (fun x : E => x) K :=
    ContinuousOn.integrableOn_compact hK continuous_id.continuousOn
  have e : (∫ x in K, x i) = (∫ x in K, x) i :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).integral_comp_comm h
  rw [e,centre3,PiLp.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem centreMeasured (w : ℕ → P) (n : ℕ) (t : V) (high : 0<t.z) :
    unpack (centre3 (pyramid w n t)) = measured w n t := by
  have h := euclideanMoment w n t high
  have x := h ⟨1,0,0⟩ 0
  have y := h ⟨0,1,0⟩ 0
  have z := h ⟨0,0,0⟩ 1
  simp [affine3,Form.eval] at x y z
  simp only [unpack,coord _ (pyramidCompact w n t),x,y,z,euclideanMass w n t high,measured]

variable {w : ℕ → P} {n : ℕ} {f : Fan}

theorem positiveMass (b : Base w n f) (r : Polygon w n) :
    0<volume.real (pyramid w n f.tip) := by
  rw [euclideanMass w n f.tip f.high]
  exact (b.solid r ⟨0,0,0⟩ 0).1

theorem centreFan (b : Base w n f) (r : Polygon w n) :
    centre3 (pyramid w n f.tip) = vec f.centroid := by
  have e := (centreMeasured w n f.tip f.high).trans (b.measured r)
  exact (recoverE _).symm.trans (congrArg vec e)

theorem affineMean (b : Base w n f) (r : Polygon w n) (F : Form) (d : ℝ) :
    (∫ x in pyramid w n f.tip, affine3 F d x) / volume.real (pyramid w n f.tip) =
      affine3 F d (centre3 (pyramid w n f.tip)) := by
  rw [centreFan b r,euclideanMass w n f.tip f.high,euclideanMoment w n f.tip f.high]
  exact (b.solid r F d).2

theorem density (b : Base w n f) (r : Polygon w n) {ρ : ℝ} (pos : 0<ρ)
    (F : Form) (d : ℝ) :
    (∫ _ in pyramid w n f.tip, ρ) = ρ*vol w n f.tip ∧
    0 < (∫ _ in pyramid w n f.tip, ρ) ∧
    (∫ x in pyramid w n f.tip, ρ*affine3 F d x) = ρ*total w n f.tip F d ∧
    (∫ x in pyramid w n f.tip, ρ*affine3 F d x) / (∫ _ in pyramid w n f.tip, ρ) =
      affine3 F d (centre3 (pyramid w n f.tip)) := by
  rw [setIntegral_const,smul_eq_mul,mul_comm _ ρ,integral_const_mul]
  refine ⟨by rw [euclideanMass _ _ _ f.high],mul_pos pos (positiveMass b r),
    by rw [euclideanMoment _ _ _ f.high],?_⟩
  rw [mul_div_mul_left _ _ pos.ne',affineMean b r]

end
end Ambient
