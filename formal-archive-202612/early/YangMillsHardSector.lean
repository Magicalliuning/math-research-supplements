import YangMillsDampedGradient

namespace YangMillsHardSector
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsAxialLorentz YangMillsMomentumCovariance YangMillsLightfrontWindow
open YangMillsDampedGradient Set
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def box (q d v : ℝ) : Set Spacetime := {p | |p 0-q| < d ∧ time p < v}

theorem box_open (q d v : ℝ) : IsOpen (box q d v) := by
  have h : Continuous (fun p : Spacetime => |p 0 - q|) :=
    ((PiLp.continuous_apply _ _ 0).sub continuous_const).abs
  exact (isOpen_lt h continuous_const).inter (isOpen_lt (PiLp.continuous_apply _ _ 3) continuous_const)

/-- An open momentum interval about one fixed positive momentum suffices.
It is enough to exclude energies below v at that interval on this same T. -/
theorem band_of_box (T : WightmanTheory H L) (w : T.W0) {q d v : ℝ}
    (hq : 0 < q) (hd : 0 < d) (hv : q < v)
    (empty : T.energyMomentum.projection (box q d v) = 0) :
    T.energyMomentum.projection (band (Real.sqrt (v^2-q^2))) = 0 := by
  have hdiff : 0 < v^2-q^2 := by nlinarith [mul_pos (sub_pos.mpr hv) (by linarith : 0 < v+q)]
  apply (open_zero _ (band_open _)).mpr
  intro p hp hb
  obtain ⟨ht,hl⟩ := hb
  have hsmall := (sq_lt_sq₀ ht.le (Real.sqrt_nonneg (v^2-q^2))).2 hl
  rw [Real.sq_sqrt hdiff.le] at hsmall
  let b := transverseSq p
  have ax := axial_le_time (in_cone T w hp)
  have hx := (sq_le_sq₀ (abs_nonneg (p 0)) ht.le).2 ax
  rw [sq_abs] at hx
  have hbn : 0 ≤ b := sub_nonneg.mpr hx
  have hbv : b < v^2-q^2 := by dsimp [b,transverseSq]; nlinarith [sq_nonneg (p 0)]
  let u := Real.sqrt (q^2+b)
  have hpos : 0 < q^2+b := by positivity
  have hu : 0 < u := Real.sqrt_pos.mpr hpos
  have hu2 : u^2=q^2+b := Real.sq_sqrt hpos.le
  obtain ⟨y,hy,ey,ex⟩ := at_energy T w hp ht hu (by change b ≤ u^2; nlinarith [sq_nonneg q])
  have xy : y 0=q := by
    rw [ex,hu2]; change Real.sqrt (q^2+b-b) = q
    rw [add_sub_cancel_right,Real.sqrt_sq hq.le]
  apply (open_zero _ (box_open q d v)).mp empty y hy
  change |y 0-q| < d ∧ time y < v
  rw [xy,sub_self,abs_zero,ey]
  exact ⟨hd,(sq_lt_sq₀ hu.le (by linarith : 0 ≤ v)).mp (by linarith)⟩

/-- The kinetic cost of carrying physical momentum q in the massive
free reference model is the optimized moving-frame lower bound. -/
theorem velocity_support {q m t : ℝ} (ht : |t| ≤ 1) :
    t*q+m*Real.sqrt (1-t^2) ≤ Real.sqrt (q^2+m^2) := by
  have z : 0 ≤ 1+|t| := by linarith [abs_nonneg t]
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht) z]
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)
  let a := Real.sqrt (1-t^2)
  change t*q+m*a ≤ _
  have ha : a^2 = 1-t^2 := h
  have hsq : (t*q+m*a)^2 ≤ q^2+m^2 := by
    nlinarith [sq_nonneg (q*a-m*t), congrArg (fun z : ℝ => q^2*z) ha,
      congrArg (fun z : ℝ => m^2*z) ha]
  have hz := Real.sq_sqrt (by positivity : 0 ≤ q^2+m^2)
  by_contra! hn
  have pos := Real.sqrt_nonneg (q^2+m^2)
  nlinarith [mul_pos (sub_pos.mpr hn) (by linarith : 0 < t*q+m*a+Real.sqrt (q^2+m^2))]
end
end YangMillsHardSector
