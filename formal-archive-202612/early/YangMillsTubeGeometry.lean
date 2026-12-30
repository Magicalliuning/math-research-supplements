import YangMillsSlabGaugeKernel

namespace YangMillsTubeGeometry
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

def carry (τ : Temporal g l) (e : SpatialEdge l) (u : g.image) : g.image :=
  τ e.1 * u * (τ (e.1+Pi.single e.2 1))⁻¹

theorem time_face (U V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) :
    mixed U V τ e = U e * (carry τ e (V e))⁻¹ := by simp [mixed,carry,mul_assoc]

def detour (U : Slice g l) (x : SpatialSite l) (i j : SpaceAxis) : g.image :=
  U (x,j)*U (x+Pi.single j 1,i)*(U (x+Pi.single i 1,j))⁻¹

theorem spatial_face (U : Slice g l) (x : SpatialSite l) (i j : SpaceAxis) :
    spatialFace U x i j = U (x,i)*(detour U x i j)⁻¹ := by
  simp [spatialFace,detour,mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

/-- Renormalizing a mean within eps of a unit reference costs at most
another eps. The equation also applies to a normalized staple mean. -/
theorem mean_axis {n a u : E} {ε : ℝ} (hn : ‖n‖=1) (hu : ‖u‖=1)
    (eqn : a=‖a‖ • n) (close : ‖a-u‖ ≤ ε) : ‖n-u‖ ≤ 2*ε := by
  have dev : |1-‖a‖| ≤ ε := by
    rw [← hu, abs_sub_comm]
    exact (abs_norm_sub_norm_le a u).trans close
  have h : ‖n-a‖ = |1-‖a‖| := by
    calc
      _ = ‖(1-‖a‖) • n‖ := by congr 1; rw [sub_smul,one_smul,←eqn]
      _ = _ := by rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
  have tri : ‖n-u‖ ≤ ‖n-a‖+‖a-u‖ := by simpa only [dist_eq_norm] using dist_triangle n a u
  linarith

omit [InnerProductSpace ℝ E] in
theorem adjacent_axes {a u v b : E} {ε : ℝ} (h₁ : ‖a-u‖ ≤ 2*ε)
    (h₂ : ‖u-v‖ ≤ ε) (h₃ : ‖v-b‖ ≤ 2*ε) : ‖a-b‖ ≤ 5*ε := by
  linarith [show ‖a-v‖ ≤ ‖a-u‖+‖u-v‖ from (by simpa only [dist_eq_norm] using dist_triangle a u v), show ‖a-b‖ ≤ ‖a-v‖+‖v-b‖ from (by simpa only [dist_eq_norm] using dist_triangle a v b)]

/-- Any two spins within their 3/4 spherical caps meet at an acute angle
when the transported unit axes are within chordal distance 1/16. -/
theorem cap_dot {n m u v : E} (hn : ‖n‖=1) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (axes : ‖n-m‖ ≤ 1/16) (cu : 3/4 ≤ inner ℝ n u) (cv : 3/4 ≤ inner ℝ m v) :
    0 ≤ inner ℝ u v := by
  have near := abs_real_inner_le_norm (n-m) v
  rw [inner_sub_left,hv,mul_one] at near
  have lo := (abs_le.mp (near.trans axes)).1
  have len := real_inner_le_norm n (u+v)
  rw [hn,one_mul,inner_add_right] at len
  have normed := norm_add_sq_real u v
  rw [hu,hv] at normed
  nlinarith [sq_nonneg (‖u+v‖-23/16),mul_nonneg
    (show 0 ≤ ‖u+v‖-23/16 by linarith) (show 0 ≤ ‖u+v‖+23/16 by positivity)]

end
end YangMillsTubeGeometry
