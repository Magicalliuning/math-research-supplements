import Area
import CoreMinor
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def skew (z : Col) : Mat :=
  Matrix.of fun i j => (eps i j:ℂ)*z (skip i j)
def firstPerp (z : Col) (t : I3) : Col :=
  ![![-star (z 1),star (z 0),0], ![0,-star (z 2),star (z 1)], ![star (z 2),0,-star (z 0)]] t
def lastPerp (z : Col) (t : I3) : Col :=
  ![![-star (z 2),0,star (z 0)], ![star (z 1),-star (z 0),0], ![0,star (z 2),-star (z 1)]] t
theorem first_perp (z : Col) (t : I3) : star (firstPerp z t) ⬝ᵥ z = 0 := by
  fin_cases t <;> simp [firstPerp,dotProduct,Fin.sum_univ_three] <;> ring
theorem last_perp (z : Col) (t : I3) : star (lastPerp z t) ⬝ᵥ z = 0 := by
  fin_cases t <;> simp [lastPerp,dotProduct,Fin.sum_univ_three] <;> ring
set_option maxHeartbeats 2000000 in
theorem wedge_skew (z : Col) (t : I3) :
    alt (firstPerp z t) (lastPerp z t) = z t • skew z := by
  ext i j
  fin_cases t <;> fin_cases i <;> fin_cases j <;>
    norm_num [firstPerp,lastPerp,alt,skew,eps,skip,star_sub,star_mul] <;> ring_nf
  all_goals first | exact Or.inl rfl | rfl
theorem skew_area {C : Mat} {z : Col} (h : flatPos C z) : 0 ≤ (area C (skew z)).re := by
  by_cases hz : ∃ t, z t ≠ 0
  · obtain ⟨t,ht⟩ := hz
    have he := det_area C (firstPerp z t) (lastPerp z t)
    rw [wedge_skew] at he
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (norm_pos_iff.mpr ht))
    have aux (d : ℂ) (hd : 0 ≤ d.re) : 0 ≤ ((2:ℂ)*d).re := by
      rw [two_mul,Complex.add_re]; exact add_nonneg hd hd
    rw [← area_scale,he]
    apply aux
    exact two_lower h (first_perp z t) (last_perp z t)
  · push Not at hz
    simp [area,skew,hz]

end
end Wave.SOS

#print axioms Wave.SOS.skew_area
