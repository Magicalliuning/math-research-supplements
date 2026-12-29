import PlaneMinor
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def alt (x y : Col) : Mat := Matrix.of fun i j => star (x i * y j - y i * x j)
def area (C K : Mat) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, K i j * star (K k l) * C i k * C j l
theorem mix_dist (C : Mat) (x y z t : Col) :
    mix C x z * mix C y t =
      ∑ i, ∑ j, ∑ k, ∑ l, star (x i*y j)*(z k*t l)*C i k*C j l := by
  have e (a b : Col) : mix C a b = ∑ i, ∑ j, star (a i)*(C i j*b j) := by
    simp only [mix,dotProduct,Pi.star_apply,Matrix.mulVec,Finset.mul_sum]
  rw [e,e]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul]
  ring
theorem det_area (C : Mat) (x y : Col) :
    area C (alt x y) = 2 * (mix C x x * mix C y y - mix C x y * mix C y x) := by
  have he : 2 * (mix C x x * mix C y y - mix C x y * mix C y x) =
      mix C x x * mix C y y - mix C x y * mix C y x -
      mix C y x * mix C x y + mix C y y * mix C x x := by ring
  rw [he]
  simp only [mix_dist,area,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,alt,
    of_apply,star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [star_sub]
  ring
theorem area_scale (C K : Mat) (z : ℂ) :
    (area C (z • K)).re = ‖z‖^2 * (area C K).re := by
  have e : area C (z • K) = (z*star z)*area C K := by
    simp only [area,Matrix.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end
end Wave.SOS

#print axioms Wave.SOS.det_area
#print axioms Wave.SOS.area_scale
