import PairShape
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem wind2_star (s : Col) (i : Idx) : wind2 (star s) i = star (wind2 s i) := by
  simp [wind2]
theorem density_expansion (X : Op) (x y : Shape) (s : Col) :
    density X x y s =
      ∑ i, ∑ j, (waveAmp x y i:ℂ)*waveAmp x y j *
        (star (wind2 s i)*wind2 s j)*X i j := by
  simp only [density,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,wave_amp,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem two_real (X : Op) (x y : Shape) (u : Angle) :
    2 * formP X x y u = density X x y (wind u)+density X x y (star (wind u)) := by
  rw [density_expansion,density_expansion,formP]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,wind2_star,star_star,wind2_eval,
    Complex.ofReal_mul,Complex.ofReal_intCast,co,cos_re]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem formP_real {X : Op} (hx : X.IsHermitian) (x y : Shape) (u : Angle) :
    (formP X x y u).im=0 := by
  have e := congrArg Complex.im (two_real X x y u)
  simp only [Complex.add_im,Complex.mul_im,density_real hx] at e
  norm_num at e
  exact e
theorem formP_pos {X : Op} {a x y : Shape} (h : onPlane X a)
    (he : axis a x y=0) (u : Angle) : 0 ≤ (formP X x y u).re := by
  have hv : ∀ i, ‖(star (wind u)) i‖=1 := by simp [wind_norm]
  have e := congrArg Complex.re (two_real X x y u)
  norm_num [Complex.mul_re] at e
  linarith only [e,density_pos h he (wind_norm u),density_pos h he hv]

def itemP (x y : Shape) (u : Angle) (i j : Idx) :=
   waveAmp x y i * waveAmp x y j * (co u i j:ℝ)
def mixedP (X Q : Op) (x y z r : Shape) (u : Angle) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, itemP x y bare i j * itemP z r u k l *
    unrot X Q (Xc i j) (Xc k l)
theorem itemP_cast (x y : Z3) (u : Angle) (i j : Idx) :
    itemP (lift3 x) (lift3 y) u i j = (entryAmp x y u i j:ℝ) := by
  simp only [itemP,lift3,waveAmp,entryAmp,amp,Int.cast_mul]

end
end Wave.SOS

#print axioms Wave.SOS.two_real
#print axioms Wave.SOS.formP_pos
