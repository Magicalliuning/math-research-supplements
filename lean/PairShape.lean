import CoreProd
import CertAlgebra
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


def axis (a : Shape) (x y : Shape) := ∑ i, a i*x i*y i
def waveCol (x : Shape) (s : Col) : Col := fun i => (x i:ℂ)*s i
def waveAmp (x y : Shape) (i : Idx) : ℝ := x i.1*y i.2
def wind (u : Angle) (i : I3) : ℂ := Complex.I ^ u i
def wind2 (s : Col) (i : Idx) := s i.1*s i.2

theorem wind_norm (u : Angle) (i : I3) : ‖wind u i‖=1 := by
  simp [wind,norm_pow]
theorem circle_val {s : Col} (hs : ∀ i, ‖s i‖=1) (i : I3) :
    star (s i)*s i=1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hs,
    one_pow,Complex.ofReal_one]
theorem wave_dot (a x y : Shape) {s : Col} (hs : ∀ i, ‖s i‖=1) :
    star (waveCol y s) ⬝ᵥ (fun i => (a i:ℂ)*waveCol x s i)=(axis a x y:ℂ) := by
  rw [axis,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [waveCol,Pi.star_apply,star_mul,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  have h := circle_val hs i
  rw [Complex.star_def] at h
  linear_combination (a i:ℂ)*(x i:ℂ)*(y i:ℂ)*h

theorem mod_I (n : ℕ) : Complex.I ^ n = Complex.I ^ (n%4) := by
  conv_lhs => rw [← Nat.mod_add_div n 4,pow_add,pow_mul]
  rw [show Complex.I^4=1 by rw [show 4=2*2 by rfl,pow_mul,Complex.I_sq]; norm_num,
    one_pow,mul_one]
set_option maxHeartbeats 1600000 in
theorem cos_re (a b : ℕ) :
    ((co4 a b:ℤ):ℂ) =
     (star (Complex.I^a)*Complex.I^b + Complex.I^a*star (Complex.I^b))/2 := by
  unfold co4
  rw [mod_I a,mod_I b,show a%2=a%4%2 by omega,show b%2=b%4%2 by omega]
  have ha := Nat.mod_lt a (show 0<4 by decide)
  have hb := Nat.mod_lt b (show 0<4 by decide)
  generalize a%4=m at *
  generalize b%4=n at *
  have h3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  interval_cases m <;> interval_cases n <;>
    norm_num [h3,Complex.I_sq,Complex.star_def,Complex.conj_I,Complex.I_mul_I]

def density (X : Op) (x y : Shape) (s : Col) : ℂ :=
  star (tensorCol (waveCol x s) (waveCol y s)) ⬝ᵥ X *ᵥ tensorCol (waveCol x s) (waveCol y s)
def formP (X : Op) (x y : Shape) (u : Angle) : ℂ :=
  ∑ i, ∑ j, ((waveAmp x y i * waveAmp x y j * (co u i j:ℝ):ℝ):ℂ)*X i j

theorem density_real {X : Op} (hx : X.IsHermitian) (x y : Shape) (s : Col) :
    (density X x y s).im=0 := by
  rw [density,← trace_form]
  exact (trace_real hx (ket_pos _).isHermitian).symm

theorem density_pos {X : Op} {a x y : Shape} (h : onPlane X a) (he : axis a x y=0)
    {s : Col} (hs : ∀ i, ‖s i‖=1) : 0 ≤ (density X x y s).re := by
  exact h _ _ (by rw [wave_dot a x y hs,he,Complex.ofReal_zero])

theorem wind2_eval (u : Angle) (i : Idx) :
    wind2 (wind u) i = Complex.I ^ ang u i := by simp only [wind2,wind,ang,pow_add]
theorem wave_amp (x y : Shape) (s : Col) (i : Idx) :
    tensorCol (waveCol x s) (waveCol y s) i = (waveAmp x y i:ℂ) * wind2 s i := by
  simp only [tensorCol,waveCol,waveAmp,wind2,Complex.ofReal_mul]
  ring

end
end Wave.SOS

#print axioms Wave.SOS.cos_re
#print axioms Wave.SOS.density_pos
