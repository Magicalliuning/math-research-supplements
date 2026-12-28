import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Rows04
variable {K : Type*} [Field K]

theorem fifth_unit (x y : K) (h : x^5=1) (hi : x*y=1) :
    x^4=y ∧ x^16=x := by
  have hx : x ≠ 0 := left_ne_zero_of_mul (hi ▸ (one_ne_zero : (1:K) ≠ 0))
  constructor
  · apply mul_left_cancel₀ hx
    rw [hi,←pow_succ',h]
  · calc
      x^16 = (x^5)^3*x := by ring
      _ = x := by rw [h,one_pow,one_mul]

theorem norm_section (g : K) (hg : g^4=g) : (g^2)^5=g := by
  calc
    (g^2)^5 = (g^4)^2*g^2 := by ring
    _ = g^4 := by rw [show (g^4)^2 = g^2 from congrArg (fun t : K => t^2) hg]; ring
    _ = g := hg

theorem row_lift (g a b w : K) (h0 : g ≠ 0) (hg : g^4=g) (hp : a*b^4=w*g) :
    (a/g^2)*(b/g^2)^4=w := by
  rw [div_pow, div_mul_div_comm, hp, ←pow_succ', norm_section g hg, mul_div_cancel_right₀ _ h0]

theorem phase_factor (x g : K) (hg : g^4=g) (hx : x^5=g) (hn : g ≠ 0) :
    (x/g^2)^5=1 := by
  rw [div_pow,hx,norm_section g hg,div_self hn]

theorem quadratic_difference (j u r a b c d : K) :
    (a*j^2+(b+c*r)*j+d) - (a*(j+u)^2+(b+c*r)*(j+u)+d)
      = -(2*a*u*j+c*u*r+(a*u^2+b*u)) := by ring

theorem fit_three (i j k a b c : K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ f g h : K, f*i^2+g*i+h=a ∧ f*j^2+g*j+h=b ∧ f*k^2+g*k+h=c := by
  let A := a/((i-j)*(i-k))
  let B := b/((j-i)*(j-k))
  let C := c/((k-i)*(k-j))
  refine ⟨A+B+C, -A*(j+k)-B*(i+k)-C*(i+j), A*j*k+B*i*k+C*i*j, ?_, ?_, ?_⟩
  · calc
      _ = A*((i-j)*(i-k)) := by ring
      _ = a := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hik))
  · calc
      _ = B*((j-i)*(j-k)) := by ring
      _ = b := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hjk))
  · calc
      _ = C*((k-i)*(k-j)) := by ring
      _ = c := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hik.symm) (sub_ne_zero.mpr hjk.symm))

theorem fit_two (i j a b f g : K) (h : i ≠ j) :
    ∃ u v : K, f*i^2+(g+u)*i+v=a ∧ f*j^2+(g+u)*j+v=b := by
  let u := (a-b-f*(i^2-j^2))/(i-j)-g
  have hu : (g+u)*(i-j) = a-b-f*(i^2-j^2) := by
    unfold u
    rw [add_sub_cancel,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  refine ⟨u, a-f*i^2-(g+u)*i, by ring, ?_⟩
  calc
    _ = a - f*(i^2-j^2) - (g+u)*(i-j) := by ring
    _ = b := by rw [hu]; ring

theorem blocking_size (n : ℕ) (h : 156 ≤ 31*n) : 6 ≤ n := by omega

end Rows04
#print axioms Rows04.fifth_unit
#print axioms Rows04.norm_section
#print axioms Rows04.row_lift
#print axioms Rows04.phase_factor
#print axioms Rows04.quadratic_difference
#print axioms Rows04.fit_three
#print axioms Rows04.fit_two
#print axioms Rows04.blocking_size
