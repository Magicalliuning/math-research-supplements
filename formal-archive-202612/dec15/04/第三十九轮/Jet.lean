import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
namespace Jet39

theorem strict_term (r e i : ℕ) (h : r < e) (hi : 1 ≤ i) :
    5*r < 4*e+i*r := by
  have : r ≤ i*r := by simpa using Nat.mul_le_mul_right r hi
  omega

theorem norm_order (r e : ℕ) (hr : 0<r) (h : r≤e) :
    4*r+1 ≤ 5*r ∧ 4*r+1 ≤ 8*e ∧ 4*r+1 ≤ 5*e := by omega

theorem centered_sq (j : ℕ) :
    3 * ∑ l ∈ Finset.range j, ((j:ℤ)-1-2*l)^2 = (j:ℤ)^3-j := by
  have base (n : ℕ) (a : ℤ) :
      3 * ∑ l ∈ Finset.range n, (a-2*l)^2 =
        3*n*a^2 - 6*a*n*((n:ℤ)-1) + 2*n*((n:ℤ)-1)*(2*n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [base]
  ring

theorem symmetric_first {k : Type} [Field k] (f g h : k)
    (hf : f≠0) (hp : g*f-f*h=0) : g=h := by
  apply mul_right_cancel₀ hf
  rw [mul_comm h]
  exact sub_eq_zero.mp hp

theorem scalar_gauge {k : Type} [CommRing k] (f p q r s h : k) :
    let p' := p+h*f
    let q' := q+2*h*p+h^2*f
    let r' := r+3*h*q+3*h^2*p+h^3*f
    let s' := s+4*h*r+6*h^2*q+4*h^3*p+h^4*f
    f*q'-p'^2=f*q-p^2 ∧
      f*s'-4*p'*r'+3*q'^2=f*s-4*p*r+3*q^2 := by
  dsimp
  constructor <;> ring

theorem exceptional {k : Type} [Field k] (T u v : k)
    (hu : T^2=u^2*T) (hv : T^2=v^2*T) (h : u*v*T=0) : T=0 := by
  have hx : T^2*T^2=0 := by
    calc
      T^2*T^2 = (u^2*T)*(v^2*T) := congrArg₂ (· * ·) hu hv
      _ = (u*v*T)^2 := by ring
      _ = 0 := by rw [h]; ring
  by_contra hn
  exact (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)) hx

theorem weights (n : ℤ) (h : 0 ≤ n) (hh : n≤24)
    (he : n%2=0) (h5 : (25-2*n)%5=0) :
    n=0 ∨ n=10 ∨ n=20 := by omega

#print axioms strict_term
#print axioms norm_order
#print axioms centered_sq
#print axioms symmetric_first
#print axioms scalar_gauge
#print axioms exceptional
#print axioms weights
end Jet39
