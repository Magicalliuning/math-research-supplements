import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Hex37

def len (a b : ℤ) : ℤ := max (max |a| |b|) |a-b|

theorem parity_shift (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    len (a+1) b + len (a-1) b = 2 * len a b := by
  unfold len
  simp only [abs_eq_max_neg]
  omega

theorem unit_extreme (a b c d : ℤ) (h : len a b ≤ 1) (k : len c d ≤ 1)
    (h1 : a + c = 2) (h2 : b + d = 0) :
    a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 := by
  unfold len at *
  simp only [abs_eq_max_neg] at *
  omega

theorem two_representations (d e r a : ℕ)
    (hd : d≤6) (he : e≤6) (h : r+2*a ≤ d+e) (hr : r=7 ∨ r=11) :
    (r=7 ∧ a≤2) ∨ (r=11 ∧ a=0) := by omega

theorem eleven_common (d e : ℕ) (hd : d≤6) (he : e≤6)
    (hk : (d+e)%2=1) : d≤5 ∨ e≤5 := by omega

theorem nonreal (a b : ℤ) (h : a = -(a-b)) :
    a^2-a*b+b^2=3*a^2 := by
  have h1 : b = 2*a := by omega
  rw [h1]
  ring

theorem four_real (x y : ℤ) (h : -2≤x) (h' : x≤2)
    (hk : y^2=5+13*(x^2-1)) : False := by
  have hy : y^2≤44 := by nlinarith
  have hy' : -6 ≤ y ∧ y ≤ 6 := by constructor <;> nlinarith
  obtain ⟨hyl, hyu⟩ := hy'
  interval_cases x <;> interval_cases y <;> norm_num at hk

theorem four_imag (x y : ℤ) (hk : 3*y^2=5+13*(3*x^2-1)) : False := by omega

theorem equality (w p q : ℕ) (hp : 6≤p) (hq : 6≤q)
    (h : p+q=w) (hw : w≤12) : w=12 ∧ p=6 ∧ q=6 := by omega

theorem budget (u v r s n extra : ℕ) (hu : 12 ≤ u+r) (hv : 12≤v+s)
    (hu' : 12≤u+s) (hv' : 12≤v+r) (h : u+v+r+s+n+extra=25)
    (he : extra≠1) :
    extra=0 ∧ n≤1 ∧ (n=1 → u=v ∧ r=s ∧ u+r=12) := by omega

theorem groups (a b c d : ℤ) (h : a=5 ∧ b=5 ∧ c=7 ∧ d=7 ∨
    a=7 ∧ b=7 ∧ c=5 ∧ d=5) :
    (1-5:ℤ)^2+(a-5)^2+(b-5)^2+(c-5)^2+(d-5)^2=24 := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide

theorem variance (n : ℕ) (h : n≥24) (hv : n*24≤500) : False := by omega

#print axioms parity_shift
#print axioms unit_extreme
#print axioms two_representations
#print axioms eleven_common
#print axioms nonreal
#print axioms four_real
#print axioms four_imag
#print axioms equality
#print axioms budget
#print axioms groups
#print axioms variance
end Hex37
