import Mathlib
namespace E86Endpoint

theorem mixed_fee (a b c δ : ℝ)
    (h₁ : a+b+c ≤ δ) (h₂ : -a-b+c ≤ δ)
    (h₃ : a-b-c ≤ δ) (h₄ : -a+b-c ≤ δ) :
    |c| ≤ δ ∧ |a| ≤ δ ∧ |b| ≤ δ := by
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem rectangle_boolean (a b c d : ℝ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) (h : a+d=b+c) :
    (a=b ∧ c=d) ∨ (a=c ∧ b=d) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at *

theorem section_bool (a b c : ℝ) (ha : a=0 ∨ a=1) (hc : c=0 ∨ c=1)
    (hb : b=0 ∨ b=1) (h : a<b) (h' : b<c) : False := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> norm_num at *

theorem nested_independent (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    a*b < a := mul_lt_of_lt_one_right ha hb

theorem median_pair (a b c : ℝ) (ha : 1/2 < a) (hb : 1/2 < b)
    (h : a+b ≤ 1+c) : 0 < c := by linarith

theorem median_contra (a b c d x y z w e : ℝ)
    (h : 1+2*e < a+b) (h' : 1+2*e < c+d)
    (hx : a-e < x) (hy : b-e < y) (hz : c-e < z) (hw : d-e < w)
    (hg : x+y ≤ 1 ∨ z+w ≤ 1) : False := by
  rcases hg with hg|hg <;> linarith

theorem two_controller (a b x y : ℝ)
    (hs : a+b ≤ 1) (h : x+y=1) : ¬(x<a ∧ y<b) := by
  rintro ⟨u,v⟩
  linarith

theorem plate_charge (a k L : ℝ) (hL : 0<L) :
    (L-k*a*(k+1))/(2*L)+k*a/L = (1-k*a*(k-1)/L)/2 := by
  field_simp
  ring

theorem axis_fee (c a L : ℝ) (hc : 0<c) (hL : 0<L) :
    a*(c/2)/(c*(L/2))=a/L := by field_simp

end E86Endpoint
#print axioms E86Endpoint.mixed_fee
#print axioms E86Endpoint.rectangle_boolean
#print axioms E86Endpoint.section_bool
#print axioms E86Endpoint.nested_independent
#print axioms E86Endpoint.median_pair
#print axioms E86Endpoint.median_contra
#print axioms E86Endpoint.two_controller
#print axioms E86Endpoint.plate_charge
#print axioms E86Endpoint.axis_fee
