import Mathlib
namespace E86Affine
open Finset

theorem xor_square (x y z w a b c d : Bool)
    (h : (x ^^ y) ^^ (z ^^ w) = (a ^^ b) ^^ (c ^^ d)) :
    ((x ^^ a) ^^ (y ^^ b)) = ((z ^^ c) ^^ (w ^^ d)) := by
  revert h
  decide +revert

theorem slope_transport (x y x' y' : Bool)
    (h : (x ^^ y) = (x' ^^ y')) : (x ^^ x') = (y ^^ y') := by
  revert h
  decide +revert

theorem slope_formula (x l : Bool) (n : ℕ)
    (f : ℕ → Bool) (hf : f 0=x) (ht : ∀ k, f (k+1)=(f k ^^ l)) :
    f n = (if n%2=0 then x else (x ^^ l)) := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    rw [ht, ih]
    by_cases e : n%2=0
    · simp [e, show (n+1)%2 ≠ 0 by omega]
    · rw [if_neg e, if_pos (show (n+1)%2=0 by omega)]
      cases x <;> cases l <;> rfl

theorem opposite_samples (a b c d : Bool) (h₁ : a ≠ b) (h₂ : c ≠ d) :
    (a ^^ c) = (b ^^ d) := by
  revert h₁ h₂
  decide +revert

theorem affine_witness (m x : ℝ) (hx : x^2=1) :
    m*(x-m)*(x*m) = m^2-m^3*x := by
  linear_combination m^2*hx

theorem mean_tilt {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) (m : ℝ)
    (hw : ∑ i, w i=1) (hx : ∀ i, x i ^ 2=1) (hm : ∑ i, w i*x i=m) :
    (∑ i, w i*(m*(x i-m)*(x i*m))) = m^2*(1-m^2) := by
  have h (i : Ω) : w i*(m*(x i-m)*(x i*m)) =
      w i*m^2 - w i*x i*m^3 := by
    rw [affine_witness m (x i) (hx i)]
    ring
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hw, hm]
  ring

theorem pinning (m : ℝ) (h : m^2*(1-m^2)=0) :
    m=0 ∨ m=1 ∨ m= -1 := by
  have u : m*m*((1-m)*(1+m))=0 := by linear_combination h
  simp only [mul_eq_zero] at u
  rcases u with (e|e)|(e|e)
  · exact Or.inl e
  · exact Or.inl e
  · right; left; linarith
  · right; right; linarith

theorem disjoint_slope (x a b : Bool) (ha : (x ^^ a) = false) (hb : (x ^^ b) = false) :
    a=b := by
  revert ha hb
  decide +revert

theorem force_conflict (a b : ℝ)
    (ha : a=0 ∨ a=1/2 ∨ a=1) (hb : b=0 ∨ b=1/2 ∨ b=1)
    (hs : 1 < a+b) (h : a+b < 2) :
    (a=1 ∧ b=1/2) ∨ (a=1/2 ∧ b=1) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> norm_num at *

theorem conflict_tag (d b c : ℝ) (hd : 0 ≤ d) (hb : b=1/2) (hc : c=1/2)
    (h : d+b+c ≤ 1) : d=0 := by linarith

theorem parity_alignment (a c u : Bool) :
    ((a ^^ (u ^^ c)) = c) ↔ (a = u) := by
  decide +revert

theorem common_anchor (a b z s : Bool) (h : a ≠ b) :
    ((a ^^ s) ^^ z) ≠ ((b ^^ s) ^^ z) := by
  revert h
  decide +revert

theorem charge_bound (p hit fp fn t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : 0 ≤ fn) (h : p = hit+fn) :
    p ≤ (hit-fp/t)+(fp+fn)/t := by
  rw [h, add_div]
  linarith [show fn ≤ fn/t from (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hf ht')]

theorem score_gap (e ρ η r : ℝ) (he : 0 < e) (hr : r < e/8)
    (hρ : ρ = e^2/8) (hη : η=e/8) :
    1/2+(2*e)/4+η+2*ρ/(2*e)+r < 1/2+e := by
  rw [hρ, hη, show 2*(e^2/8)/(2*e)=e/8 by field_simp]
  linarith

end E86Affine
#check E86Affine.slope_formula
#print axioms E86Affine.xor_square
#print axioms E86Affine.slope_transport
#print axioms E86Affine.slope_formula
#print axioms E86Affine.opposite_samples
#print axioms E86Affine.affine_witness
#print axioms E86Affine.mean_tilt
#print axioms E86Affine.pinning
#print axioms E86Affine.disjoint_slope
#print axioms E86Affine.force_conflict
#print axioms E86Affine.conflict_tag
#print axioms E86Affine.parity_alignment
#print axioms E86Affine.common_anchor
#print axioms E86Affine.charge_bound
#print axioms E86Affine.score_gap
