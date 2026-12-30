import Mathlib.Tactic

namespace Erdos564JointTests
open Finset

/-- If a reserved row is not the projection of any forbidden new point,
    every possible old point can use it. -/
theorem all_columns {R X : Type*} [DecidableEq R]
    (E : Finset (R × X)) (z : R) (hz : z ∉ E.image Prod.fst) :
    ∀ x : X, (z,x) ∉ E := by
  intro x h
  exact hz (mem_image.mpr ⟨(z,x),h,rfl⟩)

/-- At most one row per forbidden point is lost. -/
theorem surviving {R X : Type*} [DecidableEq R] (Z : Finset R)
    (E : Finset (R × X)) (m : ℕ) (big : m + E.card ≤ Z.card) :
    m ≤ (Z \ E.image Prod.fst).card := by
  have h₁ := card_le_card (show Z ⊆ (Z \ E.image Prod.fst) ∪ E.image Prod.fst by
    intro z hz
    by_cases h : z ∈ E.image Prod.fst
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩))
  have h₂ := card_union_le (Z \ E.image Prod.fst) (E.image Prod.fst)
  have h₃ : (E.image Prod.fst).card ≤ E.card := card_image_le
  omega

/-- Special colors witness forbidden link colors. A Ramsey output for
    the assignment to the first special color must use the residual color. -/
theorem residual {I V : Type*} (L : I → V → V → Bool) (miss : I → Bool)
    (col : V → V → Option I) (R B : ℕ) (W : Finset V) (c : Option I)
    (special : ∀ x y i, col x y = some i → L i x y = miss i)
    (free : ∀ x y, col x y = none → ∀ i, L i x y ≠ miss i)
    (avoid : ∀ i, ∀ A : Finset V, R ≤ A.card →
      ¬ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → L i x y = miss i))
    (mono : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → col x y = c)
    (size : (match c with | none => B | some _ => R) ≤ W.card) :
    B ≤ W.card ∧ ∀ i, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → L i x y = !(miss i) := by
  cases c with
  | none =>
    refine ⟨size, ?_⟩
    intro i x hx y hy hxy
    have h := free x y (mono x hx y hy hxy) i
    cases hm : miss i <;> cases hl : L i x y <;> simp_all only [Bool.not_false,
      Bool.not_true]
  | some i =>
    exact (avoid i W size (fun x hx y hy hxy => special x y i (mono x hx y hy hxy))).elim

/-- Keep histories for only the fixed palettes, with at most m new
    starting points at each step. -/
theorem histories (a : ℕ → ℕ) (T m n : ℕ) (hT : 1 ≤ T) (h₀ : a 0 = 0)
    (step : ∀ i < n, a (i+1) ≤ T*a i + m) :
    a n ≤ n*m*T^n := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    specialize ih (fun i hi => step i (by omega))
    have h : m ≤ m*T^(n+1) := Nat.le_mul_of_pos_right m (pow_pos hT _)
    calc
      _ ≤ T*a n + m := step n (by omega)
      _ ≤ T*(n*m*T^n) + m*T^(n+1) := Nat.add_le_add (Nat.mul_le_mul_left _ ih) h
      _ = _ := by ring

#print axioms all_columns
#print axioms surviving
#print axioms residual
#print axioms histories
end Erdos564JointTests
