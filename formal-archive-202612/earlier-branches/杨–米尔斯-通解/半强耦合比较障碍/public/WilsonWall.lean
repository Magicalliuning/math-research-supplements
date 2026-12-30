import Mathlib

/-!
Finite real kernel estimates for the Wilson wall comparison.
No statement about gauge-field integration or any continuum limit is formalized here.
-/
namespace WilsonWall

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def gram (A B : I → J → ℝ) (i k : I) : ℝ := ∑ j, A i j * B k j
def mixed (A B : I → J → ℝ) : ℝ := ∑ i, ∑ k, (gram A B i k)^2
def four (A : I → J → ℝ) : ℝ := mixed A A
def dual (A : I → J → ℝ) (j l : J) : ℝ := ∑ i, A i j * A i l

theorem traceSwap (A B : I → J → ℝ) :
    mixed A B = ∑ j, ∑ l, dual A j l * dual B j l := by
  simp only [mixed, gram, dual, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun (i : I) (k : I) =>
    ∑ j, ∑ l, (A i j * B k j) * (A i l * B k l))]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The square of the squared Hilbert-Schmidt norm of A B^t. -/
theorem mixedBound (A B : I → J → ℝ) : (mixed A B)^2 ≤ four A * four B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J × J))
    (fun x => dual A x.1 x.2) (fun x => dual B x.1 x.2)
  simp only [Fintype.sum_prod_type, sq] at h
  simp only [four, traceSwap, sq]
  exact h

def mask (A : I → J → ℝ) (R : I → J → Prop) [DecidableRel R] (i : I) (j : J) : ℝ :=
  if R i j then A i j else 0

omit [Fintype I] in
theorem nestedGram (A : I → J → ℝ) (R : I → J → Prop) [DecidableRel R]
    (i k : I) (h : ∀ j, R i j → R k j) :
    gram (mask A R) (mask A R) i k = gram (mask A R) A i k := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hh : R i j
  · simp [mask,hh,h j hh]
  · simp [mask,hh]

/-- A row-nested Schur projection costs at most sqrt(2) in Schatten 4. -/
theorem nestedBound (A : I → J → ℝ) (R : I → J → Prop) [DecidableRel R]
    (h : ∀ i k, (∀ j, R i j → R k j) ∨ (∀ j, R k j → R i j)) :
    four (mask A R) ≤ 4 * four A := by
  let U := mask A R
  have hl (i k : I) : (gram U U i k)^2 ≤ (gram U A i k)^2 + (gram U A k i)^2 := by
    rcases h i k with e|e
    · rw [show gram U U i k = gram U A i k from nestedGram A R i k e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hs : gram U U i k = gram U U k i := by
        unfold gram
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      rw [hs,show gram U U k i = gram U A k i from nestedGram A R k i e]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have h1 : four U ≤ 2 * mixed U A := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ => hl i k
    simp only [Finset.sum_add_distrib] at hh
    rw [Finset.sum_comm (f := fun i k => (gram U A k i)^2)] at hh
    rw [two_mul]
    exact hh
  have h0 : 0 ≤ four U := by unfold four mixed; positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (four U)^2 ≤ 4 * (four U * four A) := by nlinarith [mixedBound U A]
  change four U ≤ _
  by_contra! hn
  have ha : 0 ≤ four A := by unfold four mixed; positivity
  nlinarith [mul_pos (show 0 < four U by linarith) (sub_pos.mpr hn)]

/-- A closed interval of log ratios is the intersection of two nested masks. -/
theorem bandBound (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (a b : ℝ) :
    four (fun i j => if a ≤ x i - y j ∧ x i - y j ≤ b then A i j else 0)
      ≤ 16 * four A := by
  let R := fun i j => a ≤ x i - y j
  let S := fun i j => x i - y j ≤ b
  have hr : ∀ i k, (∀ j, R i j → R k j) ∨ (∀ j, R k j → R i j) := by
    intro i k
    unfold R
    rcases le_total (x i) (x k) with e|e
    · left; intro j hj; linarith
    · right; intro j hj; linarith
  have hs : ∀ i k, (∀ j, S i j → S k j) ∨ (∀ j, S k j → S i j) := by
    intro i k
    unfold S
    rcases le_total (x i) (x k) with e|e
    · right; intro j hj; linarith
    · left; intro j hj; linarith
  have he : (fun i j => if a ≤ x i - y j ∧ x i - y j ≤ b then A i j else 0) =
      mask (mask A R) S := by
    funext i j
    by_cases e : x i - y j ≤ b <;>
      simp only [mask,R,S,e,and_true,and_false,↓reduceIte]
  rw [he]
  linarith [nestedBound A R hr,nestedBound (mask A R) S hs]

/-- Column localization for a hard spectral band. B can be the row-weighted K. -/
theorem bandColumn (A B : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (a b : ℝ) :
    (mixed (fun i j => if a ≤ x i - y j ∧ x i - y j ≤ b then A i j else 0) B)^2
      ≤ 16 * four A * four B := by
  have hb : 0 ≤ four B := by unfold four mixed; positivity
  exact (mixedBound _ B).trans (mul_le_mul_of_nonneg_right (bandBound A x y a b) hb)

/-- Weighted absolute overlap. The same positive weight is used on both sides. -/
theorem weightedOverlap (f g w : I → ℝ) (hw : ∀ i, w i ≠ 0) :
    (∑ i, |f i * g i|)^2 ≤
    (∑ i, (|f i| * w i)^2) * ∑ i, (|g i| / w i)^2 := by
  have h (i : I) : |f i * g i| = |f i| * w i * (|g i| / w i) := by
    rw [abs_mul, mul_assoc, mul_div_cancel₀ _ (hw i)]
  simp only [h]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

end WilsonWall

#print axioms WilsonWall.traceSwap
#print axioms WilsonWall.mixedBound
#print axioms WilsonWall.nestedGram
#print axioms WilsonWall.nestedBound
#print axioms WilsonWall.bandBound
#print axioms WilsonWall.bandColumn
#print axioms WilsonWall.weightedOverlap
