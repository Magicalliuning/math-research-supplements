import Mathlib

/-! Finite checks for the Wilson wall argument. The geometric decoding,
transfer positivity and the Lie group extension are separate paper proofs.
Codes 0,1,2,3,4,5 denote e, c, c⁻¹ and the three transpositions.
Commutes is the centralizer table for these codes. -/
namespace WallMemory

def commutes (x y : Nat) : Bool :=
  x == 0 || y == 0 || x == y || (x < 3 && y < 3)

def tags : List Nat := [0,1,2,3,4,5]

def readouts : List Int :=
  tags.flatMap fun i => tags.flatMap fun j => tags.flatMap fun k =>
    tags.filterMap fun t =>
      if commutes i j && commutes i k && commutes i t && commutes j k &&
          commutes j t && commutes k t
      then some (signCode i * signCode j)
      else none
where
  signCode (i : Nat) : Int := if i == 1 then 1 else if i == 2 then -1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem counts : readouts.length = 126 ∧ readouts.count 1 = 18 ∧
    readouts.count (-1) = 18 ∧ readouts.count 0 = 90 := by decide +kernel

theorem variances : (36:ℝ)/126 = 2/7 ∧ (36:ℝ)/126 - ((36:ℝ)/126)^2 = 10/49 := by
  norm_num

/-- For a centered target X, Y its orthogonal predictor, Z a candidate
in the prediction space. The two orthogonalities suffice. -/
theorem predict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y Z : E) (e : ℝ)
    (hY : inner ℝ (X-Y) Y = 0) (hZ : inner ℝ (X-Y) Z = 0)
    (witness : ‖X-Z‖^2 ≤ 4*e) :
    ‖X‖^2 - 4*e ≤ ‖Y‖^2 ∧ ‖Y‖^2 ≤ ‖X‖^2 := by
  have eq₁ := norm_add_sq_real (X-Y) Y
  rw [sub_add_cancel, hY] at eq₁
  have eq₂ := norm_add_sq_real (X-Y) (Y-Z)
  rw [inner_sub_right, hY, hZ, show X-Y+(Y-Z) = X-Z by abel] at eq₂
  constructor
  · nlinarith only [eq₁, eq₂, witness, sq_nonneg ‖Y-Z‖]
  · nlinarith only [eq₁, sq_nonneg ‖X-Y‖]

/-- In an eigenbasis, b holds the half-period eigenvalues and m the
matrix elements of a parity reversing contraction. -/
theorem oddTrace {ι : Type*} [Fintype ι] (b : ι → ℝ) (m : ι → ι → ℝ)
    (odd : ι → Prop) (r : ℝ) (hr : 0 ≤ r)
    (unit : ∀ i, b i ≤ 1) (low : ∀ i, 0 ≤ b i)
    (sector : ∀ i, odd i → b i ≤ r)
    (flip : ∀ i j, m i j ≠ 0 → odd i ∨ odd j)
    (rows : ∀ i, ∑ j, m i j ^ 2 ≤ 1) :
    ∑ i, ∑ j, b i * b j * m i j ^ 2 ≤ (Fintype.card ι : ℝ) * r := by
  have bound (i j : ι) : b i * b j * m i j ^ 2 ≤ r * m i j ^ 2 := by
    by_cases h : m i j = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases flip i j h with hi | hj
    · exact (mul_le_of_le_one_right (low i) (unit j)).trans (sector i hi)
    · exact (mul_le_of_le_one_left (low j) (unit i)).trans (sector j hj)
  calc
    _ ≤ ∑ _i : ι, r := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j)
      rw [← Finset.mul_sum] at hs
      exact hs.trans (mul_le_of_le_one_right hr (rows i))
    _ = _ := by simp

end WallMemory
#print axioms WallMemory.counts
#print axioms WallMemory.variances
#print axioms WallMemory.predict
#print axioms WallMemory.oddTrace
