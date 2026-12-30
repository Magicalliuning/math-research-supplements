import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

namespace Lift27
open Matrix
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

-- This is the annihilation identity used before the Smith reduction.
theorem scalar_on_columns (A B : Matrix ι ι R) (m t : R) (x y : ι → R)
    (h : B * A = m • (vecMulVec x y) + t • (1 : Matrix ι ι R))
    (hx : A *ᵥ x = 0) :
    (A * B - t • (1 : Matrix ι ι R)) * A = 0 := by
  rw [sub_mul, Matrix.mul_assoc, h, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  have hz : A * vecMulVec x y = 0 := by
    ext i j
    change ∑ k, A i k * (x k * y j) = 0
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hi : (∑ k, A i k * x k) = 0 := congrFun hx i
    rw [hi,zero_mul]
  rw [hz,smul_zero,zero_add,sub_self]

-- After removing the primitive kernel column and applying Smith, the diagonal
-- entries d_j divide the scalar t.  Hence every nonexceptional column is killed by t.
theorem smith_annihilator (C : Matrix ι ι R) (d : ι → R) (t : R) (j0 : ι)
    (hC : C * diagonal d = 0)
    (hdiv : ∀ j, j ≠ j0 → d j ∣ t) :
    ∀ i j, j ≠ j0 → C i j * t = 0 := by
  intro i j hj
  obtain ⟨w,hw⟩ := hdiv j hj
  have hz : C i j * d j = 0 := by
    simpa [Matrix.mul_diagonal] using congrFun (congrFun hC i) j
  rw [hw,← mul_assoc,hz,zero_mul]

omit [Fintype ι] in
theorem single_column {S : Type*} [CommRing S] (f : R →+* S)
    (C : Matrix ι ι R) (t : R) (j0 : ι)
    (hann : ∀ u : R, u*t=0 → f u=0)
    (hkill : ∀ i j, j ≠ j0 → C i j*t=0) :
    C.map f = vecMulVec (fun i => f (C i j0)) (fun j => if j=j0 then 1 else 0) := by
  ext i j
  change f (C i j) = f (C i j0) * (if j=j0 then 1 else 0)
  by_cases hj : j=j0
  · simp [hj]
  · simp [hj,hann _ (hkill i j hj)]

omit [Fintype ι] [DecidableEq ι] in
theorem zero_minors (x y : ι → R) (i j a b : ι) :
    (x i*y a)*(x j*y b)-(x j*y a)*(x i*y b)=0 := by ring

theorem levels (e m r : ℕ) (hm : e+r=2*m) (hr : 2*r<m) :
    m+r < e ∧ e-(m+r) = m-2*r ∧ e-(m+r) ≤ m+r := by omega

theorem one_per_direction {α : Type*} (s : α → Prop) (x u y v : α)
    (hx : ¬(s x ∧ s y)) (hu : ¬(s u ∧ s v)) (h : s x ∧ s u) :
    ¬(s u ∧ s y) ∧ ¬(s y ∧ s v) ∧ ¬(s v ∧ s x) :=
  ⟨fun w => hx ⟨h.1,w.2⟩,fun w => hx ⟨h.1,w.1⟩,fun w => hu ⟨h.2,w.1⟩⟩

end Lift27
#print axioms Lift27.scalar_on_columns
#print axioms Lift27.smith_annihilator
#print axioms Lift27.single_column
#print axioms Lift27.zero_minors
#print axioms Lift27.levels
#print axioms Lift27.one_per_direction
