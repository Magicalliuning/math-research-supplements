import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hildebrand's two real tests, in the exact normalization of the OMA JSON.
The nine columns and the product basis are indexed separately. -/
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate BigOperators
namespace Qutrit

abbrev Spec := Fin 9 → ℝ
abbrev LocalVec := Fin 3 → ℂ
abbrev Ix := Fin 3 × Fin 3
abbrev Op := Matrix Ix Ix ℂ
abbrev Frame := Matrix Ix (Fin 9) ℂ
abbrev Test := Matrix (Fin 3) (Fin 3) ℝ

def H (x : Spec) (d e : Fin 9) : Test :=
  !![ 2*x 8, x 7 - x 0, x d - x 1;
      x 7 - x 0, 2*x e, x 4 - x 2;
      x d - x 1, x 4 - x 2, 2*x 3 ]

def Feasible (x : Spec) : Prop :=
  Antitone x ∧ (∀ i, 0 ≤ x i) ∧ (H x 5 6).PosSemidef ∧ (H x 6 5).PosSemidef

def productVec (a b : LocalVec) (i : Ix) : ℂ := a i.1 * b i.2
def outer (v : Ix → ℂ) : Op := vecMulVec v (star v)

/-- Finite conic combinations of pure product projectors. No closure operation. -/
inductive Sep : Op → Prop
  | zero : Sep 0
  | product (a b : LocalVec) : Sep (outer (productVec a b))
  | add {A B : Op} : Sep A → Sep B → Sep (A+B)
  | scale {A : Op} {r : ℝ} : 0 ≤ r → Sep A → Sep (r • A)

def Unitary (U : Frame) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
def orbit (U : Frame) (x : Spec) : Op :=
  U * diagonal (fun i => (x i : ℂ)) * Uᴴ

def ASep (x : Spec) : Prop := ∀ U : Frame, Unitary U → Sep (orbit U x)

def Problem : Prop :=
  ∀ x : Spec, Feasible x → (∑ i, x i) = 1 → ASep x

def OnFace (F : Spec → Prop) : Prop := ∀ x : Spec, Feasible x → F x → ASep x

theorem orbit_add (U : Frame) (x y : Spec) :
    orbit U (x+y) = orbit U x + orbit U y := by
  simp only [orbit, Pi.add_apply, Complex.ofReal_add, ← diagonal_add, Matrix.mul_add,
    Matrix.add_mul]

theorem orbit_scale (U : Frame) (r : ℝ) (x : Spec) :
    orbit U (r • x) = r • orbit U x := by
  have eq : (fun i => ((r • x) i : ℂ)) = r • (fun i => (x i : ℂ)) := by
    funext i
    simp [Complex.real_smul]
  rw [orbit, eq, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, orbit]

theorem ASep.add {x y : Spec} (hx : ASep x) (hy : ASep y) : ASep (x+y) := by
  intro U hU
  rw [orbit_add]
  exact .add (hx U hU) (hy U hU)

theorem ASep.scale {x : Spec} {r : ℝ} (hx : ASep x) (hr : 0 ≤ r) : ASep (r • x) := by
  intro U hU
  rw [orbit_scale]
  exact .scale hr (hx U hU)

theorem H_scale (x : Spec) (r : ℝ) (d e : Fin 9) :
    H (r • x) d e = r • H x d e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H] <;> ring

theorem Feasible.scale {x : Spec} {r : ℝ} (hx : Feasible x) (hr : 0 ≤ r) :
    Feasible (r • x) := by
  refine ⟨fun _ _ hij => mul_le_mul_of_nonneg_left (hx.1 hij) hr,
    fun i => mul_nonneg hr (hx.2.1 i), ?_, ?_⟩
  · rw [H_scale]
    exact hx.2.2.1.smul hr
  · rw [H_scale]
    exact hx.2.2.2.smul hr

theorem homogeneous : Problem ↔ ∀ x : Spec, Feasible x → ASep x := by
  refine ⟨?_, fun h x hx _ => h x hx⟩
  intro h x hx
  by_cases hz : x = 0
  · subst x
    intro U _
    simpa [orbit] using Sep.zero
  have hp : 0 < ∑ i, x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ => hx.2.1 i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩
  have hnorm : (∑ i, ((∑ j, x j)⁻¹ • x) i) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hp.ne']
  have ha := h _ (hx.scale (inv_pos.mpr hp).le) hnorm
  simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using ha.scale hp.le

#print axioms homogeneous
end Qutrit
