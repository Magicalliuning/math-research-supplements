import WeakProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A dimension-independent Frobenius argument for conditional forms.
It uses an orthogonal unit ray and the residual, in the same basis as
the tested matrix. No tensor-product assumptions are needed. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.ConditionalBall
open Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X C : Mat ι} {z : Vec ι}

def limit (n : ℕ) (κ : ℝ) := ((n:ℝ)-1)*κ-1

def errorTerm (κ L : ℝ) (X C : Mat ι) (z : Vec ι) : Mat ι :=
  C + κ • ray z + L • X - κ • (1 : Mat ι)

theorem pay_flip (A B : Mat ι) : pay A B = pay B A := by
  rw [pay,pay,Matrix.trace_mul_comm]

theorem square_nonnegative {A : Mat ι} (ha : A.IsHermitian) : 0 ≤ pay A A := by
  have hh := (posSemidef_self_mul_conjTranspose A).trace_nonneg
  rw [ha.eq] at hh
  exact (Complex.nonneg_iff.mp hh).1

theorem error_herm (κ L : ℝ) (hx : X.IsHermitian) (hc : C.IsHermitian) (z : Vec ι) :
    (errorTerm κ L X C z).IsHermitian :=
  ((hc.add ((ray_herm z).smul (by rfl))).add (hx.smul (by rfl))).sub
    (isHermitian_one.smul (by rfl))

theorem diagonal_identity (κ : ℝ) (ht : X.trace.re = 1)
    (hu : C.trace.re = 1) (hk : C *ᵥ z = 0) (hz : star z ⬝ᵥ z = 1) :
    let L := limit (Fintype.card ι) κ
    let Y := errorTerm κ L X C z
    pay Y Y = (pay C C-κ) + L*(L*pay X X-κ) +
        2*L*(κ*pay X (ray z)+pay X C) := by
  intro L Y
  have h₀ : pay C (ray z) = 0 := by rw [pay_ray,hk,dotProduct_zero,Complex.zero_re]
  have h₁ : pay (ray z) (ray z) = 1 := by rw [pay_ray,ray_unit hz,hz,Complex.one_re]
  have h₂ : pay (ray z) 1 = 1 := by
    rw [pay,Matrix.mul_one,ray,trace_vecMulVec,dotProduct_comm,hz,Complex.one_re]
  have h₃ : pay (1 : Mat ι) 1 = (Fintype.card ι:ℝ) := by
    simp [pay,Matrix.trace_one]
  have h₄ : pay C 1 = 1 := by rw [pay,Matrix.mul_one,hu]
  have h₅ : pay X 1 = 1 := by rw [pay,Matrix.mul_one,ht]
  have a (A B D : Mat ι) : pay (A+B) D = pay A D + pay B D := by
    rw [pay,Matrix.add_mul,trace_add,Complex.add_re];rfl
  have b (A B D : Mat ι) : pay A (B+D) = pay A B + pay A D := by
    rw [pay,Matrix.mul_add,trace_add,Complex.add_re];rfl
  have c (A B D : Mat ι) : pay (A-B) D = pay A D - pay B D := by
    rw [pay,Matrix.sub_mul,trace_sub,Complex.sub_re];rfl
  have d (A B D : Mat ι) : pay A (B-D) = pay A B - pay A D := by
    rw [pay,Matrix.mul_sub,trace_sub,Complex.sub_re];rfl
  have s (A B : Mat ι) (r : ℝ) : pay (r • A) B = r * pay A B := by
    rw [pay_flip,pay_smul,pay_flip]
  simp only [Y,errorTerm,a,b,c,d,s,pay_smul,pay_flip (ray z) C,pay_flip C X,
    pay_flip (ray z) X,pay_flip 1 C,pay_flip 1 X,pay_flip 1 (ray z),
    h₀,h₁,h₂,h₃,h₄,h₅]
  unfold L limit
  ring

theorem bound {κ : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.IsHermitian) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X ≤ κ)
    (hc : C.IsHermitian) (hu : C.trace.re = 1) (hk : C *ᵥ z = 0)
    (hz : star z ⬝ᵥ z = 1) (hn : pay C C ≤ κ) :
    0 ≤ κ*pay X (ray z) + pay X C := by
  let L := limit (Fintype.card ι) κ
  have hp := square_nonnegative (error_herm κ L hx hc z)
  have he := diagonal_identity κ ht hu hk hz
  dsimp only at he
  unfold L at hp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*limit (Fintype.card ι) κ by positivity)
  linarith only [hp,he,hn,mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr hball)]

theorem weak {κ : ℝ} {S : Set (Vec ι)} (hk : 0 < κ)
    (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.IsHermitian) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X ≤ κ)
    (hz : star z ⬝ᵥ z = 1)
    (hn : ∀ C, Cond S z C → C.trace.re = 1 → pay C C ≤ κ) :
    Weak S z X κ⁻¹ := by
  intro C hc hu
  have h := bound hl hx ht hball hc.1 hu hc.2.1 hz (hn C hc hu)
  apply nonneg_of_mul_nonneg_right _ hk
  rw [mul_add,← mul_assoc, mul_inv_cancel₀ hk.ne',one_mul]
  exact h

theorem qutrit {S : Set (Vec (Fin 3 × Fin 3))} {X : Mat (Fin 3 × Fin 3)}
    {z : Vec (Fin 3 × Fin 3)}
    (hx : X.IsHermitian) (ht : X.trace.re = 1) (hball : pay X X ≤ 12/95)
    (hz : star z ⬝ᵥ z = 1)
    (hn : ∀ C, Cond S z C → C.trace.re = 1 → pay C C ≤ 12) :
    Weak S z X (12:ℝ)⁻¹ := by
  apply weak (by norm_num) _ hx ht _ hz hn
  · norm_num [limit]
  · norm_num [limit];linarith

#print axioms diagonal_identity
#print axioms bound
#print axioms weak
#print axioms qutrit
end Qutrit.ConditionalBall
