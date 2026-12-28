import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Mirror04
open Finset
set_option maxHeartbeats 450000

/-- Equality at a diagonal of a Hermitian scaled projection. -/
theorem zero_column {ι : Type*} [Fintype ι] (v : ι → ℂ) (o i : ι)
    (hi : i ≠ o) (h : ∑ j, Complex.normSq (v j) = Complex.normSq (v o)) :
    v i = 0 := by
  classical
  have hu : ∑ j ∈ univ.erase o, Complex.normSq (v j) = 0 := by
    have ht := sum_erase_add (s := univ) (fun j => Complex.normSq (v j)) (mem_univ o)
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).mp hu
  exact Complex.normSq_eq_zero.mp (hz i (mem_erase.mpr ⟨hi,mem_univ i⟩))

/-- Apply the minimum-term inequality with the zero index allowed. -/
theorem pair_max (a M : ℝ) (hp : 2*a ≤ M)
    (hc : a + min a 0 - M ≤ 2*a) : 0 ≤ M := by
  rcases le_total a 0 with h|h
  · rw [min_eq_left h] at hc
    linarith
  · linarith

theorem phase_directions (d X Y : ℝ) (h : X+Y = -2*d) (hx : 0 ≤ X) :
    d ≤ X+d ∧ Y+d ≤ -d := by constructor <;> linarith

theorem sides (d a b X Y : ℝ) (h : X+Y= -2*d) (hp : 0 ≤ X)
    (h1 : a ≤ Y/2) (h2 : b ≤ X/2) :
    a ≤ -d ∧ a+b ≤ -d := by constructor <;> linarith

theorem boundary (a b d : ℝ) (ha : a ≤ -d) (hb : b ≤ -d)
    (hm : -a-b ≤ 2*d) : a = -d ∧ b = -d := by constructor <;> linarith

theorem residue_separated (a b d : ℝ) (hd : 0 < d) (hp : a+b= -d) :
    ¬ (d+a=0 ∧ d+b=0) := by rintro ⟨h,k⟩; linarith

/-- Scaling a noncentral row by X=δ x/x₀ and Y=δ y/y₀, δ²=2h. -/
theorem scaled_row {K : Type*} [Field K] (δ h x y X M U : K)
    (hδ : δ^2=2*h) (hX : X*y=δ*x) (hM : M*y^2=δ^4*U)
    (hrow : x^2 + 2*U=0) (hy : y ≠ 0) (h2 : (2:K) ≠ 0) :
    h*X^2+M=0 := by
  apply (mul_eq_zero.mp (show 2 * (h*X^2+M) = 0 from ?_)).resolve_left h2
  apply (mul_eq_zero.mp (show (2 * (h*X^2+M))*y^2=0 from ?_)).resolve_right (pow_ne_zero 2 hy)
  calc
    2*(h*X^2+M)*y^2 = 2*h*(X*y)^2 + 2*(M*y^2) := by ring
    _ = δ^4*(x^2+2*U) := by rw [hX,hM,← hδ]; ring
    _ = 0 := by rw [hrow,mul_zero]

theorem no_singleton {K ι : Type*} [Field K] (t : Finset ι) (f : ι → K)
    (h : ∑ i ∈ t, f i = 0) (j : ι) (hj : j ∈ t) (hn : f j ≠ 0) :
    ∃ i ∈ t, i ≠ j ∧ f i ≠ 0 := by
  by_contra! h0
  rw [sum_eq_single_of_mem j hj (fun i hi hij => h0 i hi hij)] at h
  exact hn h

end Mirror04
#print axioms Mirror04.zero_column
#print axioms Mirror04.pair_max
#print axioms Mirror04.phase_directions
#print axioms Mirror04.sides
#print axioms Mirror04.boundary
#print axioms Mirror04.residue_separated
#print axioms Mirror04.scaled_row
#print axioms Mirror04.no_singleton
