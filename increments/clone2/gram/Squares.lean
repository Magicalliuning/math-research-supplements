import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Adding Gram squares and affine null equations to an upper comparison. -/
noncomputable section
namespace Clone2.Gram
open scoped RealInnerProductSpace

variable {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def product (f g : I → ℝ) := ∑ i, f i * g i
def line (r t : I → ℝ) (z : ℝ) : I → ℝ := fun i => r i + z*t i

theorem total_line (r t v : I → ℝ) (z : ℝ) :
    product (line r t z) v = product r v + z * product t v := by
  simp only [line,product,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

def form (X : J → H) (A : J → K → ℝ) :=
  ∑ k, ∑ i, ∑ j, (A i k * A j k) * ⟪X i,X j⟫

theorem as_square (X : J → H) (c : J → ℝ) :
    (∑ i, ∑ j, (c i*c j)*⟪X i,X j⟫) = ‖∑ i, c i • X i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (X j) (X i)]

theorem sum_nonnegative (X : J → H) (A : J → K → ℝ) : 0 ≤ form X A :=
  Finset.sum_nonneg fun k _ => by rw [as_square X (fun i => A i k)]; exact sq_nonneg _

theorem weighted_bound (v w : I → ℝ) (h : ∀ i, |v i| ≤ w i) (r : I → ℝ) :
    product r v ≤ ∑ i, |r i| * w i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem two_ends {l u z : ℝ} (hl : l ≤ z) (hu : z < u)
    (r t v : I → ℝ) (h₁ : product (line r t l) v < l)
    (h₂ : product (line r t u) v < u) :
    product (line r t z) v < z := by
  rw [total_line] at h₁ h₂ ⊢
  have h := mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hu)
  have h' := mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hl)
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr (hl.trans_lt hu))).mp
  linarith only [h,h']

theorem contradiction_at {l u z : ℝ} (hl : l ≤ z) (hu : z < u)
    (r t v : I → ℝ) (G : ℝ) (hbound : z ≤ G) (X : J → H) (A : J → K → ℝ)
    (N : ℝ) (hn : N = 0)
    (he : product (line r t z) v = G + form X A + N)
    (h₁ : product (line r t l) v < l) (h₂ : product (line r t u) v < u) : False := by
  have h := two_ends hl hu r t v h₁ h₂
  linarith only [h,hbound,he,hn,sum_nonnegative X A]

theorem tangent {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 4*m^2 ≤ a*b) :
    |m| ≤ ((27/25)*a+b/(27/25))/4 := by
  have ht : 0 ≤ 27/25*a+b/(27/25) := by positivity
  have h : (27/25*a+b/(27/25))^2 ≥ 16*|m|^2 := by
    rw [sq_abs]
    linarith only [hm,sq_nonneg (27/25*a-b/(27/25))]
  nlinarith
end Clone2.Gram
