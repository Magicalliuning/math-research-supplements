import Mathlib

/-! Local lemmas for the conditional Schur block argument.
No numerical constants, concrete Bell operators, SDP duality or game value assumed here. -/
namespace JointPrice

open scoped BigOperators Matrix

theorem pin_zero {A I : Type*} [Fintype A] [Fintype I]
    (D : A → Matrix I I ℝ) (hD : ∀ a, (D a).PosSemidef)
    (x : A → I → ℝ)
    (hs : ∑ a, star (x a) ⬝ᵥ ((D a).mulVec (x a)) = 0) :
    ∀ a, (D a).mulVec (x a) = 0 := by
  have h : ∀ a, 0 ≤ star (x a) ⬝ᵥ ((D a).mulVec (x a)) :=
    fun a => (hD a).dotProduct_mulVec_nonneg _
  intro a
  apply ((hD a).dotProduct_mulVec_zero_iff _).mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hs a (Finset.mem_univ a)

theorem lift_comparison {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : I → I → J → J → ℝ) (u : J → E → E)
    (hu : ∀ j x, ‖u j x‖ = ‖x‖)
    (hn : ∀ i l j k, (i,j) ≠ (l,k) → R i l j k ≤ 0)
    (β : ℝ)
    (hsmall : ∀ x : I → ℝ, β * (∑ i, x i ^ 2) ≤
       ∑ i, ∑ l, ((∑ j, ∑ k, R i l j k) / 4) * (x i * x l))
    (d : I → E) :
    β * (∑ i, ‖d i‖ ^ 2) ≤
       ∑ i, ∑ l, ∑ j, ∑ k, (R i l j k / 4) * inner ℝ (u j (d i)) (u k (d l)) := by
  apply (hsmall (fun i => ‖d i‖)).trans
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => ?_))
  simp only [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ?_))
  by_cases he : (i,j) = (l,k)
  · simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    simp only [real_inner_self_eq_norm_sq, hu, pow_two]
    exact le_rfl
  · have h : inner ℝ (u j (d i)) (u k (d l)) ≤ ‖d i‖ * ‖d l‖ := by
      calc
        _ ≤ ‖inner ℝ (u j (d i)) (u k (d l))‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖u j (d i)‖ * ‖u k (d l)‖ := norm_inner_le_norm _ _
        _ = _ := by rw [hu, hu]
    exact mul_le_mul_of_nonpos_left h (div_nonpos_of_nonpos_of_nonneg (hn i l j k he) (by norm_num))

/-- Common corrections on the missing input sector cannot increase the uniform gap. -/
theorem translate_ceiling {G : Type*} [Fintype G] [AddCommGroup G]
    (d x : G → ℝ) (q β : ℝ)
    (hs : (∑ i, d i) = - (Fintype.card G : ℝ) * β)
    (hh : ∀ k, 0 ≤ q + ∑ i, d (i+k) * (x i)^2) :
    β * (∑ i, (x i)^2) ≤ q := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hh k)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm (f := fun k i => d (i+k) * (x i)^2)] at h
  have hm (i : G) : (∑ k, d (i+k)) = - (Fintype.card G : ℝ) * β :=
    (Equiv.sum_comp (Equiv.addLeft i) d).trans hs
  simp_rw [← Finset.sum_mul, hm] at h
  rw [← Finset.mul_sum] at h
  have hp : (0:ℝ) < Fintype.card G := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith

#print axioms pin_zero
#print axioms lift_comparison
#print axioms translate_ceiling
end JointPrice

namespace JointPrice

/-- Average the four price tests for each sign. Here x is the squared test norm,
    c the expectation of C_i, and a,b are the two K-pullback masses. -/
theorem sign_pivots (x c a b r η dp dm : ℝ)
    (hr : 0 ≤ r) (he : 0 < η)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : η*(x + c + (16*r+32*r^2)*a) ≤ dp)
    (hm : η*(x - c + (16*r+32*r^2)*b) ≤ dm)
    (hd : dp-dm = -2*c-8*r*(a-b)) :
    η*(x+4*r*(a+b)) ≤ dp ∧ η*(x+4*r*(a+b)) ≤ dm := by
  have hx : 0 ≤ η*(8*r+32*r^2)*a := by positivity
  have hy : 0 ≤ η*(8*r+32*r^2)*b := by positivity
  have l : η*(x+4*r*(a+b)) + η/2*(dm-dp) ≤ dp := by
    linarith only [hp, congrArg (fun v : ℝ => η*v) hd, hx]
  have u : η*(x+4*r*(a+b)) + η/2*(dp-dm) ≤ dm := by
    linarith only [hm, congrArg (fun v : ℝ => η*v) hd, hy]
  rcases le_total dp dm with h | h
  · have h' := mul_nonneg (half_pos he).le (sub_nonneg.mpr h)
    constructor <;> linarith only [h,h',l]
  · have h' := mul_nonneg (half_pos he).le (sub_nonneg.mpr h)
    constructor <;> linarith only [h,h',u]

#print axioms sign_pivots
end JointPrice
