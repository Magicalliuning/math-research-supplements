import Mathlib.Tactic

/-! Finite-cavity character positivity for a deleted Wilson link. -/
namespace YangMillsAdjointCavity
open scoped BigOperators
noncomputable section
variable {G ι κ : Type*} [Group G] [Fintype G]

theorem character_sum_nonneg (χ : G →* ℝ) : 0 ≤ ∑ x, χ x := by
  by_cases h : ∀ x, χ x = 1
  · simp [h]
  · push Not at h
    obtain ⟨y,hy⟩ := h
    have eqn := Equiv.sum_comp (Equiv.mulLeft y) (fun x => χ x)
    change ∑ x, χ (y*x) = ∑ x, χ x at eqn
    simp_rw [map_mul] at eqn
    rw [← Finset.mul_sum] at eqn
    have zero : (χ y - 1) * (∑ x, χ x) = 0 := by linarith
    exact le_of_eq (Or.resolve_left (mul_eq_zero.mp zero) (sub_ne_zero.mpr hy)).symm

def weight (s : Finset ι) (bond : ι → G →* ℝ) (t : ι → ℝ) (x : G) : ℝ :=
  ∏ i ∈ s, (1+t i*bond i x)

theorem tilted_moment (s : Finset ι) (bond : ι → G →* ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (χ : G →* ℝ) :
    0 ≤ ∑ x, χ x * weight s bond t x := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty => simpa [weight] using character_sum_nonneg χ
  | @insert i s hi ih =>
    have part (x : G) : χ x * weight (insert i s) bond t x =
        χ x * weight s bond t x + t i * ((χ*bond i) x * weight s bond t x) := by
      simp [weight,Finset.prod_insert hi,MonoidHom.mul_apply]; ring
    simp_rw [part,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_nonneg (ih χ) (mul_nonneg (ht i) (ih (χ*bond i)))

theorem plus_partition (s : Finset κ) (test : κ → G →* ℝ) (W : G → ℝ)
    (hm : ∀ χ : G →* ℝ, 0 ≤ ∑ x, χ x*W x) :
    ∀ χ : G →* ℝ, (∑ x, χ x*W x) ≤ ∑ x, χ x*W x*∏ j ∈ s, (1+test j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro χ
    have eqn (x : G) : χ x*W x*∏ k ∈ insert j s, (1+test k x) =
      χ x*W x*(∏ k ∈ s, (1+test k x)) +
      (χ*test j) x*W x*(∏ k ∈ s, (1+test k x)) := by
      rw [Finset.prod_insert hj,MonoidHom.mul_apply]; ring
    simp_rw [eqn,Finset.sum_add_distrib]
    exact (ih χ).trans (le_add_of_nonneg_right ((hm _).trans (ih (χ*test j))))

theorem all_plus (s : Finset κ) (test : κ → G →* ℝ) (W : G → ℝ)
    (hm : ∀ χ : G →* ℝ, 0 ≤ ∑ x, χ x*W x)
    (signs : ∀ j x, test j x = 1 ∨ test j x = -1) :
    (∑ x, W x) ≤ (2:ℝ)^s.card *
      ∑ x, (if ∀ j ∈ s, test j x = 1 then W x else 0) := by
  classical
  have p := plus_partition s test W hm 1
  have read (x : G) : (∏ j ∈ s, (1+test j x)) =
      (if ∀ j ∈ s, test j x = 1 then (2:ℝ)^s.card else 0) := by
    by_cases h : ∀ j ∈ s, test j x = 1
    · simp only [if_pos h]
      calc
        _ = ∏ _j ∈ s, (2:ℝ) := Finset.prod_congr rfl (by intro j hj; rw [h j hj]; norm_num)
        _ = _ := by simp
    · rw [if_neg h]
      push Not at h
      obtain ⟨j,hj,hneg⟩ := h
      exact Finset.prod_eq_zero hj (by rw [(signs j x).resolve_left hneg]; norm_num)
  simp only [MonoidHom.one_apply,one_mul] at p
  refine p.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [read]; split_ifs <;> ring

theorem boltzmann_character (a z : ℝ) (hz : z=1 ∨ z= -1) :
    Real.exp (a*z) = Real.cosh a * (1+Real.tanh a*z) := by
  have hp := Real.cosh_pos a
  rcases hz with rfl | rfl <;> rw [Real.tanh_eq_sinh_div_cosh,Real.cosh_eq,Real.sinh_eq] <;>
    simp only [mul_one,mul_neg_one] <;> field_simp <;> ring

/-- Squared support function gains of the tilted versus the opposite sign. -/
theorem tilted_axes : (5+(3:ℝ)/5)^2+(4/5:ℝ)^2=32 ∧
    (5-(3:ℝ)/5)^2+(4/5:ℝ)^2=20 ∧
    (4/5:ℝ)/(5+3/5) = 1/7 := by norm_num
end
end YangMillsAdjointCavity
