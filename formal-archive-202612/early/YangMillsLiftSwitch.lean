import YangMillsCenterSheet
import Mathlib.Tactic

/-! A center sign fiber with arbitrary background face readings. The pair
uses the actual and the locally free signs over common adjoint links. -/
namespace YangMillsLiftSwitch
open scoped BigOperators
noncomputable section
variable {ι α : Type*}

/-- Exact physical Boltzmann invariance on crossed faces. -/
theorem paired_action [Fintype ι] (z : ℝ) (f g f' g' : ι → ℝ)
    (exchange : ∀ i, f' i+g' i=f i+g i) :
    Real.exp (z*(∑ i, f' i))*Real.exp (z*(∑ i, g' i)) =
      Real.exp (z*(∑ i, f i))*Real.exp (z*(∑ i, g i)) := by
  simp_rw [← Real.exp_add,← mul_add,← Finset.sum_add_distrib]
  exact congrArg (fun t : ℝ => Real.exp (z*t))
    (Finset.sum_congr rfl fun i _ => exchange i)

/-- A weak minority leaves a positive trace sum on the disagreement animal. -/
theorem component_flux [DecidableEq ι] (C weak : Finset ι) (f : ι → ℝ)
    (subset : weak ⊆ C) (minority : 4*weak.card ≤ C.card)
    (hb : ∀ i ∈ weak, -(1:ℝ) ≤ f i)
    (hg : ∀ i ∈ C \ weak, 1/2 ≤ f i) :
    (C.card : ℝ)/8 ≤ ∑ i ∈ C, f i := by
  have good := Finset.sum_le_sum hg
  have bad := Finset.sum_le_sum hb
  have nr := Finset.card_sdiff_add_card_eq_card subset
  have nr' : (((C \ weak).card : ℝ)+(weak.card:ℝ))=C.card := by exact_mod_cast nr
  have count : 4*(weak.card:ℝ) ≤ C.card := by exact_mod_cast minority
  rw [← Finset.sum_sdiff subset]
  simp only [Finset.sum_const,nsmul_eq_mul] at good bad
  linarith

/-- A fixed component switch injects penalized weights into the full free
fiber. No assumption about the marginal distribution of the free replica. -/
theorem free_component [Fintype α] (C : Finset α) (flip : Equiv.Perm α)
    (w : α → ℝ) {r : ℝ} (h : ∀ a ∈ C, w a ≤ r*w (flip a))
    (hn : ∀ a, 0 ≤ w a) (hr : 0 ≤ r) :
    (∑ a ∈ C, w a) ≤ r*(∑ a, w a) := by
  have all : (∑ a, w (flip a)) = ∑ a, w a := Equiv.sum_comp flip w
  calc
    _ ≤ ∑ a ∈ C, r*w (flip a) := Finset.sum_le_sum h
    _ = r*∑ a ∈ C, w (flip a) := by rw [Finset.mul_sum]
    _ ≤ r*∑ a, w (flip a) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun a _ _ => hn _) hr
    _ = _ := by rw [all]

/-- Sign reversal of the difference, multiplied by any exterior observable,
cancels exactly under a joint weight-preserving good-event switch. -/
theorem exterior_error [Fintype α] [DecidableEq α] (bad : Finset α)
    (flip : Equiv.Perm α) (w : α → ℝ) (reading : α → ℂ)
    (stable : ∀ a, flip a ∈ bad ↔ a ∈ bad)
    (invar : ∀ a, w (flip a)=w a) (hn : ∀ a, 0 ≤ w a)
    (odd : ∀ a ∉ bad, reading (flip a) = -reading a)
    (B : ℝ) (cap : ∀ a ∈ bad, ‖reading a‖ ≤ B) :
    ‖∑ a, (w a:ℂ)*reading a‖ ≤ B * ∑ a ∈ bad, w a := by
  classical
  let rest (a : α) : ℂ := if a ∈ bad then 0 else (w a:ℂ)*reading a
  have fr (a : α) : rest (flip a) = -rest a := by
    by_cases ha : a ∈ bad <;> simp [rest,stable,ha,invar,odd]
  have zero : ∑ a, rest a = 0 := by
    have eqn := Equiv.sum_comp flip rest
    simp_rw [fr,Finset.sum_neg_distrib] at eqn
    linear_combination -eqn/2
  have split (a : α) : (w a:ℂ)*reading a =
      (if a ∈ bad then (w a:ℂ)*reading a else 0)+rest a := by
    by_cases ha : a ∈ bad <;> simp [ha,rest]
  rw [Finset.sum_congr rfl (fun a _ => split a), Finset.sum_add_distrib, zero, add_zero]
  simp only [Finset.sum_ite_mem,Finset.univ_inter]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn a),mul_comm B]
  exact mul_le_mul_of_nonneg_left (cap a ha) (hn a)

end
end YangMillsLiftSwitch
