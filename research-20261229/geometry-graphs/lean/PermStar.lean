import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The signal in the conditional count of a decorated star at a
full-colour partition. Computations take place in ℤ or ℚ. -/
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
open Finset

variable {α : Type*} [DecidableEq α]

def boost (A : Finset α) (i : α) : ℤ := if i ∈ A then 2 else 1

lemma extra (D : ℤ) (A B : Finset α) (i : α) :
    D * boost A i * boost B i - 1 =
    (D-1) + (if i ∈ A then D else 0) +
    (if i ∈ B then D else 0) + (if i ∈ A ∩ B then D else 0) := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [boost,ha,hb] <;> ring

theorem attachment [Fintype α] (D : ℤ) (A B : Finset α) :
    (∑ i, (D * boost A i * boost B i - 1)) =
    D * ((Fintype.card α:ℤ) + A.card + B.card + (A ∩ B).card) - Fintype.card α := by
  have h (s : Finset α) : (∑ i : α, if i ∈ s then D else 0) = s.card * D := by
    rw [←sum_filter]
    simp
  simp only [extra,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,h]
  ring

def slope (p : ℚ) := p*(1-3*p-p^2)/(1+p)
def offset (k p : ℚ) := k*(1+p)^2

theorem signal (k r p : ℚ) (hp : 0 ≤ p) :
    k + (2*p+p^2)*(k-r) + 3*r*(p/(1+p)) = offset k p + slope p * r := by
  have hn : 1+p ≠ 0 := by linarith
  unfold offset slope
  field_simp
  ring

theorem strict_signal {k p : ℚ} (hk : 3 ≤ k)
    (hc : 1 ≤ (k+3)*p) (hs : p ≤ 2/9) :
    0 < slope p ∧ 1 ≤ 10*k*slope p ∧ offset k p + k*slope p ≤ 2*k := by
  have hp : 0 < p := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k+3) h]
  have ht : 0 < 1+p := by linarith
  have h1 : p/5 ≤ slope p := by
    unfold slope
    rw [le_div_iff₀ ht]
    have he : 0 ≤ 4-16*p-5*p^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hs)]
    nlinarith [mul_nonneg hp.le he]
  have h2 : slope p ≤ p := by
    unfold slope
    rw [div_le_iff₀ ht]
    nlinarith [mul_nonneg hp.le (sq_nonneg p)]
  have h3 : (1+p)^2+p ≤ 2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hs)]
  have h4 : 0 ≤ k := by linarith
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) hp.le,mul_le_mul_of_nonneg_left h1 h4]
  · unfold offset
    linarith [mul_le_mul_of_nonneg_left h2 h4,mul_le_mul_of_nonneg_left h3 h4]

#print axioms attachment
#print axioms signal
#print axioms strict_signal
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
