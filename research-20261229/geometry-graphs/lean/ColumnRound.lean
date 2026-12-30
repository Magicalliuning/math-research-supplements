import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact column rounding with additive costs. Only positive fractional parts can round up. -/

open Finset
namespace LatticeMix

private theorem cheapest {n : ℕ} (c : Fin n → ℝ) (r : ℕ)
    (U : Finset (Fin n)) (hr : r ≤ U.card) :
    ∃ (S : Finset (Fin n)) (t : ℝ), S ⊆ U ∧ S.card = r ∧
      (∀ i ∈ S, c i ≤ t) ∧ (∀ i ∈ U, i ∉ S → t ≤ c i) := by
  induction r generalizing U with
  | zero =>
    rcases U.eq_empty_or_nonempty with h | h
    · exact ⟨∅,0,by simp [h]⟩
    obtain ⟨j,_,hj⟩ := U.exists_min_image c h
    exact ⟨∅,c j,empty_subset _,card_empty,by simp,fun i hi _ => hj i hi⟩
  | succ r ih =>
    have hu : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha,hm⟩ := U.exists_min_image c hu
    obtain ⟨S,t,hS,hc,h₁,h₂⟩ := ih (U.erase a) (by rw [card_erase_of_mem ha]; omega)
    have hna : a ∉ S := fun h => notMem_erase _ _ (hS h)
    refine ⟨insert a S,max t (c a),insert_subset ha (hS.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hna,hc],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · exact le_max_right _ _
      exact (h₁ _ hs).trans (le_max_left _ _)
    · intro i hi hn
      rw [mem_insert, not_or] at hn
      exact max_le (h₂ i (mem_erase.mpr ⟨hn.1,hi⟩) hn.2) (hm _ hi)

theorem binary_round {n : ℕ} (p c : Fin n → ℝ) (r : ℕ)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) (hp : ∑ i, p i = (r : ℝ)) :
    ∃ S : Finset (Fin n), S.card = r ∧ (∀ i ∈ S, 0 < p i) ∧
      (∑ i, (if i ∈ S then (1 : ℝ) else 0) * c i) ≤ ∑ i, p i * c i := by
  let U := univ.filter (fun i => 0 < p i)
  have hU (i) : i ∈ U ↔ 0 < p i := by simp [U]
  have hcard : r ≤ U.card := by
    have hu : (r : ℝ) ≤ U.card := by
      rw [← hp, show (U.card : ℝ) = ∑ i, if 0 < p i then (1 : ℝ) else 0 by
        rw [sum_boole]]
      apply sum_le_sum
      intro i _
      split_ifs with hi
      · exact h₁ _
      exact le_of_not_gt hi
    exact_mod_cast hu
  obtain ⟨S,t,hs,hr,hmin,hmax⟩ := cheapest c r U hcard
  refine ⟨S,hr,fun i hi => (hU i).mp (hs hi),?_⟩
  let q := fun i => if i ∈ S then (1 : ℝ) else 0
  have hq : ∑ i, q i = (r : ℝ) := by simp [q,hr]
  have hpoint (i) : q i * c i - q i * t ≤ p i * c i - p i * t := by
    rw [← mul_sub, ← mul_sub]
    by_cases hi : i ∈ S
    · rw [show q i = 1 from if_pos hi]
      exact mul_le_mul_of_nonpos_right (h₁ i) (sub_nonpos.mpr (hmin i hi))
    rw [show q i = 0 from if_neg hi, zero_mul]
    by_cases hu : i ∈ U
    · exact mul_nonneg (h₀ _) (sub_nonneg.mpr (hmax _ hu hi))
    have hz : p i = 0 := le_antisymm (not_lt.mp (mt (hU i).mpr hu)) (h₀ i)
    rw [hz,zero_mul]
  have h := sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hq,hp] at h
  exact (sub_le_sub_iff_right _).mp h

/-- The selected integral entries are strictly within one of their original values.
The operation preserves the column sum, and bounds the cost by linear interpolation. -/
theorem round_column {n : ℕ} (x : Fin n → ℝ) (C : Fin n → ℤ → ℝ)
    (h : ∑ i, x i = 0) :
    ∃ z : Fin n → ℤ, ∑ i, z i = 0 ∧ (∀ i, |x i - z i| < 1) ∧
      ∑ i, C i (z i) ≤ ∑ i, ((1 - Int.fract (x i)) * C i ⌊x i⌋ +
        Int.fract (x i) * C i (⌊x i⌋+1)) := by
  let p (i) := Int.fract (x i)
  let d (i) := C i (⌊x i⌋+1) - C i ⌊x i⌋
  let R : ℤ := -(∑ i, ⌊x i⌋)
  have hp : ∑ i, p i = (R : ℝ) := by
    simp only [p,Int.fract,sum_sub_distrib,h,zero_sub,R,Int.cast_neg,Int.cast_sum]
  have hr : 0 ≤ R := by
    have hn : (0 : ℝ) ≤ R := hp ▸ (sum_nonneg fun i _ => Int.fract_nonneg (x i))
    exact_mod_cast hn
  have hpn : ∑ i, p i = (R.toNat : ℝ) := by rw [hp]; exact_mod_cast (Int.toNat_of_nonneg hr).symm
  obtain ⟨S,hS,hs,hc⟩ := binary_round p d R.toNat (fun i => Int.fract_nonneg _)
    (fun i => (Int.fract_lt_one _).le) hpn
  let z (i) : ℤ := ⌊x i⌋ + if i ∈ S then 1 else 0
  refine ⟨z,?_,?_,?_⟩
  · have he : (∑ i, if i ∈ S then (1 : ℤ) else 0) = R := by
      rw [sum_boole,show univ.filter (fun i => i ∈ S) = S by ext; simp,hS,Int.toNat_of_nonneg hr]
    unfold z
    rw [sum_add_distrib,he]
    exact add_neg_cancel _
  · intro i
    have h₀ := Int.fract_nonneg (x i)
    have h₁ := Int.fract_lt_one (x i)
    rw [abs_lt]
    by_cases hi : i ∈ S
    · have ht : 0 < Int.fract (x i) := hs _ hi
      simp only [z,if_pos hi,Int.cast_add,Int.cast_one]
      constructor <;> linarith [Int.fract_add_floor (x i)]
    · simp only [z,if_neg hi,add_zero]
      constructor <;> linarith [Int.fract_add_floor (x i)]
  · have left (i) : C i (z i) = C i ⌊x i⌋ + (if i ∈ S then (1 : ℝ) else 0) * d i := by
      by_cases hi : i ∈ S <;> simp [z,d,hi]
    have right (i) : (1 - Int.fract (x i)) * C i ⌊x i⌋ + Int.fract (x i) * C i (⌊x i⌋+1) =
        C i ⌊x i⌋ + p i * d i := by unfold p d; ring
    simp only [left,right,sum_add_distrib]
    exact add_le_add_right hc _

#print axioms round_column
end LatticeMix
