import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Delete the larger summand of each original representation of a marked target. -/

open Finset AdditiveCombinatorics
open scoped Classical

namespace Erdos66PeakEdits

/-- A point survives if it is never the larger endpoint of a marked representation. -/
def prune (B T : Set ℕ) : Set ℕ :=
  {y | y ∈ B ∧ ∀ x ≤ y, x ∈ B → x + y ∉ T}

theorem prune_subset (B T : Set ℕ) : prune B T ⊆ B := fun _ h ↦ h.1

/-- Marked targets have no surviving pair, including a possible diagonal pair. -/
theorem prune_misses {B T : Set ℕ} {n : ℕ} (hn : n ∈ T) : sumRep (prune B T) n = 0 := by
  classical
  rw [sumRep_def, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hp
  obtain ⟨hs,hx,hy⟩ := Finset.mem_filter.mp hp
  have hsum : x + y = n := Finset.mem_antidiagonal.mp hs
  rcases le_total x y with h | h
  · exact hy.2 x h hx.1 (hsum ▸ hn)
  · exact hx.2 y h hy.1 (by rwa [Nat.add_comm y x, hsum])

private noncomputable def oldPairs (B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun p ↦ p.1 ∈ B ∧ p.2 ∈ B

/-- The marked targets up to `2*X` pay for all deletions up to `X`. -/
theorem prune_cost (B T : Set ℕ) (X : ℕ) :
    ((Finset.range (X+1)).filter (fun y ↦ y ∈ B ∧ y ∉ prune B T)).card ≤
      ∑ n ∈ (Finset.range (2*X+1)).filter (· ∈ T), sumRep B n := by
  classical
  let targets := (Finset.range (2*X+1)).filter (· ∈ T)
  let pairs := targets.biUnion (oldPairs B)
  have sub : ((Finset.range (X+1)).filter (fun y ↦ y ∈ B ∧ y ∉ prune B T)) ⊆
      pairs.image Prod.snd := by
    intro y hy
    obtain ⟨hr,hyB,hyP⟩ := Finset.mem_filter.mp hy
    have hyX := Finset.mem_range.mp hr
    have hbad : ¬ ∀ x ≤ y, x ∈ B → x+y ∉ T := fun h ↦ hyP ⟨hyB,h⟩
    push Not at hbad
    obtain ⟨x,hxy,hx,ht⟩ := hbad
    refine Finset.mem_image.mpr ⟨(x,y), ?_, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨x+y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr rfl,hx,hyB⟩
  calc
    _ ≤ (pairs.image Prod.snd).card := Finset.card_le_card sub
    _ ≤ pairs.card := Finset.card_image_le
    _ ≤ ∑ n ∈ targets, (oldPairs B n).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun n _ ↦ (sumRep_def B n).symm)

/-- Weighted ordered pairs hit by an arbitrary deletion set, including adaptive choices. -/
theorem weighted_deletion {ι : Type*} [DecidableEq ι] (V D : Finset ι) (hD : D ⊆ V)
    (w : ι → ι → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) :
    (∑ x ∈ V, ∑ y ∈ V, if x ∈ D ∨ y ∈ D then w x y else 0)^2 ≤
      4 * (D.card : ℝ) * ∑ x ∈ V, (∑ y ∈ V, w x y)^2 := by
  let deg := fun x ↦ ∑ y ∈ V, w x y
  let first := fun x y ↦ if x ∈ D then w x y else 0
  have hpoint (x y : ι) : (if x ∈ D ∨ y ∈ D then w x y else 0) ≤ first x y + first y x := by
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [first,hx,hy,hs y x,hw]
  have hf : (∑ x ∈ V, ∑ y ∈ V, first x y) = ∑ x ∈ D, deg x := by
    have heq : V.filter (· ∈ D) = D := by ext x; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hD h,h⟩⟩
    rw [← heq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ D <;> simp [first,deg,hx]
  have hbound : (∑ x ∈ V, ∑ y ∈ V, if x ∈ D ∨ y ∈ D then w x y else 0) ≤
      2 * ∑ x ∈ D, deg x := by
    have h := Finset.sum_le_sum fun x (_ : x ∈ V) ↦ Finset.sum_le_sum fun y (_ : y ∈ V) ↦ hpoint x y
    have hswap : (∑ x ∈ V, ∑ y ∈ V, first y x) = ∑ x ∈ V, ∑ y ∈ V, first x y := Finset.sum_comm
    simpa only [Finset.sum_add_distrib, hswap, hf, two_mul] using h
  have hpos : 0 ≤ ∑ x ∈ V, ∑ y ∈ V, if x ∈ D ∨ y ∈ D then w x y else 0 :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by split <;> simp [hw]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1:ℝ)) deg
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hD (fun x _ _ ↦ sq_nonneg (deg x))
  calc
    _ ≤ (2 * ∑ x ∈ D, deg x)^2 := by simpa only [sq] using mul_self_le_mul_self hpos hbound
    _ = 4 * (∑ x ∈ D, deg x)^2 := by ring
    _ ≤ 4 * ((D.card : ℝ) * ∑ x ∈ V, (deg x)^2) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))) (by norm_num)
    _ = _ := by rw [mul_assoc]

end Erdos66PeakEdits
