import ShadowBase
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
# Inclusion moments and traces

The least order of a nonzero inclusion moment gives a shattered set.
The incidence map uses only d-subsets in the actual shadow.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {d : ℕ}

def moment (μ : F → ℚ) (S : Finset α) : ℚ :=
  ∑ A : F, if S ⊆ A.val then μ A else 0

def cell (μ : F → ℚ) (P N : Finset α) : ℚ :=
  ∑ A : F, if P ⊆ A.val ∧ Disjoint N A.val then μ A else 0

theorem cell_insert (μ : F → ℚ) (P N : Finset α) (i : α) :
    cell μ P (insert i N) = cell μ P N - cell μ (insert i P) N := by
  unfold cell
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro A _
  by_cases hi : i ∈ A.val
  · simp [insert_subset_iff, hi, disjoint_insert_left]
  · simp [insert_subset_iff, hi, disjoint_insert_left]

theorem cell_formula (μ : F → ℚ) (P N : Finset α) (hdis : Disjoint P N)
    (hzero : ∀ U : Finset α, U ⊆ P ∪ N → U.card < (P ∪ N).card → moment μ U = 0) :
    cell μ P N = (-1 : ℚ) ^ N.card * moment μ (P ∪ N) := by
  induction N using Finset.induction_on generalizing P with
  | empty => simp [cell, moment]
  | @insert i N hi ih =>
    have hiP : i ∉ P := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
    have hnot : i ∉ P ∪ N := by simp [hiP, hi]
    have hd : Disjoint P N := disjoint_of_subset_right (subset_insert _ _) hdis
    have hdi : Disjoint (insert i P) N := by simp [disjoint_insert_left, hi, hd]
    have heq : insert i P ∪ N = P ∪ insert i N := by rw [union_insert, insert_union]
    have hlt : (P ∪ N).card < (P ∪ insert i N).card := by
      rw [union_insert, card_insert_of_notMem hnot]
      omega
    have hs : P ∪ N ⊆ P ∪ insert i N := by
      rw [union_insert]
      exact subset_insert _ _
    have hz := hzero _ hs hlt
    rw [cell_insert, ih P hd (fun U hu hh => hzero U (hu.trans hs) (hh.trans hlt)), hz, mul_zero,
      ih (insert i P) hdi (by rw [heq]; exact hzero), heq, card_insert_of_notMem hi, pow_succ]
    simp

theorem shatters_of_min_moment {μ : F → ℚ} {S : Finset α}
    (hs : moment μ S ≠ 0)
    (hmin : ∀ U : Finset α, U ⊆ S → U.card < S.card → moment μ U = 0) : F.Shatters S := by
  intro T ht
  have hu : T ∪ (S \ T) = S := union_sdiff_of_subset ht
  have hd : Disjoint T (S \ T) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hne : cell μ T (S \ T) ≠ 0 := by
    rw [cell_formula μ _ _ hd (by rw [hu]; exact hmin), hu]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs
  by_contra h
  apply hne
  refine sum_eq_zero ?_
  intro A _
  apply if_neg
  rintro ⟨hta, hdis⟩
  apply h
  refine ⟨A.val, A.property, Subset.antisymm ?_ (subset_inter ht hta)⟩
  intro i hi
  by_contra hnot
  exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hnot⟩)
    (mem_inter.mp hi).2

theorem moments_vanish_on {μ : F → ℚ} (hvc : F.vcDim ≤ d)
    (S : Finset α) (hzero : ∀ U : Finset α, U ⊆ S → U.card ≤ d → moment μ U = 0) :
    moment μ S = 0 := by
  generalize hc : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_contra hne
    have hsh := shatters_of_min_moment hne
      (fun U hus hu => ih U.card (by omega) U
        (fun T htu ht => hzero T (htu.trans hus) ht) rfl)
    exact hne (hzero S Subset.rfl (hsh.card_le_vcDim.trans hvc))

theorem moments_vanish {μ : F → ℚ} (hvc : F.vcDim ≤ d)
    (hzero : ∀ U : Finset α, U.card ≤ d → moment μ U = 0) (S : Finset α) :
    moment μ S = 0 :=
  moments_vanish_on hvc S (fun U _ hu => hzero U hu)

theorem moment_member (μ : F → ℚ) (hac : IsAC F) (A : F) : moment μ A.val = μ A := by
  unfold moment
  rw [sum_eq_single A]
  · simp
  · intro B _ hne
    exact if_neg (fun h => hne (Subtype.ext (hac A.val A.property B.val B.property h).symm))
  · intro h
    exact (h (mem_univ _)).elim

theorem low_moments_injective {μ : F → ℚ} (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hzero : ∀ U : Finset α, U.card ≤ d → moment μ U = 0) : μ = 0 := by
  ext A
  exact (moment_member μ hac A).symm.trans (moments_vanish hvc hzero _)

def incidence (d : ℕ) (F : Finset (Finset α)) : (F → ℚ) →ₗ[ℚ] (shadow d F → ℚ) where
  toFun μ T := moment μ T.val
  map_add' μ ν := by
    funext T
    simp only [moment, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun A _ => by split <;> simp)
  map_smul' c μ := by
    funext T
    simp only [moment, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun A _ => by split <;> simp)

theorem exact_moments_zero {μ : F → ℚ} (h : incidence d F μ = 0)
    (T : Finset α) (ht : T.card = d) : moment μ T = 0 := by
  by_cases ht' : T ∈ shadow d F
  · exact congrFun h ⟨T, ht'⟩
  · exact sum_eq_zero fun A _ =>
      if_neg fun hta => ht' (mem_shadow.mpr ⟨ht, A.val, A.property, hta⟩)

theorem card_le_shadow_of_injective (h : Function.Injective (incidence d F)) :
    F.card ≤ (shadow d F).card := by
  have hr := LinearMap.finrank_le_finrank_of_injective h
  simpa only [Module.finrank_pi, Fintype.card_coe] using hr

end VCShadow
