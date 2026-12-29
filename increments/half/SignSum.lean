import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Signed sums over permutations and the full-cycle contribution. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open Equiv Equiv.Perm Finset
open scoped Classical
variable {k : ℕ}

abbrev Labels (k : ℕ) := Fin (k+1)
abbrev Order (k : ℕ) := Equiv.Perm (Labels k)

def ε (π : Order k) : ℤ := (sign π : ℤˣ)

lemma eps_comp (π σ : Order k) : ε (π*σ) = ε π * ε σ := by
  unfold ε
  rw [map_mul,Units.val_mul]

lemma eps_inv (π : Order k) : ε π⁻¹ = ε π := by
  unfold ε
  rw [map_inv,Int.units_inv_eq_self]

lemma eps_swap {i j : Labels k} (h : i ≠ j) : ε (swap i j) = -1 := by
  unfold ε
  rw [sign_swap h]
  rfl

lemma left_cancel (f : Order k → ℤ) {i j : Labels k} (h : i ≠ j)
    (hf : ∀ π, f (swap i j * π) = f π) : ∑ π, ε π * f π = 0 := by
  have e := Equiv.sum_comp (Equiv.mulLeft (swap i j)) (fun π => ε π * f π)
  change ∑ π, ε (swap i j * π) * f (swap i j * π) = ∑ π, ε π * f π at e
  simp only [hf,eps_comp,eps_swap h,neg_mul,one_mul,Finset.sum_neg_distrib] at e
  omega

lemma right_cancel (f : Order k → ℤ) {i j : Labels k} (h : i ≠ j)
    (hf : ∀ π, f (π * swap i j) = f π) : ∑ π, ε π * f π = 0 := by
  have e := Equiv.sum_comp (Equiv.mulRight (swap i j)) (fun π => ε π * f π)
  change ∑ π, ε (π * swap i j) * f (π * swap i j) = ∑ π, ε π * f π at e
  simp only [hf,eps_comp,eps_swap h,mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib] at e
  omega

/-- All labels lie on one orbit, including the unused label zero. -/
def Around (π : Order k) := ∀ i, π.SameCycle 0 i

lemma no_fix (hk : 0 < k) {π : Order k} (h : Around π) (i : Labels k) : π i ≠ i := by
  intro hf
  have hall (j : Labels k) : i = j := ((h i).symm.trans (h j)).eq_of_left hf
  let j : Fin k := ⟨0,hk⟩
  exact j.succ_ne_zero ((hall _).symm.trans (hall 0))

lemma full (hk : 0 < k) {π : Order k} (h : Around π) :
    π.IsCycle ∧ π.support = univ := by
  refine ⟨⟨0,no_fix hk h 0,fun i _ => h i⟩,?_⟩
  apply Finset.ext
  intro i
  simp only [mem_support,mem_univ,iff_true]
  exact no_fix hk h i

theorem around_iff (hk : 0 < k) (π : Order k) :
    Around π ↔ π.cycleType = {k+1} := by
  constructor
  · intro h
    obtain ⟨hc,hs⟩ := full hk h
    rw [hc.cycleType,hs,card_univ,Fintype.card_fin]
  intro h
  have hc : π.IsCycle := card_cycleType_eq_one.mp (by rw [h]; simp)
  have hs : π.support = univ := by
    apply Finset.eq_univ_of_card
    rw [hc.cycleType] at h
    simpa using h
  intro i
  exact hc.sameCycle (mem_support.mp (by rw [hs];simp)) (mem_support.mp (by rw [hs];simp))

theorem full_sign (hk : 0 < k) {π : Order k} (h : Around π) :
    ε π = (-1:ℤ)^k := by
  obtain ⟨hc,hs⟩ := full hk h
  unfold ε
  rw [hc.sign,hs,card_univ,Fintype.card_fin,Units.val_neg,Units.val_pow_eq_pow_val,
    Units.val_neg,Units.val_one,pow_succ]
  ring

theorem cycle_sum (hk : 0 < k) :
    (∑ π : Order k, ε π * (if Around π then (1:ℤ) else 0)) =
      (-1:ℤ)^k * k.factorial := by
  have h : ∀ π : Order k, ε π * (if Around π then (1:ℤ) else 0) =
      (if π.cycleType = {k+1} then (-1:ℤ)^k else 0) := by
    intro π
    by_cases he : Around π
    · simp [he,(around_iff hk π).mp he,full_sign hk he]
    · simp [he,mt (around_iff hk π).mpr he]
  simp_rw [h]
  rw [← Finset.sum_filter,Finset.sum_const,
    Equiv.Perm.card_of_cycleType_singleton (by omega : 2 ≤ k+1) (by simp [Labels])]
  simp [Labels,mul_comm]

theorem shifted_sum (hk : 0 < k) (τ : Order k) :
    (∑ π : Order k, ε π * (if Around (π⁻¹*τ) then (1:ℤ) else 0)) =
      ε τ * ((-1:ℤ)^k * k.factorial) := by
  let e : Order k ≃ Order k := (Equiv.inv _).trans (Equiv.mulLeft τ)
  rw [← Equiv.sum_comp e, ← cycle_sum hk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  change ε (τ * ρ⁻¹) * (if Around ((τ * ρ⁻¹)⁻¹ * τ) then (1:ℤ) else 0) = _
  simp only [eps_comp,eps_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

/-- An injection of k labels into k+1 extends uniquely after choosing slot zero. -/
theorem completion {t : Fin k → Labels k} (ht : Function.Injective t) :
    ∃ τ : Order k, ∀ i : Fin k, τ i.succ = t i := by
  obtain ⟨z,hz⟩ := (show ∃ z, ∀ i, t i ≠ z by
    by_contra! he
    have hle := Fintype.card_le_of_surjective t he
    simp [Labels] at hle)
  let τ : Labels k → Labels k := Fin.cases z t
  have hinj : Function.Injective τ := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [τ,ht.eq_iff,hz,Ne.symm (hz _)]
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),fun i => by
    change τ i.succ = t i; simp [τ]⟩

theorem unique_completion {π τ : Order k} (h : ∀ i : Fin k, π i.succ = τ i.succ) : π=τ := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases with
  | zero =>
    obtain ⟨i,hi⟩ := τ.surjective (π 0)
    cases i using Fin.cases with
    | zero => exact hi.symm
    | succ i => exact (i.succ_ne_zero (π.injective ((h i).trans hi))).elim
  | succ i => exact h i

#print axioms shifted_sum
#print axioms completion
end OMA.S_half_connected_spanning_subgraphs.Matching
