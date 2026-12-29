import MatchCancel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A signed identity for actual connected counts under matching additions
of arbitrary width. The sum over all orders is essential. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)} {A : Labels k → Fin n} {B : Fin k → Fin n}

noncomputable def alt (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n) :=
  ∑ π : Order k, ε π * (connectingCount (close H A B π) : ℤ)

noncomputable def weight (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n)
    (τ : Order k) : ℕ := {G | G ≤ H ∧ Layout G A B τ}.ncard

noncomputable def index (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n) :=
  ∑ τ : Order k, ε τ * (weight H A B τ : ℤ)

lemma omit_edge (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n)
    {S : Finset (Fin k)} (h : S ≠ univ) :
    (∑ π : Order k, ε π * (ways H (fun F => (F ⊔ links (headRow A π) B S).Connected) : ℤ)) = 0 := by
  obtain ⟨i,hi⟩ := (show ∃ i, i ∉ S by
    by_contra! hn
    exact h (Finset.eq_univ_of_forall hn))
  apply right_cancel (fun π => (ways H (fun F => (F ⊔ links (headRow A π) B S).Connected) : ℤ))
    i.succ_ne_zero
  intro π
  have hs : links (headRow A (π * swap i.succ 0)) B S = links (headRow A π) B S := by
    have he (j : Fin k) (hj : j ∈ S) :
        headRow A (π * swap i.succ 0) j = headRow A π j := by
      have hne : j ≠ i := by rintro rfl; contradiction
      unfold headRow
      rw [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne)
        j.succ_ne_zero]
    unfold links
    apply congrArg (SimpleGraph.fromRel (V:=Fin n))
    funext x y
    apply propext
    exact exists_congr fun j => and_congr_right fun hj => by rw [he j hj]
  rw [hs]

lemma all_present (h : Ports H A B) :
    alt H A B = ∑ G ∈ (Set.toFinset {F | F ≤ H}), total G A B := by
  let U := (univ : Finset (Fin k))
  let f (π : Order k) (S : Finset (Fin k)) :=
    (ways H (fun F => (F ⊔ links (headRow A π) B S).Connected) : ℤ)
  have hπ (π : Order k) : (connectingCount (close H A B π) : ℤ) = ∑ S ∈ U.powerset, f π S := by
    have he := bundle_count (fresh_ports h π) U (fun G => G.Connected)
    unfold f
    rw [← Nat.cast_sum,← he]
    rfl
  unfold alt
  simp_rw [hπ,mul_sum]
  rw [sum_comm]
  rw [Finset.sum_eq_single U]
  · unfold total
    rw [sum_comm]
    apply sum_congr rfl
    intro π _
    unfold f
    rw [count_as_sum,mul_sum]
    rfl
  · exact fun S _ hS => omit_edge H A B hS
  · exact fun hno => (hno (mem_powerset.mpr (Finset.Subset.refl _))).elim

theorem contribution (hk : 0 < k) (ha : ∀ i j, A i ≠ B j) (G : SimpleGraph (Fin n)) :
    total G A B = (∑ τ : Order k, ε τ * (if Layout G A B τ then (1:ℤ) else 0)) *
      ((-1:ℤ)^k * k.factorial) := by
  by_cases hh : ∃ τ, Layout G A B τ
  · obtain ⟨τ,ht⟩ := hh
    rw [sum_eq_single τ]
    · rw [if_pos ht,mul_one,← shifted_sum hk]
      unfold total test
      simp only [cycle_test ht ha]
    · intro ρ _ hρ
      rw [if_neg (fun h => hρ (Layout.unique h ht)),mul_zero]
    · simp
  have hz : total G A B = 0 := by
    by_contra hn
    exact hh (nonzero_layout ha hn)
  have hn (τ : Order k) : ¬ Layout G A B τ := fun h => hh ⟨τ,h⟩
  simp [hz,hn]

theorem alternating_formula (hk : 0 < k) (h : Ports H A B) :
    alt H A B = index H A B * ((-1:ℤ)^k * k.factorial) := by
  rw [all_present h]
  simp_rw [contribution hk h.apart]
  rw [← sum_mul,sum_comm]
  apply congrArg (· * ((-1:ℤ)^k * k.factorial))
  unfold index
  apply sum_congr rfl
  intro τ _
  rw [← mul_sum,Finset.sum_boole]
  unfold weight
  rw [Set.ncard_eq_toFinset_card']
  have he : ((Set.toFinset {F | F ≤ H}).filter fun G => Layout G A B τ) =
      Set.toFinset {G | G ≤ H ∧ Layout G A B τ} := by
    ext G
    simp only [mem_filter,Set.mem_toFinset,Set.mem_ofPred_eq]
  rw [he]

#print axioms all_present
#print axioms alternating_formula
end OMA.S_half_connected_spanning_subgraphs.Matching
