import Prune
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Adding a finite family of new simple edges. State sums use exactly
one free input bit per new unordered edge. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bundle
open SimpleGraph Join Finset
open scoped Classical
variable {n : ℕ} {ι : Type} {H : SimpleGraph (Fin n)}
variable {u v : ι → Fin n}

def links (u v : ι → Fin n) (S : Finset ι) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ i ∈ S, x = u i ∧ y = v i

structure Fresh (H : SimpleGraph (Fin n)) (u v : ι → Fin n) : Prop where
  distinct : ∀ i, u i ≠ v i
  separate : ∀ i j, u i = u j → v i = v j → i = j
  noFlip : ∀ i j, u i = v j → v i ≠ u j
  absent : ∀ i, ¬H.Adj (u i) (v i)

lemma at_link {x y : Fin n} {S : Finset ι} (h : (links u v S).Adj x y) :
    ∃ i ∈ S, (x = u i ∧ y = v i) ∨ (y = u i ∧ x = v i) := by
  rcases h.2 with ⟨i,hi,hx,hy⟩|⟨i,hi,hy,hx⟩
  · exact ⟨i,hi,.inl ⟨hx,hy⟩⟩
  · exact ⟨i,hi,.inr ⟨hy,hx⟩⟩

lemma present {S : Finset ι} {i : ι} (h : i ∈ S) (hne : u i ≠ v i) :
    (links u v S).Adj (u i) (v i) := ⟨hne,Or.inl ⟨i,h,rfl,rfl⟩⟩

@[simp] theorem empty_links (u v : ι → Fin n) : links u v ∅ = ⊥ := by
  ext x y
  simp [links]

theorem grow [DecidableEq ι] (u v : ι → Fin n) (i : ι) (S : Finset ι) :
    links u v (insert i S) = links u v S ⊔ link (u i) (v i) := by
  ext x y
  simp only [links,link,fromRel_adj,sup_adj,Finset.exists_mem_insert]
  rw [← and_or_left]
  apply and_congr_right
  intro _
  apply Iff.of_eq
  ac_rfl

theorem fresh_add (h : Fresh H u v) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    ¬(H ⊔ links u v S).Adj (u i) (v i) := by
  rintro (he|he)
  · exact h.absent _ he
  obtain ⟨j,hj,⟨ha,hb⟩|⟨ha,hb⟩⟩ := at_link he
  · exact hi ((h.separate i j ha hb).symm ▸ hj)
  exact h.noFlip i j hb ha

theorem bundle_count (h : Fresh H u v) (S : Finset ι) (P : SimpleGraph (Fin n) → Prop) :
    ways (H ⊔ links u v S) P =
      ∑ J ∈ S.powerset, ways H (fun A => P (A ⊔ links u v J)) := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i S hi ih =>
    rw [grow,← sup_assoc,branch (h.distinct i) (fresh_add h hi),ih,ih,
      Finset.sum_powerset_insert hi,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro J _
    rw [grow]
    simp only [sup_assoc]

theorem bundle_total (h : Fresh H u v) (S : Finset ι) :
    2^(H ⊔ links u v S).edgeSet.ncard = 2^S.card * 2^H.edgeSet.ncard := by
  have he := bundle_count h S (fun _ => True)
  unfold ways at he
  simpa only [and_true,all_count,Finset.sum_const,Finset.card_powerset,smul_eq_mul] using he

theorem count_as_sum (H : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) :
    (ways H P : ℤ) = ∑ G ∈ (Set.toFinset {A | A ≤ H}), if P G then (1:ℤ) else 0 := by
  unfold ways
  rw [Set.ncard_eq_toFinset_card',Finset.sum_boole]
  apply congrArg (fun n : ℕ => (n:ℤ))
  apply congrArg Finset.card
  ext G
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq,Finset.mem_filter]

/-- Reachability after a union can be tested by stable predicates. -/
theorem transfer_conn {G K : SimpleGraph (Fin n)}
    (hc : G.Connected) (he : ∀ i j, G.Adj i j → K.Reachable i j) : K.Connected := by
  rw [connected_iff_exists_forall_reachable] at hc ⊢
  obtain ⟨r,h⟩ := hc
  refine ⟨r,fun i => ?_⟩
  obtain ⟨w⟩ := h i
  clear h
  induction w with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (he _ _ e).trans ih

#print axioms bundle_count
#print axioms bundle_total
end OMA.S_half_connected_spanning_subgraphs.Bundle
