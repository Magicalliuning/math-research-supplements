import CommonSets

/-! Greedily select a prescribed number of almost disjoint rows by
starting at minimum row size. -/
namespace OMA.S_half_connected_spanning_subgraphs.Pattern
open Finset
open scoped Classical
variable {n p q L k t : ℕ} {I : Finset (Fin n)} {S : Fin n → Finset (Fin n)}

def SmallPairs (S : Fin n → Finset (Fin n)) (J : Finset (Fin n)) (L : ℕ) :=
  ∀ x ∈ J, ∀ y ∈ J, x≠y → L*(S x ∩ S y).card ≤ (S x).card

def Shared (S : Fin n → Finset (Fin n)) (J : Finset (Fin n)) (x : Fin n) :=
  (J.erase x).biUnion (fun y => S x ∩ S y)

def Separate (S : Fin n → Finset (Fin n)) (J : Finset (Fin n)) (t : ℕ) :=
  ∀ x ∈ J, t*(Shared S J x).card ≤ (S x).card

theorem choose_rows (h : Light S I p) (hi : ∀ x ∈ I, 0 < (S x).card)
    (L k : ℕ) (U : Finset (Fin n)) (hu : U ⊆ I) (hk : (L*(p+1)+1)*k ≤ U.card) :
    ∃ J ⊆ U, J.card=k ∧ SmallPairs S J L := by
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [SmallPairs]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    obtain ⟨x,hx,hmin⟩ := exists_min_image U (fun x => (S x).card) (card_pos.mp (by omega))
    let F := insert x (heavy S I L x)
    have hf : F.card ≤ L*(p+1)+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (heavy_bound h x (hu hx) (hi _ (hu hx)) L))
    have hlarge : (L*(p+1)+1)*k ≤ (U \ F).card := by
      have h0 := card_le_card_sdiff_add_card (s:=U) (t:=F)
      omega
    obtain ⟨J,hJ,hc,hp⟩ := ih (U \ F) (sdiff_subset.trans hu) hlarge
    have hnot : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 (mem_insert_self _ _)
    have hsmall (y) (hy : y ∈ J) : L*(S x ∩ S y).card ≤ (S x).card := by
      have hy' := mem_sdiff.mp (hJ hy)
      by_contra! he
      exact hy'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hu hy'.1,he⟩))
    refine ⟨insert x J,insert_subset hx (hJ.trans sdiff_subset),
      by rw [card_insert_of_notMem hnot,hc],?_⟩
    intro i hi' j hj' hne
    rcases mem_insert.mp hi' with he|hi'' <;> rcases mem_insert.mp hj' with hh|hj''
    · exact (hne (he.trans hh.symm)).elim
    · subst i
      exact hsmall j hj''
    · subst j
      rw [inter_comm]
      exact (hsmall i hi'').trans (hmin i (mem_sdiff.mp (hJ hi'')).1)
    exact hp i hi'' j hj'' hne

lemma share_bound {J : Finset (Fin n)} (hc : J.card=k) (h : SmallPairs S J (k*t)) :
    Separate S J t := by
  intro x hx
  have ht : 0<k := hc ▸ card_pos.mpr ⟨x,hx⟩
  let g := fun y => (S x ∩ S y).card
  have hq : ∑ y ∈ J.erase x, (k*t)*g y ≤ (J.erase x).card*(S x).card :=
    sum_le_card_nsmul _ _ _ (fun y hy => h x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  rw [← mul_sum] at hq
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_left _ card_biUnion_le).trans
    (hq.trans (Nat.mul_le_mul_right _ (card_erase_le.trans_eq hc)))

theorem sparse_selection (h : Light S I p)
    (hi : ∀ x ∈ I, 0 < (S x).card)
    (t k : ℕ) (hk : (k*t*(p+1)+1)*k ≤ I.card) :
    ∃ J ⊆ I, J.card=k ∧ Separate S J t := by
  obtain ⟨J,hj,hc,hp⟩ := choose_rows h hi (k*t) k I (Subset.refl _) hk
  exact ⟨J,hj,hc,share_bound hc hp⟩

#print axioms choose_rows
#print axioms share_bound
#print axioms sparse_selection
end OMA.S_half_connected_spanning_subgraphs.Pattern
