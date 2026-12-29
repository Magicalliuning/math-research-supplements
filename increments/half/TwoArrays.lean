import PatternArray

/-! Exact integer witnesses of unbounded order may be sought in two
classes. The overlap control is relative to the sizes of the rows. -/
namespace OMA.S_half_connected_spanning_subgraphs.Pattern
open SimpleGraph Finset Cuts Decompose Stars Arrays Bags
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}

lemma complement_pos (hg : IsHalfConnected G) (hi : Stable G I) : I.card<n := by
  by_contra! hn
  have hh : I=univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin];exact hn)
  subst I
  have he : G=⊥ := bot_unique (fun _ _ h => (hi _ (mem_univ _) _ (mem_univ _) h).elim)
  unfold IsHalfConnected at hg
  rw [he,edgeSet_bot,Set.ncard_empty,pow_zero] at hg
  omega

def CommonArrays : Prop :=
  ∃ C : ℕ, 1<C ∧ ∀ p q : ℕ, ∃ (n k : ℕ) (E : Pairs n) (T : Fans n k),
    0<n ∧ Exact E T ∧ p+1 ≤ k ∧ q < (TogetherSet T).card ∧
      ∃ i, (T i).card < C^(p+1)*(TogetherSet T).card

def SeparateArrays : Prop :=
  ∀ k d t : ℕ, ∃ (n : ℕ) (E : Pairs n) (T : Fans n k), 0<n ∧ Exact E T ∧
    ∀ i, d < (T i).card ∧ t*(sharedSet T i).card ≤ (T i).card

theorem common_arrays (h : CommonFamily) : CommonArrays := by
  obtain ⟨C,hc,ht⟩ := h
  refine ⟨C,hc,?_⟩
  intro p q
  obtain ⟨n,G,I,hg,hi,hp,hq,x,hx,hd⟩ := ht p q
  have hm := complement_pos hg hi
  obtain ⟨E,T,f,he,hf,hs,hh,_⟩ := array_data hg (rfl : I.card=I.card) hi hm
  have hu : univ.image f=I := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hf i
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
  obtain ⟨i,_,hi'⟩ := mem_image.mp (show x ∈ univ.image f from hu.symm ▸ hx)
  refine ⟨n-I.card,I.card,E,T,by omega,he,hp,hq.trans_le hh,i,?_⟩
  rw [hs,hi']
  exact hd.trans_le (Nat.mul_le_mul_left _ hh)

theorem separate_arrays (h : SeparateFamily) : SeparateArrays := by
  intro k d t
  obtain ⟨n,G,I,hg,hi,hk,hd,ht⟩ := h k d t
  have hm := complement_pos hg hi
  obtain ⟨E,T,f,he,hf,hs,_,hh⟩ := array_data hg hk hi (by omega)
  refine ⟨n-k,E,T,by omega,he,?_⟩
  intro i
  rw [hs]
  refine ⟨hd _ (hf i),(Nat.mul_le_mul_left _ (hh i)).trans ?_⟩
  simpa only [Nbr,card_neighborFinset_eq_degree] using ht _ (hf i)

theorem arrays_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
      CommonArrays ∨ SeparateArrays := by
  constructor
  · exact fun h => (alternatives.mp h).imp common_arrays separate_arrays
  intro h hf
  obtain ⟨r,hr⟩ := hf.bddAbove
  have impossible {n k : ℕ} (hn : 0<n) (hk : r ≤ k) (E : Pairs n) (T : Fans n k)
      (he : Exact E T) : False := by
    obtain ⟨H,hH⟩ := realize_exact hn he
    have h1 := hr (show n+k ∈ {m : ℕ | ∃ J : SimpleGraph (Fin m), IsHalfConnected J}
      from ⟨H,hH⟩)
    omega
  rcases h with h|h
  · obtain ⟨C,_,hp⟩ := h
    obtain ⟨n,k,E,T,hn,he,hk,_⟩ := hp r 0
    exact impossible hn (by omega) E T he
  obtain ⟨n,E,T,hn,he,_⟩ := h r 1 1
  exact impossible hn le_rfl E T he

#check arrays_iff
#print axioms complement_pos
#print axioms common_arrays
#print axioms separate_arrays
#print axioms arrays_iff
end OMA.S_half_connected_spanning_subgraphs.Pattern
