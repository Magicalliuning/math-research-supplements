import PatternSplit
import ArrayEquivalence

/-! Relabeling transfers the common and private neighbor constraints
to the same arrays that attain the signed equation. -/
namespace OMA.S_half_connected_spanning_subgraphs.Pattern
open SimpleGraph Finset Cuts Decompose Stars Arrays Bags
open scoped Classical
variable {n N k : ℕ} {G : SimpleGraph (Fin N)} {I : Finset (Fin N)}

def TogetherSet (T : Fans n k) := univ.filter (fun x => ∀ i, x ∈ T i)
def sharedSet (T : Fans n k) (i : Fin k) :=
  (T i).filter (fun x => ∃ j, i≠j ∧ x ∈ T j)

def Exact (E : Pairs n) (T : Fans n k) :=
  loopless E ∧ 2*test E (freq T)=(n.factorial:ℤ)*2^(E.card + edges (freq T))

theorem array_data (hg : IsHalfConnected G) (hi : I.card=k) (hI : Stable G I) (hkn : k<N) :
    ∃ (E : Pairs (N-k)) (T : Fans (N-k) k) (f : Fin k ↪ Fin N),
      Exact E T ∧ (∀ i, f i ∈ I) ∧ (∀ i, (T i).card=G.degree (f i)) ∧
      (common (Nbr G) I).card ≤ (TogetherSet T).card ∧
      ∀ i, (sharedSet T i).card ≤ (Shared (Nbr G) I (f i)).card := by
  obtain ⟨e,he⟩ := order_set I hi
  let F := G.comap e
  let H := core F
  let T := rows F
  let E := H.edgeSet.toFinset
  let f := (tip (N-k) k).trans e.toEmbedding
  let a := (old (N-k) k).trans e.toEmbedding
  have ht : ∀ i j, ¬ F.Adj (tip (N-k) k i) (tip (N-k) k j) :=
    fun i j => hI _ (he i) _ (he j)
  have hw : Stars.attach H T=F := reconstruct F ht
  have ha (x : Fin (N-k)) (i : Fin k) : x ∈ T i ↔ a x ∈ Nbr G (f i) := by
    rw [Nbr,mem_neighborFinset]
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨E,T,f,?_,he,?_,?_,?_⟩
  · have hh : IsHalfConnected (Stars.attach H T) := hw.symm ▸ (relabel_half G e).mpr hg
    have hl : H.edgeSet=(E : Set (Sym2 (Fin (N-k)))) := (Set.coe_toFinset _).symm
    refine ⟨fun _ h => H.not_isDiag_of_mem_edgeSet (Set.mem_toFinset.mp h),?_⟩
    have hx : 2*(connectingCount (Stars.attach H T):ℤ) =
        2^(Stars.attach H T).edgeSet.ncard := by unfold IsHalfConnected at hh;exact_mod_cast hh
    rw [size_value,hl,Set.ncard_coe_finset] at hx
    rw [test_eq H E hl,← count_value ⟨0,by omega⟩,mul_left_comm,hx]
  · intro i
    rw [← degree_tip H T i,hw]
    exact relabel_degree G e _
  · have hs : common (Nbr G) I ⊆ (TogetherSet T).image a := by
      intro y hy
      have hm := (mem_filter.mp hy).2
      obtain ⟨v,rfl⟩ := e.surjective y
      obtain ⟨x|j,rfl⟩ := (finSumFinEquiv (m:=N-k) (n:=k)).surjective v
      · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun i => (ha x i).mpr (hm _ (he i))⟩,rfl⟩
      have hh : G.Adj (f j) (f j) := (mem_neighborFinset G _ _).mp (hm _ (he j))
      exact (hh.ne rfl).elim
    exact (card_le_card hs).trans card_image_le
  intro i
  have hs : (sharedSet T i).image a ⊆ Shared (Nbr G) I (f i) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,j,hj,hj'⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨f j,mem_erase.mpr ⟨f.injective.ne hj.symm,he j⟩,
      mem_inter.mpr ⟨(ha _ _).mp hi,(ha _ _).mp hj'⟩⟩
  exact (card_image_of_injective _ a.injective).symm.le.trans (card_le_card hs)

theorem realize_exact {E : Pairs n} {T : Fans n k} (hn : 0<n) (h : Exact E T) :
    ∃ H : SimpleGraph (Fin (n+k)), IsHalfConnected H := by
  obtain ⟨G,he,ht⟩ := factory ⟨0,hn⟩ E h.1 _ (count_freq T)
  have hc := h.2
  rw [← ht,← he,mul_left_comm] at hc
  have hn' : (n.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact ⟨G,by unfold IsHalfConnected; exact_mod_cast mul_left_cancel₀ hn' hc⟩

#print axioms array_data
#print axioms realize_exact
end OMA.S_half_connected_spanning_subgraphs.Pattern
