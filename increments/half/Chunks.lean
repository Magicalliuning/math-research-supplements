import LowProbability
import LocalCuts

/-! Maximal packings of disjoint independent k-sets. The uncovered
high-degree vertices have independence number below k. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open Finset SimpleGraph Cuts Retain Decompose FairStates
open scoped Classical
variable {n d k L r : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {B : Family n}

def pile (B : Family n) : Finset (Fin n) := B.biUnion id

def Good (G : SimpleGraph (Fin n)) (d k : ℕ) (J : Finset (Fin n)) :=
  Stable G J ∧ J.card=k ∧ ∀ v∈J, d < G.degree v

structure Packed (G : SimpleGraph (Fin n)) (d k : ℕ) (B : Family n) : Prop where
  dis : (B : Set (Finset (Fin n))).PairwiseDisjoint id
  good : ∀ J∈B, Good G d k J

lemma pile_big (h : Packed G d k B) : (pile B).card=B.card*k := by
  unfold pile
  rw [card_biUnion h.dis,sum_congr rfl (show ∀ J ∈ B, (id J).card=k from
    fun J hJ => (h.good J hJ).2.1),sum_const,smul_eq_mul]

lemma belongs (J : Finset (Fin n)) (hJ : J∈B) : J ⊆ pile B :=
  subset_biUnion_of_mem id hJ

lemma limit_union (hu : LocalBound G (univ \ pile B) r) :
    Limit G (B.card*k+r) ∨ (pile B).card ≠ B.card*k := by
  by_cases h : (pile B).card = B.card*k
  · left
    intro I hi
    have hs : I \ pile B ⊆ univ \ pile B := by
      intro x hx;exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have h1 := hu _ hs (restricted hi sdiff_subset)
    have h2 := card_le_card_sdiff_add_card (s:=I) (t:=pile B)
    omega
  exact .inr h

lemma max_packing (G : SimpleGraph (Fin n)) (hk : 0<k) (d : ℕ) :
    ∃ B : Family n, Packed G d k B ∧
      ∀ J, Good G d k J → ¬J ⊆ univ \ pile B := by
  let A := (univ : Finset (Family n)).filter (Packed G d k)
  have h0 : (∅ : Family n) ∈ A := mem_filter.mpr ⟨mem_univ _,⟨by simp,by simp⟩⟩
  obtain ⟨B,hB,hm⟩ := exists_max_image A Finset.card ⟨_,h0⟩
  have hp := (mem_filter.mp hB).2
  refine ⟨B,hp,?_⟩
  intro J hj he
  have hdis (T) (ht : T∈B) : Disjoint J T :=
    Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (he hx)).2 (belongs _ ht hx')
  have hn : J∉B := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by rwa [hj.2.1])
    exact fun h => Finset.disjoint_left.mp (hdis J h) hx hx
  have h1 : Packed G d k (insert J B) := by
    constructor
    · intro i hi j h' hne
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp h' with h'|h'
      · exact (hne (hi.trans h'.symm)).elim
      · subst i;exact hdis _ h'
      · subst j;exact (hdis _ hi).symm
      exact hp.dis hi h' hne
    intro T hT
    rcases mem_insert.mp hT with ht|ht
    · exact ht.symm ▸ hj
    exact hp.good _ ht
  have h2 := hm _ (mem_filter.mpr ⟨mem_univ _,h1⟩)
  rw [card_insert_of_notMem hn] at h2
  omega

theorem remainder (hn : 2≤n) (hg : IsHalfConnected G) (hk : 0<k) (d : ℕ) :
    ∃ B : Family n, Packed G d k B ∧
      LocalBound G (univ \ pile B) (k + 2*2^d) := by
  obtain ⟨B,hB,hm⟩ := max_packing G hk d
  refine ⟨B,hB,?_⟩
  intro J hj hs
  have hl := few_low hn hg hs d
  have ht := card_filter_add_card_filter_not (s:=J) (fun i => G.degree i ≤ d)
  by_contra! hh
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq
    (show k ≤ (J.filter (fun i => ¬G.degree i ≤ d)).card by omega)
  have hsub := hi.trans (filter_subset _ _)
  exact hm I ⟨restricted hs hsub,hc,fun v hv => lt_of_not_ge (mem_filter.mp (hi hv)).2⟩
    (hsub.trans hj)

#print axioms pile_big
#print axioms max_packing
#print axioms remainder
end OMA.S_half_connected_spanning_subgraphs.Dom
