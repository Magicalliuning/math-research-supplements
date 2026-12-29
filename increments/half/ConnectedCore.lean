import DeletionBound
import BagEquivalence

/-! Demand a connected core in the signed neighborhood equation, with
no change to the desired conclusion and no restriction on degree floors. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts Decompose Stars Bags
open scoped Classical
variable {n N k : ℕ} {G : SimpleGraph (Fin N)} {I : Finset (Fin N)}

lemma old_reaches (e : Fin (n+k) ≃ Fin N) (hi : I.card=k)
    (he : ∀ i, e (tip n k i) ∈ I) (hj : Joined G I)
    (x y : Fin n) : (Decompose.core (G.comap e)).Reachable x y := by
  let v := fun i => e (old n k i)
  let w := fun i => e (tip n k i)
  have hv : Function.Injective v := e.injective.comp (old n k).injective
  have hw : Function.Injective w := e.injective.comp (tip n k).injective
  have hI : univ.image w=I := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact he j
    rw [card_image_of_injective _ hw,card_univ,Fintype.card_fin,hi]
  have hout (i) : v i ∉ I := by
    rw [← hI]
    rintro hh
    obtain ⟨j,_,heq⟩ := mem_image.mp hh
    exact apart i j (e.injective heq.symm)
  have hex (i) (h : i∉I) : ∃ j, v j=i := by
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨i|j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective u
    · exact ⟨i,rfl⟩
    exact (h (he j)).elim
  let H := Decompose.core (G.comap e)
  let P := fun z => ∃ i, v i=z ∧ H.Reachable x i
  have step (i j) (a : (rest G I).Adj i j) : P i → P j := by
    rintro ⟨u,rfl,h⟩
    obtain ⟨w,rfl⟩ := hex j a.2.2
    exact ⟨w,rfl,h.trans (Adj.reachable (show H.Adj u w from a.1))⟩
  have hp := stable_reach (rest G I) P (fun i j a => ⟨step i j a,step j i a.symm⟩)
    (hj _ (hout x) _ (hout y))
  obtain ⟨i,heq,h⟩ := hp.mp ⟨x,rfl,Reachable.refl _⟩
  exact hv heq ▸ h

theorem many_safe (h : {n : ℕ | ∃ H : SimpleGraph (Fin n), IsHalfConnected H}.Infinite)
    (k d : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (I : Finset (Fin N)), k < N ∧ I.card=k ∧
      IsHalfConnected G ∧ Stable G I ∧ Joined G I ∧ ∀ x ∈ I, d < G.degree x := by
  obtain ⟨N,G,J,hg,hj,hconn,hl⟩ := unbounded_deletions.mp h (k+2*2^d+1)
  have hn := card_le_univ J
  rw [Fintype.card_fin] at hn
  have hm := few_low (by omega) hg hj d
  have hp := card_filter_add_card_filter_not (s:=J) (fun x => G.degree x ≤ d)
  obtain ⟨U,hu,hk⟩ := exists_subset_card_eq
    (show k ≤ (J.filter (fun x => ¬G.degree x ≤ d)).card by omega)
  have hh : U ⊆ J := hu.trans (filter_subset _ _)
  exact ⟨N,G,U,by omega,hk,hg,restricted hj hh,
    joined_down (connected_of_half hg) hj hconn hh,
    fun x hx => lt_of_not_ge (mem_filter.mp (hu hx)).2⟩

theorem connected_rows (h : {n : ℕ | ∃ H : SimpleGraph (Fin n), IsHalfConnected H}.Infinite)
    (k d : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Fans n k),
      H.Connected ∧ (∀ i, d < (S i).card) ∧ IsHalfConnected (Stars.attach H S) := by
  obtain ⟨N,G,I,hn,hi,hg,hs,hj,hd⟩ := many_safe h k d
  obtain ⟨e,he⟩ := order_set I hi
  let F := G.comap e
  have hh : ∀ i j, ¬ F.Adj (tip (N-k) k i) (tip (N-k) k j) :=
    fun i j => hs _ (he i) _ (he j)
  refine ⟨N-k,Decompose.core F,rows F,?_,?_,?_⟩
  · exact (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨0,by omega⟩,fun y => old_reaches e hi he hj _ y⟩
  · intro i
    rw [← degree_tip (Decompose.core F) (rows F) i,reconstruct F hh]
    exact (hd _ (he i)).trans_eq (relabel_degree G e _).symm
  rw [reconstruct F hh]
  exact (relabel_half G e).mpr hg

theorem connected_iff :
    {N : ℕ | ∃ H : SimpleGraph (Fin N), IsHalfConnected H}.Infinite ↔
    ∀ k d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u : Bag n),
      G.Connected ∧ count u=k ∧ (∀ S, u S ≠ 0 → d < S.card) ∧
      2 * score G u = (2:ℤ)^(G.edgeSet.ncard + edges u) := by
  constructor
  · intro h k d
    obtain ⟨n,G,T,hc,hd,hg⟩ := connected_rows h k d
    obtain ⟨o⟩ := hc.nonempty
    refine ⟨n,G,freq T,hc,count_freq T,
      (allowed_freq T (fun S => d < S.card)).mpr hd,?_⟩
    rw [← count_value o,← size_value G T]
    unfold IsHalfConnected at hg
    exact_mod_cast hg
  intro h
  apply Bags.unbounded_iff.mpr
  intro k d
  obtain ⟨n,G,u,hc,hu,hd,he⟩ := h k d
  obtain ⟨o⟩ := hc.nonempty
  exact ⟨n,G,u,lt_of_le_of_lt (Nat.zero_le o.val) o.isLt,hu,hd,he⟩

#check connected_iff
#print axioms old_reaches
#print axioms many_safe
#print axioms connected_rows
#print axioms connected_iff
end OMA.S_half_connected_spanning_subgraphs.Retain
