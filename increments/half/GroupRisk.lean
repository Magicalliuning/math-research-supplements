import ConnectDominators
import CellPacking

/-! Count disjoint vertex groups whose simultaneous deletion would
destroy connectivity, charging the cost to crossing failures and low
degrees inside their union. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Retain
open scoped Classical
variable {n L : ℕ} {F : SimpleGraph (Fin n)} {X T R U : Finset (Fin n)}

def emptyCut (Y A : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  ∀ i ∈ A, ∀ j ∈ Y \ A, ¬F.Adj i j

noncomputable def cuts (F : SimpleGraph (Fin n)) (Y : Finset (Fin n)) :=
  Y.powerset.filter (fun A => emptyCut Y A F)

lemma to_cut (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) :
    cell F X v ∈ cuts F (univ \ X) := by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_,?_⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,(cell_iff.mp hi).1⟩
  intro i hi j hj e
  exact (mem_sdiff.mp hj).2
    (neighboring hi (mem_sdiff.mp (mem_sdiff.mp hj).1).2 e)

lemma reps_cost (hu : Spread F R R U) (hr : R ⊆ X) :
    U.card ≤ (X \ R).card + (cuts F (univ \ X)).card := by
  have h0 : U ⊆ (X \ R) ∪ (U \ X) := by
    intro i hi
    by_cases h : i∈X
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,hu.1 _ hi⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi,h⟩))
  have h1 : (U \ X).card ≤ (cuts F (univ \ X)).card := by
    apply card_le_card_of_injOn (cell F X)
    · exact fun i _ => to_cut F X i
    intro i hi j hj e
    have h2 : i ∈ cell F X j := by rw [← e];exact center F (mem_sdiff.mp hi).2
    exact hu.2 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      ((cell_iff.mp h2).2.symm.mono (rest_anti F hr))
  exact (card_le_card h0).trans ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))

lemma survives (hj : Joined F T) (hd : Dominates F T) (hr : R ⊆ T) : Joined F R := by
  obtain ⟨p,hp⟩ := project hd
  intro i hi j hh
  have hm := hj _ (hp.image i) _ (hp.image j)
  exact (project_path hp hr hi).trans
    ((hm.mono (rest_anti F hr)).trans (project_path hp hr hh).symm)

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def risk (J : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  F.Connected ∧ ¬ Joined F J

lemma failed_groups {B : Family n} (hd : (B : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hx : ∀ J ∈ B, J ⊆ X) (hj : Joined F T) (ht : Dominates F T) :
    (B.filter (fun J => risk J F)).card ≤ (X \ T).card := by
  let W := B.filter (fun J => risk J F)
  let f := fun J : Finset (Fin n) => J \ T
  have h1 : W.card ≤ ∑ J ∈ W, (f J).card := by
    rw [← Nat.mul_one W.card]
    refine card_nsmul_le_sum W (fun J => (f J).card) (1:ℕ) ?_
    intro J hJ
    have hn : ¬ J ⊆ T := fun e => (mem_filter.mp hJ).2.2 (survives hj ht e)
    obtain ⟨v,hv,he⟩ := not_subset.mp hn
    exact card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hv,he⟩⟩
  have hh : (W : Set (Finset (Fin n))).PairwiseDisjoint f := by
    intro i hi j h' ne
    exact (hd (mem_filter.mp hi).1 (mem_filter.mp h').1 ne).mono sdiff_subset sdiff_subset
  rw [← card_biUnion hh] at h1
  apply h1.trans
  apply card_le_card
  intro x he
  obtain ⟨J,hJ,hw⟩ := mem_biUnion.mp he
  exact mem_sdiff.mpr ⟨hx _ (mem_filter.mp hJ).1 (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩

theorem group_cost (F : SimpleGraph (Fin n)) (hL : 0<L)
    {B : Family n} (hd : (B : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hx : ∀ J ∈ B, J ⊆ X) :
    L*(B.filter (fun J => risk J F)).card ≤
      6*X.card + 3*L*(low F X (L*L)).card + 2*L*(cuts F (univ \ X)).card := by
  by_cases hg : F.Connected
  · obtain ⟨R,hr,hd',hh⟩ := dominate F X hL
    obtain ⟨T,ht,hj,U,hu,hc⟩ := Dom.join hg R hd'
    have h1 := failed_groups hd hx hj (dom_sub hd' ht)
    have h2 := reps_cost hu hr
    have e1 := card_sdiff_add_card_eq_card hr
    have e2 := card_sdiff_add_card_eq_card ht
    have e3 := card_sdiff_add_card_eq_card (ht.trans hr)
    have hb : (B.filter (fun J => risk J F)).card ≤
        3*(X \ R).card + 2*(cuts F (univ \ X)).card := by omega
    have hv := Nat.mul_le_mul_left L hb
    rw [mul_add,mul_left_comm L 3,mul_left_comm L 2] at hv
    rw [mul_assoc 3 L,mul_assoc 2 L]
    omega
  simp [risk,hg]

#print axioms reps_cost
#print axioms survives
#print axioms group_cost
end OMA.S_half_connected_spanning_subgraphs.Dom
