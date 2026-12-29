import Retain

/-! Reinserting a vertex which joins two old components costs one
candidate and reduces the needed number of representatives by one. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {A R U : Finset (Fin n)}

lemma restore_split (hs : Stable G A) {x y z : Fin n} (hx : x∈A)
    (ey : G.Adj x y) (ez : G.Adj x z) (hn : ¬(rest G R).Reachable y z)
    (hu : Spread G A (R.erase x) U) (hR : R ⊆ A) :
    ∃ V, Spread G A R V ∧ V.card=U.card+1 := by
  have h : Spread G A R U :=
    ⟨hu.1,fun i hi j hj he => hu.2 i hi j hj (he.mono (rest_anti G (erase_subset _ _)))⟩
  have hy := avoid hs hx ey
  have hz := avoid hs hx ez
  have path : (rest G (R.erase x)).Reachable y z := by
    have h1 : (rest G (R.erase x)).Adj x y :=
      ⟨ey,notMem_erase _ _,fun hh => hy (hR (mem_erase.mp hh).2)⟩
    have h2 : (rest G (R.erase x)).Adj x z :=
      ⟨ez,notMem_erase _ _,fun hh => hz (hR (mem_erase.mp hh).2)⟩
    exact h1.symm.reachable.trans h2.reachable
  by_cases h1 : ∀ i ∈ U, ¬(rest G R).Reachable y i
  · exact ⟨_,add_rep h hy h1⟩
  push Not at h1
  obtain ⟨i,hi,he⟩ := h1
  have h2 : ∀ j ∈ U, ¬(rest G R).Reachable z j := by
    intro j hj hh
    have ha := rest_anti G (erase_subset x R)
    have hij := hu.2 i hi j hj ((he.symm.mono ha).trans (path.trans (hh.mono ha)))
    subst j
    exact hn (he.trans hh.symm)
  exact ⟨_,add_rep h hz h2⟩

theorem representatives (hg : G.Connected) (hcap : Cap G r) (hs : Stable G A)
    (ha : ∃ x, x ∉ A) (R : Finset (Fin n)) (hR : R ⊆ A) :
    ∃ U, Spread G A R U ∧ R.card+1 ≤ r+U.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    have h := restricted hs hR
    by_cases hj : Joined G R
    · obtain ⟨x,hx⟩ := ha
      refine ⟨{x},⟨?_,?_⟩,?_⟩
      · simpa using hx
      · simp
      rw [card_singleton]
      exact Nat.succ_le_succ (hcap _ h hj)
    have hn := mt (recover hg) hj
    push Not at hn
    obtain ⟨x,hx,y,z,ey,ez,hno⟩ := hn
    obtain ⟨U,hu,hc⟩ := ih _ (erase_ssubset hx) ((erase_subset _ _).trans hR)
    obtain ⟨V,hv,hh⟩ := restore_split hs (hR hx) ey ez hno hu hR
    have := card_erase_add_one hx
    exact ⟨V,hv,by omega⟩

def touches (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x y : Fin n) :=
  ∃ v ∉ A, (rest G A).Reachable y v ∧ G.Adj x v

noncomputable def contacts (G : SimpleGraph (Fin n)) (A U : Finset (Fin n)) (x : Fin n) :=
  U.filter (touches G A x)

lemma reached_after {x y : Fin n} (ht : touches G A x y) :
    (rest G (A.erase x)).Reachable x y := by
  obtain ⟨v,hv,hy,e⟩ := ht
  have h : (rest G (A.erase x)).Adj x v :=
    ⟨e,notMem_erase _ _,fun he => hv (mem_erase.mp he).2⟩
  exact h.reachable.trans (hy.symm.mono (rest_anti G (erase_subset _ _)))

#print axioms restore_split
#print axioms representatives
end OMA.S_half_connected_spanning_subgraphs.Retain
