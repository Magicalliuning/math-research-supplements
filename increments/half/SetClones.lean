import LinearGap
import AllSlopes
import JoinPrice
import ReserveEdges

/-! Count the vertices of U whose open neighborhood differs from the
entire complement of U. The larger twin class is not assumed to exist. -/
namespace OMA.S_half_connected_spanning_subgraphs.Impure
open SimpleGraph Finset Frontier PowerTable Tune Lift
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}

noncomputable def enum (A : Finset (Fin n)) : Fin A.card ↪ Fin n :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun i => i∈A)))

lemma enumerate (A : Finset (Fin n)) (v : Fin n) : (∃ i, enum A i=v) ↔ v∈A := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro h
  obtain ⟨i,hi⟩ := e.surjective ⟨v,h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

noncomputable def good (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  U.filter fun v => G.neighborFinset v=Uᶜ

noncomputable def bad (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  U.filter fun v => G.neighborFinset v≠Uᶜ

lemma divide (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (good G U).card + (bad G U).card=U.card :=
  card_filter_add_card_filter_not (s:=U) (fun v => G.neighborFinset v=Uᶜ)

lemma common (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    twins G (enum (Uᶜ)) (enum (good G U)) := by
  intro i j
  have hh := (mem_filter.mp (show enum (good G U) i∈good G U from
    (enumerate _ _).mp ⟨i,rfl⟩)).2
  rw [enumerate,← mem_neighborFinset,hh]

lemma erased (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) {v : Fin n}
    (h : v∉bad G U) : label (enum (Uᶜ)) (enum (good G U)) v=0 := by
  unfold label
  apply if_pos
  unfold group
  rw [enumerate,enumerate]
  by_cases he : v∈U
  · refine Or.inr (mem_filter.mpr ⟨he,?_⟩)
    exact Classical.byContradiction fun hn => h (mem_filter.mpr ⟨he,hn⟩)
  exact Or.inl (mem_compl.mpr he)

noncomputable def residual (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  Cuts.outer G (label (enum (Uᶜ)) (enum (good G U)))

lemma residual_size (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (residual G U).edgeSet.ncard ≤
      (interior G U).edgeSet.ncard+(Uᶜ).card*(bad G U).card := by
  let E := ((bad G U) ×ˢ Uᶜ).image (fun z => s(z.1,z.2))
  have hl (x y : Fin n) (hx : x∈bad G U) (hy : y∉U) :
      s(x,y)∈(E:Set (Sym2 (Fin n))) :=
    mem_coe.mpr (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,mem_compl.mpr hy⟩,rfl⟩)
  have hs : (residual G U).edgeSet ⊆ (interior G U).edgeSet ∪ (E:Set (Sym2 (Fin n))) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have he := (mem_edgeSet _).mp h
      by_cases hx : x∈bad G U
      · by_cases hy : y∈U
        · exact Or.inl ((mem_edgeSet _).mpr ⟨he.1,(mem_filter.mp hx).1,hy⟩)
        exact Or.inr (hl x y hx hy)
      by_cases hy : y∈bad G U
      · by_cases hu : x∈U
        · exact Or.inl ((mem_edgeSet _).mpr ⟨he.1,hu,(mem_filter.mp hy).1⟩)
        exact Or.inr (by rw [Sym2.eq_swap];exact hl _ _ hy hu)
      exact (he.2 ((erased G U hx).trans (erased G U hy).symm)).elim
  have hh : (E:Set (Sym2 (Fin n))).ncard ≤ (Uᶜ).card*(bad G U).card := by
    rw [Set.ncard_coe_finset,mul_comm,← card_product]
    exact card_image_le
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hh _))

theorem external_load (hg : IsHalfConnected G) (hr : 80≤(Uᶜ).card)
    (ht : 2^(Uᶜ).card ≤ 2*U.card) :
    2^(Uᶜ).card ≤ 256*((interior G U).edgeSet.ncard+(Uᶜ).card*(bad G U).card+3) := by
  by_cases hk : 2^(Uᶜ).card ≤ 4*(good G U).card
  · have h := linear_cost hr hk (common G U) hg
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (residual_size G U) _))
  have hm := divide G U
  have hh := Nat.le_mul_of_pos_left (bad G U).card (show 0<(Uᶜ).card by omega)
  omega

#print axioms common
#print axioms residual_size
#print axioms external_load
end OMA.S_half_connected_spanning_subgraphs.Impure
