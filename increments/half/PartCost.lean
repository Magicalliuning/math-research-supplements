import Exceptional

/-! Monochrome edges meeting a given original part have at most
one endpoint in it. This saves the factor two of the dart bound. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n b a : ℕ} {c : Fin n → Fin a} {p : Partition n}

lemma hit_count (i : Fin a) :
    (univ.filter (fun x => c x=i ∧ hit c p x)).card ≤ internal (graph c) p := by
  let U := {x : Fin n // c x=i ∧ hit c p x}
  let H := samePart (graph c) p
  have he (x : U) : ∃ y, H.Adj x.val y := x.property.2
  choose f hf using he
  let g : U → H.edgeSet := fun x => ⟨s(x.val,f x),(mem_edgeSet H).mpr (hf x)⟩
  have hi : Function.Injective g := by
    intro x y eq
    have hh : s(x.val,f x)=s(y.val,f y) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp hh with h|h
    · exact Subtype.ext h.1
    have hn : c x.val ≠ c (f x) := (hf x).1
    exact (hn (by rw [h.2,x.property.1,y.property.1])).elim
  have hv := Nat.card_le_card_of_injective g hi
  unfold U at hv
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_coe_set_eq] at hv
  exact hv

lemma part_size (h : Wide c b) (i : Fin a) :
    b ≤ (univ.filter (fun x => c x=i)).card := by
  obtain ⟨f,hf⟩ := h.many i
  have hh : univ.map f ⊆ univ.filter (fun x => c x=i) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hf j⟩
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card hh

lemma clean_away (h : Wide c b) (he : internal (graph c) p + 1 < b)
    (i : Fin a) (z : Fin n) : ∃ x, c x=i ∧ x≠z ∧ ¬hit c p x := by
  by_contra! hn
  let U := univ.filter (fun x => c x=i ∧ hit c p x)
  have hh : univ.filter (fun x => c x=i) ⊆ insert z U := by
    intro x hx
    by_cases hz : x=z
    · exact mem_insert.mpr (.inl hz)
    have hc := (mem_filter.mp hx).2
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hc,hn x hc hz⟩)
  have hv := (part_size h i).trans ((card_le_card hh).trans (card_insert_le z U))
  exact (not_lt_of_ge (hv.trans (Nat.succ_le_succ (hit_count i)))) he

theorem rigid (h : Wide c b) (he : internal (graph c) p < b) (ht : blocks p ≤ a) :
    p = Setoid.ker c := by
  apply Multi.unique c p ht
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hi
  have hd : univ.filter (fun x => c x=i) ⊆ univ.filter (fun x => c x=i ∧ hit c p x) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,hi _ (mem_filter.mp hx).2⟩
  exact (not_le_of_gt he) ((part_size h i).trans ((card_le_card hd).trans (hit_count i)))

#print axioms hit_count
#print axioms clean_away
#print axioms rigid
end OMA.S_half_connected_spanning_subgraphs.Tests
