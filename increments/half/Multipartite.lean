import StarPacking

/-! Stability of the distinguished partition of a complete multipartite
core. Count vertices incident to monochrome edges by oriented edges. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Colors Stars
open scoped Classical
variable {n a b : ℕ}

def graph (c : Fin n → Fin a) : SimpleGraph (Fin n) where
  Adj i j := c i ≠ c j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

structure Wide (c : Fin n → Fin a) (b : ℕ) : Prop where
  many : ∀ i, ∃ f : Fin b ↪ Fin n, ∀ j, c (f j)=i

variable {c : Fin n → Fin a}

theorem many_labels (h : Wide c b) (hb : 0 < b) : Function.Surjective c := by
  intro i
  obtain ⟨f,hf⟩ := h.many i
  exact ⟨_,hf ⟨0,hb⟩⟩

theorem ker_size (h : Function.Surjective c) : blocks (Setoid.ker c) = a := by
  let p := Setoid.ker c
  let f : Quotient p → Fin a := Quotient.lift c (fun _ _ e => e)
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective j
      exact Quotient.sound he
    intro i
    obtain ⟨x,hx⟩ := h i
    exact ⟨Quotient.mk p x,hx⟩
  unfold blocks
  rw [Nat.card_congr (Equiv.ofBijective f hb),Nat.card_fin]

theorem ker_edges (c : Fin n → Fin a) : internal (graph c) (Setoid.ker c)=0 := by
  unfold internal
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_edgeSet]
    exact iff_of_false (fun h => h.1 h.2) (fun h => h)

def hit (c : Fin n → Fin a) (p : Partition n) (x : Fin n) :=
  ∃ y, (samePart (graph c) p).Adj x y

def lost (c : Fin n → Fin a) (p : Partition n) (i : Fin a) :=
  ∀ x, c x = i → hit c p x

noncomputable def misses (c : Fin n → Fin a) (p : Partition n) :=
  (univ.filter (lost c p)).card

lemma hit_bound (h : Wide c b) (p : Partition n) :
    b * misses c p ≤ 2 * internal (graph c) p := by
  let G := samePart (graph c) p
  let I := {i : Fin a // lost c p i}
  choose f hf using h.many
  have he (z : Fin b × I) : ∃ y, G.Adj (f z.2.val z.1) y := z.2.property _ (hf _ _)
  choose w hw using he
  let g : Fin b × I → G.Dart := fun z => ⟨(f z.2.val z.1,w z),hw z⟩
  have hi : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have hx : f x.val i = f y.val j := congrArg (fun d : G.Dart => d.fst) e
    have heq : x = y := Subtype.ext (((hf _ _).symm.trans (congrArg c hx)).trans (hf _ _))
    subst y
    exact Prod.ext ((f x.val).injective hx) rfl
  have hk := Fintype.card_le_of_injective g hi
  rw [Fintype.card_prod,Fintype.card_fin,G.dart_card_eq_twice_card_edges,
    edgeFinset_card] at hk
  unfold I at hk
  rw [Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hk
  exact hk

lemma distinct_clean (p : Partition n) {x y : Fin n} (hx : ¬hit c p x)
    (e : p.r x y) : c x = c y := by
  by_contra hn
  exact hx ⟨y,hn,e⟩

lemma blocks_bound (c : Fin n → Fin a) (p : Partition n) :
    a ≤ blocks p + misses c p := by
  let I := {i : Fin a // ¬lost c p i}
  have he (i : I) : ∃ x, c x = i.val ∧ ¬hit c p x := by
    by_contra! hn
    exact i.property hn
  choose f hf hx using he
  let g : I → Quotient p := fun i => Quotient.mk p (f i)
  have hi : Function.Injective g := by
    intro i j he
    exact Subtype.ext (((hf i).symm.trans (distinct_clean p (hx i) (Quotient.exact he))).trans (hf j))
  have hh := Nat.card_le_card_of_injective g hi
  unfold I at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
  have hd := card_filter_add_card_filter_not (s:=univ) (lost c p)
  rw [card_univ,Fintype.card_fin] at hd
  unfold blocks misses
  omega

theorem unique (c : Fin n → Fin a) (p : Partition n) (ht : blocks p ≤ a)
    (h : misses c p = 0) : p = Setoid.ker c := by
  have he (i : Fin a) : ∃ x, c x=i ∧ ¬hit c p x := by
    by_contra! hn
    exact (filter_eq_empty_iff.mp (card_eq_zero.mp h)) (mem_univ i) hn
  choose f hf hx using he
  let g : Fin a → Quotient p := fun i => Quotient.mk p (f i)
  have hi : Function.Injective g := by
    intro i j e
    exact ((hf i).symm.trans (distinct_clean p (hx i) (Quotient.exact e))).trans (hf j)
  let : Fintype (Quotient p) := Fintype.ofFinite _
  have hh := Fintype.card_le_of_injective g hi
  unfold blocks at ht
  rw [Nat.card_eq_fintype_card] at ht
  have hs := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,le_antisymm hh (by simpa using ht)⟩).2
  have hu (x : Fin n) : Quotient.mk p x = g (c x) := by
    obtain ⟨i,hi⟩ := hs (Quotient.mk p x)
    have hix := distinct_clean p (hx i) (Quotient.exact hi)
    rw [← hix,hf]
    exact hi.symm
  apply Setoid.ext
  intro x y
  change p.r x y ↔ c x=c y
  rw [← hi.eq_iff,← hu,← hu]
  exact ⟨Quotient.sound,Quotient.exact⟩

#print axioms ker_size
#print axioms ker_edges
#print axioms hit_bound
#print axioms blocks_bound
#print axioms unique
end OMA.S_half_connected_spanning_subgraphs.Multi
