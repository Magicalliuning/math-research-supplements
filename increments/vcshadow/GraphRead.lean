import FiveGraph

/-! Interpret each bit position as two vertex sets and a graph on five points. -/
namespace VCShadow.FiveGraph
open Finset Column

def triplesIn {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (W : Finset α) :=
  (W.powersetCard 3).filter fun t => t.powersetCard 2 ⊆ E

def within {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (W : Finset α) :=
  E.filter fun e => e ⊆ W

def degree {α : Type*} (E : Finset (Finset α)) [DecidableEq α] (x : α) :=
  (E.filter fun e => x ∈ e).card

def rebate {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (W : Finset α) :=
  if (within E W).card < W.card ∧ (triplesIn E W).card = 0 then 1 else 0

theorem vertexList : vertices.Nodup ∧ vertices.toFinset = univ := by decide +kernel
theorem pairList : pairs.Nodup ∧ pairs.toFinset = univ.powersetCard 2 := by decide +kernel
theorem tripleList : triples.Nodup ∧ triples.toFinset = univ.powersetCard 3 := by decide +kernel
theorem pairIndex : ∀ e ∈ pairs, pairs.idxOf e < 10 ∧ pairs[pairs.idxOf e]? = some e := by
  decide +kernel

variable {i : ℕ} {A B : Edge} {E : Finset Edge}

structure Reads (i : ℕ) (E : Finset Edge) (A B : Edge) : Prop where
  bound : i < 2^20
  left : ∀ v, (a v).testBit i = true ↔ v ∈ A
  right : ∀ v, (b v).testBit i = true ↔ v ∈ B
  edges : ∀ e ∈ pairs, (edge e).testBit i = true ↔ e ∈ E

theorem exists_reads (E : Finset Edge) (A B : Edge) : ∃ i, Reads i E A B := by
  let f : ℕ → Bool := fun k =>
    if h : k < 5 then decide ((⟨k,h⟩ : V) ∈ A)
    else if h' : k < 10 then decide ((⟨k - 5,by omega⟩ : V) ∈ B)
    else decide (pairs[k-10]?.getD ∅ ∈ E)
  obtain ⟨i,hi,hs⟩ := assignment 20 f
  refine ⟨i,hi,?_,?_,?_⟩
  · intro v
    have hv : v.val < 5 := v.isLt
    rw [a,hs _ (by omega)]
    simp [f,hv]
  · intro v
    have hv : v.val < 5 := v.isLt
    have hn : ¬ 5 + v.val < 5 := by omega
    have hm : 5 + v.val < 10 := by omega
    rw [b,hs _ (by omega)]
    simp [f,hn,hm]
  intro e he
  obtain ⟨hlt,hidx⟩ := pairIndex e he
  have h5 : ¬ 10 + pairs.idxOf e < 5 := by omega
  have h10 : ¬ 10 + pairs.idxOf e < 10 := by omega
  rw [edge,hs _ (by omega)]
  simp [f,h5,h10,hidx]

theorem all_vertices (v : V) : v ∈ vertices :=
  List.mem_toFinset.mp (vertexList.2.symm ▸ mem_univ _)

theorem pair_item {e : Edge} : e ∈ pairs ↔ e.card = 2 := by
  rw [← List.mem_toFinset,pairList.2,mem_powersetCard]
  simp

theorem triangle_test (h : Reads i E A B) (t : Edge) :
    (triangle t).testBit i = true ↔ t.powersetCard 2 ⊆ E := by
  rw [triangle,allCols_test h.bound]
  constructor
  · intro hh e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hp := pair_item.mpr hc
    exact (h.edges _ hp).mp (hh _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨hp,decide_eq_true hs⟩)))
  intro hs x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp,hs'⟩ := List.mem_filter.mp he
  exact (h.edges e hp).mpr (hs (mem_powersetCard.mpr ⟨of_decide_eq_true hs',pair_item.mp hp⟩))

theorem inc_test (hi : i < 2^20) {S : Edge} {f : V → ℕ}
    (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) (R : Edge) :
    (inc R f).testBit i = true ↔ R ⊆ S := by
  rw [inc,allCols_test hi]
  constructor
  · intro hh v hv
    exact (hf _).mp (hh _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨all_vertices v,decide_eq_true hv⟩)))
  intro hs x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact (hf v).mpr (hs (of_decide_eq_true (List.mem_filter.mp hv).2))

theorem vertex_count {S : Edge} {f : V → ℕ}
    (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) :
    count i (vertices.map f) = S.card := by
  rw [count_map vertices vertexList.1 f (fun v => v ∈ S) (fun v _ => hf v),
    vertexList.2,filter_mem_eq_inter,univ_inter]

theorem overlap_count (h : Reads i E A B) : count i vi = (A ∩ B).card := by
  apply vertex_count
  intro v
  simp only [Nat.testBit_and,Bool.and_eq_true,h.left,h.right,mem_inter]

theorem edge_count (h : Reads i E A B) (he : E ⊆ univ.powersetCard 2) :
    count i ve = E.card := by
  rw [ve,count_map pairs pairList.1 edge (fun e => e ∈ E) h.edges,
    pairList.2,filter_mem_eq_inter,inter_eq_right.mpr he]

theorem triangle_count (h : Reads i E A B) :
    count i vt = (triplesIn E univ).card := by
  rw [vt,count_map triples tripleList.1 triangle (fun t => t.powersetCard 2 ⊆ E)
    (fun t _ => triangle_test h t),tripleList.2]
  rfl

theorem induced_count (h : Reads i E A B) (he : E ⊆ univ.powersetCard 2)
    {S : Edge} {f : V → ℕ} (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) :
    count i (induced f) = (within E S).card := by
  rw [induced,count_map pairs pairList.1 _ (fun e => e ∈ E ∧ e ⊆ S) ?_,pairList.2]
  · apply congrArg card
    ext e
    simp only [within,mem_filter]
    exact and_iff_right_of_imp fun hh => he hh.1
  intro e hp
  simp only [Nat.testBit_and,Bool.and_eq_true,h.edges _ hp,inc_test h.bound hf]

theorem inside_test (h : Reads i E A B)
    {S : Edge} {f : V → ℕ} (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) :
    (anyCol (inside f)).testBit i = true ↔ (triplesIn E S).Nonempty := by
  rw [inside,anyCol_test]
  constructor
  · rintro ⟨_,hx,hh⟩
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
    simp only [Nat.testBit_and,Bool.and_eq_true,triangle_test h,inc_test h.bound hf] at hh
    have hc := (mem_powersetCard.mp (show T ∈ univ.powersetCard 3 by
      rw [← tripleList.2];exact List.mem_toFinset.mpr hT)).2
    exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hh.2,hc⟩,hh.1⟩⟩
  rintro ⟨T,hT⟩
  obtain ⟨hmem,he⟩ := mem_filter.mp hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hmem
  have hT' : T ∈ triples := List.mem_toFinset.mp (by
    rw [tripleList.2];exact mem_powersetCard.mpr ⟨subset_univ _,hc⟩)
  refine ⟨_,List.mem_map_of_mem hT',?_⟩
  simp only [Nat.testBit_and,Bool.and_eq_true,triangle_test h,inc_test h.bound hf]
  exact ⟨he,hs⟩

theorem degree_count (h : Reads i E A B) (he : E ⊆ univ.powersetCard 2) (v : V) :
    count i (deg v) = degree E v := by
  have hh := pairList.1.filter (fun e => decide (v ∈ e))
  rw [deg,count_map _ hh edge (fun e => e ∈ E)
    (fun e hmem => h.edges e (List.mem_filter.mp hmem).1)]
  apply congrArg card
  ext e
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
  exact ⟨fun hh => ⟨hh.2,hh.1.2⟩,fun hh =>
    ⟨⟨pair_item.mpr (mem_powersetCard.mp (he hh.1)).2,hh.2⟩,hh.1⟩⟩

end VCShadow.FiveGraph
#print axioms VCShadow.FiveGraph.exists_reads
