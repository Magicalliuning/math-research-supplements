import CutLattice

/-! In an edge-minimal terminal network every fixed-open component
can be placed *by itself* between two nested minimum cuts. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R X : Edges n} {S T U P : Set (Fin n)} {s t i j v : Fin n}

lemma first_tight (hw : width W R s t r) (he : essential W R s t r)
    (hr : 0 < r) (hn : ¬(g W).Reachable s t) :
    tight W R s t r (side s (g W)) := by
  let P := side s (g W)
  have hp : apart W s t P := ⟨side_self _ _,hn,side_ok _ _⟩
  have hl := hw _ hp
  obtain ⟨e,hm⟩ := card_pos.mp (hr.trans_le hl)
  obtain ⟨T,hT,_⟩ := he e (mem_inter.mp hm).1
  obtain ⟨S,hS,_,hsmall⟩ := least_tight hw s ⟨T,hT,hT.1.src⟩
  have sub : cut R P ⊆ cut R S := by
    intro f
    refine Sym2.inductionOn f ?_
    intro i j hf
    obtain ⟨had,hne⟩ := cut_iff.mp hf
    obtain ⟨U,hU,hu⟩ := he _ (adj_iff.mp had).1
    have h₁ := hsmall U hU hU.1.src
    have incl (a : Fin n) (ha : a ∈ P) : a ∈ S :=
      (hS.1.ok.reach (i := s) (j := a) ha).mp hS.1.src
    have hn' := (cross_iff.mp hu).2
    apply cut_iff.mpr
    refine ⟨had,?_⟩
    intro hij
    by_cases ha : i ∈ P
    · exact hn' (iff_of_true (h₁ (incl i ha)) (h₁ (hij.mp (incl i ha))))
    have hb : j ∈ P := by by_contra h; exact hne (iff_of_false ha h)
    exact hn' (iff_of_true (h₁ (hij.mpr (incl j hb))) (h₁ (incl j hb)))
  exact ⟨hp,le_antisymm ((card_le_card sub).trans hS.2.le) hl⟩

lemma cut_modular (h : ∀ i j, (g R).Adj i j → i ∈ S → i ∉ T → j ∈ T → j ∉ S → False) :
    (cut R S).card + (cut R T).card =
    (cut R (S ∩ T)).card + (cut R (S ∪ T)).card := by
  simp_rw [cut_add,← sum_add_distrib]
  apply sum_congr rfl
  intro e
  refine Sym2.inductionOn e ?_
  intro i j he
  by_cases hn : i = j
  · simp only [cross_iff,hn,ne_eq,not_true_eq_false,false_and,if_false]
  have adj : (g R).Adj i j := adj_iff.mpr ⟨he,hn⟩
  simp only [cross_iff,hn,ne_eq,not_false_eq_true,true_and,Set.mem_inter_iff,Set.mem_union]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    by_cases hi' : i ∈ T <;> by_cases hj' : j ∈ T <;> simp [hi,hj,hi',hj']
  · exact h _ _ adj hi hi' hj' hj
  · exact h _ _ adj.symm hj hj' hi' hi

lemma fill_gap (hw : width W R s t r) (hS : tight W R s t r S) (hT : tight W R s t r T)
    (hsub : S ⊆ T) (ho : stable W P) (hpt : P ⊆ T) (hd : Disjoint S P)
    (hno : ∀ i j, (g R).Adj i j → i ∈ P → j ∈ T → j ∉ S → False) :
    tight W R s t r (S ∪ P) := by
  have h₁ : apart W s t (S ∪ P) :=
    ⟨Or.inl hS.1.src,fun h => hT.1.dst (h.elim (@hsub _) (@hpt _)),hS.1.ok.join ho⟩
  have h₂ : apart W s t (T \ P) :=
    ⟨⟨hT.1.src,Set.disjoint_left.mp hd hS.1.src⟩,fun h => hT.1.dst h.1,hT.1.ok.meet ho.swap⟩
  have hint : (S ∪ P) ∩ (T \ P) = S := by
    ext i
    exact ⟨fun h => h.1.resolve_right h.2.2,fun h =>
      ⟨Or.inl h,hsub h,Set.disjoint_left.mp hd h⟩⟩
  have hun : (S ∪ P) ∪ (T \ P) = T := by
    ext i
    refine ⟨fun h => h.elim (fun h => h.elim (@hsub _) (@hpt _)) (·.1),?_⟩
    intro h
    by_cases hi : i ∈ P
    · exact Or.inl (Or.inr hi)
    exact Or.inr ⟨h,hi⟩
  have eq : (cut R (S ∪ P)).card + (cut R (T \ P)).card =
      (cut R S).card + (cut R T).card := by
    rw [cut_modular (S := S ∪ P) (T := T \ P),hint,hun]
    intro i j e hi hi' hj hj'
    apply hno i j e _ hj.1 (fun he => hj' (Or.inl he))
    exact hi.resolve_left fun h => hi' ⟨hsub h,Set.disjoint_left.mp hd h⟩
  rw [hS.2,hT.2] at eq
  have h₃ := hw _ h₁
  have h₄ := hw _ h₂
  exact ⟨h₁,by omega⟩

theorem tight_block (hw : width W R s t r) (he : essential W R s t r)
    (hr : 0 < r) (hn : ¬(g W).Reachable s t)
    (hs : s ∉ side v (g W)) (ht : t ∉ side v (g W)) :
    ∃ S, tight W R s t r S ∧ Disjoint S (side v (g W)) ∧
      tight W R s t r (S ∪ side v (g W)) := by
  have hu := first_tight hw he hr hn
  have hv := (first_tight hw.swap he.swap hr (fun h => hn h.symm)).swap
  obtain ⟨S,hS,hnS,hmax⟩ := greatest_tight hw v ⟨_,hu,fun h => hs (Reachable.symm h)⟩
  obtain ⟨T,hT,hvT,hmin⟩ := least_tight hw v ⟨_,hv,fun h => ht (Reachable.symm h)⟩
  have hd : Disjoint S (side v (g W)) := Set.disjoint_left.mpr fun i hi h =>
    hnS ((hS.1.ok.reach (i := v) (j := i) h).mpr hi)
  have hp : side v (g W) ⊆ S ∪ T := fun i hi =>
    Or.inr ((hT.1.ok.reach (i := v) (j := i) hi).mp hvT)
  refine ⟨S,hS,hd,fill_gap hw hS (closed_tight hw hS hT).2 Set.subset_union_left
    (side_ok W v) hp hd ?_⟩
  intro i j hij hi hj hn'
  obtain ⟨U,hU,hcross⟩ := he _ (adj_iff.mp hij).1
  have hiu := hU.1.ok.reach (i := v) (j := i) hi
  apply (cross_iff.mp hcross).2
  by_cases hu : v ∈ U
  · exact iff_of_true (hiu.mp hu) (hmin U hU hu (hj.resolve_left hn'))
  exact iff_of_false (fun h => hu (hiu.mpr h)) (fun h => hn' (hmax U hU hu h))

#print axioms first_tight
#print axioms tight_block
end OMA.S_half_connected_spanning_subgraphs.CutFlower
