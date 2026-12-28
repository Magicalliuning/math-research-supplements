import TerminalEntropy

/-! Delete a free bit, or fix it open, without changing the vertex type.
A feasible side of a terminal cut cannot separate any fixed open edge. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R X : Edges n} {S T U : Set (Fin n)} {s t i j : Fin n}

def stable (W : Edges n) (S : Set (Fin n)) : Prop :=
  ∀ i j, (g W).Adj i j → (i ∈ S ↔ j ∈ S)

def cut (R : Edges n) (S : Set (Fin n)) := R ∩ allcross S

structure apart (W : Edges n) (s t : Fin n) (S : Set (Fin n)) : Prop where
  src : s ∈ S
  dst : t ∉ S
  ok : stable W S

def width (W R : Edges n) (s t : Fin n) (r : ℕ) : Prop :=
  ∀ S, apart W s t S → r ≤ (cut R S).card

def tight (W R : Edges n) (s t : Fin n) (r : ℕ) (S : Set (Fin n)) : Prop :=
  apart W s t S ∧ (cut R S).card = r

def essential (W R : Edges n) (s t : Fin n) (r : ℕ) : Prop :=
  ∀ e ∈ R, ∃ S, tight W R s t r S ∧ e ∈ allcross S

lemma grow (h : W ⊆ X) : g W ≤ g X := fromEdgeSet_mono (coe_subset.mpr h)
lemma side_ok (W : Edges n) (v : Fin n) : stable W (side v (g W)) :=
  fun _ _ h => reach_iff v h
lemma side_self (W : Edges n) (v : Fin n) : v ∈ side v (g W) := Reachable.refl _
lemma stable.reach (h : stable W S) (hr : (g W).Reachable i j) :
    i ∈ S ↔ j ∈ S := reach_prop (· ∈ S) h hr
lemma stable.swap (h : stable W S) : stable W Sᶜ :=
  fun i j e => not_congr (h i j e)
lemma stable.meet (h : stable W S) (k : stable W T) : stable W (S ∩ T) :=
  fun i j e => and_congr (h i j e) (k i j e)
lemma stable.join (h : stable W S) (k : stable W T) : stable W (S ∪ T) :=
  fun i j e => or_congr (h i j e) (k i j e)
lemma stable.away (h : stable W S) : Disjoint W (allcross S) := by
  rw [Finset.disjoint_left]
  intro e
  refine Sym2.inductionOn e ?_
  intro i j hm he
  exact (cross_iff.mp he).2 (h i j (adj_iff.mpr ⟨hm,(cross_iff.mp he).1⟩))
lemma stable_of_away (h : Disjoint W (allcross S)) : stable W S := by
  intro i j e
  by_contra hn
  exact Finset.disjoint_left.mp h (adj_iff.mp e).1 (cross_iff.mpr ⟨e.ne,hn⟩)
lemma stable_of_subset (h : stable X S) (hw : W ⊆ X) : stable W S :=
  fun i j e => h i j (grow hw e)

lemma cut_iff : s(i,j) ∈ cut R S ↔ (g R).Adj i j ∧ ¬(i ∈ S ↔ j ∈ S) := by
  rw [cut,mem_inter,cross_iff,adj_iff,and_assoc]
lemma cut_swap (R : Edges n) (S : Set (Fin n)) : cut R Sᶜ = cut R S := by
  ext e
  refine Sym2.inductionOn e ?_
  intro i j
  rw [cut_iff,cut_iff,Set.mem_compl_iff,Set.mem_compl_iff]
  tauto
lemma apart.swap (h : apart W s t S) : apart W t s Sᶜ :=
  ⟨h.dst,fun a => a h.src,h.ok.swap⟩
lemma width.swap (hw : width W R s t r) : width W R t s r := by
  intro S hS
  simpa only [cut_swap] using hw _ hS.swap
lemma tight.swap (h : tight W R s t r S) : tight W R t s r Sᶜ :=
  ⟨h.1.swap,by rw [cut_swap,h.2]⟩
lemma essential.swap (h : essential W R s t r) : essential W R t s r := by
  intro e he
  obtain ⟨S,hS,hd⟩ := h e he
  have hm : e ∈ cut R Sᶜ := by rw [cut_swap]; exact mem_inter.mpr ⟨he,hd⟩
  exact ⟨_,hS.swap,(mem_inter.mp hm).2⟩

lemma cut_add (R : Edges n) (S : Set (Fin n)) :
    (cut R S).card = ∑ e ∈ R, if e ∈ allcross S then (1:ℕ) else 0 := by
  rw [sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext e
  rw [cut,mem_inter,mem_filter]

lemma submod (R : Edges n) (S T : Set (Fin n)) :
    (cut R (S ∩ T)).card + (cut R (S ∪ T)).card ≤
      (cut R S).card + (cut R T).card := by
  simp_rw [cut_add,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  refine Sym2.inductionOn e ?_
  intro i j
  by_cases h : i = j
  · simp only [cross_iff,h,ne_eq,not_true_eq_false,false_and,if_false,le_refl]
  simp only [cross_iff,h,ne_eq,not_false_eq_true,true_and,Set.mem_inter_iff,Set.mem_union]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    by_cases hi' : i ∈ T <;> by_cases hj' : j ∈ T <;> simp [hi,hj,hi',hj']

lemma closed_tight (hw : width W R s t r) (hS : tight W R s t r S)
    (hT : tight W R s t r T) :
    tight W R s t r (S ∩ T) ∧ tight W R s t r (S ∪ T) := by
  have h₁ : apart W s t (S ∩ T) :=
    ⟨⟨hS.1.src,hT.1.src⟩,fun h => hS.1.dst h.1,hS.1.ok.meet hT.1.ok⟩
  have h₂ : apart W s t (S ∪ T) :=
    ⟨Or.inl hS.1.src,fun h => h.elim hS.1.dst hT.1.dst,hS.1.ok.join hT.1.ok⟩
  have h := submod R S T
  rw [hS.2,hT.2] at h
  have h₃ := hw _ h₁
  have h₄ := hw _ h₂
  exact ⟨⟨h₁,by omega⟩,⟨h₂,by omega⟩⟩

lemma least_tight (hw : width W R s t r) (v : Fin n)
    (hn : ∃ S, tight W R s t r S ∧ v ∈ S) :
    ∃ S, tight W R s t r S ∧ v ∈ S ∧ ∀ T, tight W R s t r T → v ∈ T → S ⊆ T := by
  let L := univ.filter (fun S => tight W R s t r S ∧ v ∈ S)
  obtain ⟨T,hT⟩ := hn
  obtain ⟨S,hS,hmin⟩ := exists_min_image L Set.ncard ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨hs,hv⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hv,?_⟩
  intro U hu hv'
  have hmem : S ∩ U ∈ L := mem_filter.mpr ⟨mem_univ _,(closed_tight hw hs hu).1,hv,hv'⟩
  have he := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hmin _ hmem)
  exact he ▸ Set.inter_subset_right (s := S) (t := U)

lemma greatest_tight (hw : width W R s t r) (v : Fin n)
    (hn : ∃ S, tight W R s t r S ∧ v ∉ S) :
    ∃ S, tight W R s t r S ∧ v ∉ S ∧ ∀ T, tight W R s t r T → v ∉ T → T ⊆ S := by
  let L := univ.filter (fun S => tight W R s t r S ∧ v ∉ S)
  obtain ⟨T,hT⟩ := hn
  obtain ⟨S,hS,hmax⟩ := exists_max_image L Set.ncard ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨hs,hv⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hv,?_⟩
  intro U hu hv'
  have hmem : S ∪ U ∈ L := mem_filter.mpr ⟨mem_univ _,(closed_tight hw hs hu).2,
    fun h => h.elim hv hv'⟩
  have he := Set.eq_of_subset_of_ncard_le Set.subset_union_left (hmax _ hmem)
  exact he.symm ▸ Set.subset_union_right (s := S) (t := U)

#print axioms closed_tight
end OMA.S_half_connected_spanning_subgraphs.CutFlower
