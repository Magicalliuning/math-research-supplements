import BundleState

/-! Minor operations on free bits. Fixed-open bits encode contractions,
including the parallel edges which may occur after contracting. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R D : Edges n} {s t : Fin n} {e : Sym2 (Fin n)}

lemma contract_width (hw : width W R s t r) (D : Edges n) :
    width (W ∪ D) (R \ D) s t r := by
  intro S h
  have h' : apart W s t S := ⟨h.src,h.dst,stable_of_subset h.ok subset_union_left⟩
  apply le_trans (hw _ h')
  apply card_le_card
  intro e he
  obtain ⟨he,ha⟩ := mem_inter.mp he
  have hn : e ∉ D := fun hm => Finset.disjoint_left.mp h.ok.away (mem_union_right W hm) ha
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨he,hn⟩,ha⟩

lemma contract_disjoint (hd : Disjoint W R) (D : Edges n) :
    Disjoint (W ∪ D) (R \ D) := by
  rw [Finset.disjoint_union_left]
  exact ⟨hd.mono_right sdiff_subset,
    Finset.disjoint_left.mpr (fun _ he h => (mem_sdiff.mp h).2 he)⟩

lemma can_erase (hw : width W R s t r) (hn : ¬essential W R s t r) :
    ∃ e ∈ R, width W (R.erase e) s t r := by
  by_contra! hh
  apply hn
  intro e he
  have h := hh e he
  unfold width at h
  push Not at h
  obtain ⟨S,hs,ha⟩ := h
  have hl := hw S hs
  have heq : cut (R.erase e) S = (cut R S).erase e := by
    ext f
    simp only [cut,mem_erase,mem_inter,and_assoc]
  rw [heq] at ha
  by_cases hm : e ∈ cut R S
  · have h₁ := card_erase_add_one hm
    exact ⟨S,⟨hs,by omega⟩,(mem_inter.mp hm).2⟩
  rw [erase_eq_of_notMem hm] at ha
  omega

lemma wide_reach (hw : width W R s t r) (hr : 0 < r) :
    (g (W ∪ R)).Reachable s t := by
  by_contra hn
  have hs := side_ok (W ∪ R) s
  have h := hw _ ⟨side_self _ _,hn,stable_of_subset hs subset_union_left⟩
  obtain ⟨e,he⟩ := card_pos.mp (hr.trans_le h)
  exact Finset.disjoint_left.mp hs.away (mem_union_right _ (mem_inter.mp he).1) (mem_inter.mp he).2

lemma no_counts (hw : width W R s t r) (hr : 0 < r) (hn : ¬joins (W ∪ R)) :
    cnt R W (sep s t) = 0 ∧ cnt R W joins = 0 := by
  constructor
  · apply cnt_zero
    intro x hx h
    have h₁ := touches_mono (grow (union_subset_union (Subset.refl W) hx)) h.1
    exact hn (finish_touch h₁ (wide_reach hw hr))
  · exact cnt_zero fun x hx h => hn
      (Connected.mono (grow (union_subset_union (Subset.refl W) hx)) h)

lemma no_split (h : (g W).Reachable s t) (R : Edges n) :
    cnt R W (sep s t) = 0 :=
  cnt_zero fun _ _ hh => hh.2 (h.mono (grow subset_union_left))

lemma count_erase (he : e ∈ R) (A : Edges n → Prop) (W : Edges n) :
    cnt R W A = cnt (R.erase e) W A + cnt (R.erase e) (insert e W) A := by
  have h := cnt_split W (notMem_erase e R) A
  rwa [insert_erase he] at h

#print axioms can_erase
#print axioms wide_reach
end OMA.S_half_connected_spanning_subgraphs.CutFlower
