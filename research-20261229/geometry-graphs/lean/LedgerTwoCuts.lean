import LedgerRates

/-! When a star meets at least two other components, split it into only two cuts. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n} {S T : Set (Fin n)}

lemma point_of (h : S ∈ regions W) : S.Nonempty := by
  obtain ⟨i,rfl⟩ := from_region h
  exact ⟨i,side_self _ _⟩

lemma stable_of (h : S ∈ regions W) : stable W S := by
  obtain ⟨i,rfl⟩ := from_region h
  exact side_ok _ _

lemma missing_of (h : S ∈ regions W) (ht : T ∈ regions W) (hst : S ≠ T) :
    Disjoint S T := by
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hst (((region_mem h).mp hi).trans ((region_mem ht).mp hj).symm)

lemma split_star (hr : R ⊆ allcross S) (ht : Disjoint S T) :
    cut R (S ∪ T) = R \ cut R T := by
  ext e
  refine Sym2.inductionOn e ?_
  intro i j
  simp only [cut,mem_inter,mem_sdiff,cross_iff,Set.mem_union]
  by_cases he : s(i,j) ∈ R
  · have hh := cross_iff.mp (hr he)
    have hi : i ∈ S → i ∉ T := fun h => Set.disjoint_left.mp ht h
    have hj : j ∈ S → j ∉ T := fun h => Set.disjoint_left.mp ht h
    tauto
  tauto

lemma two_cuts (s : Fin n) (hr : R ⊆ allcross S) (hS : S ∈ regions W)
    (hT : T ∈ regions W) (hne : S ≠ T) (hu : (S ∪ T)ᶜ.Nonempty) :
    2*(12-R.card)*conn R W ≤ 15*localI R W S := by
  have hD := missing_of hS hT hne
  have ha := stable_of hS
  have hd := ha.away.mono_right hr
  have ht := stable_of hT
  have hc : Tᶜ.Nonempty := by
    obtain ⟨i,hi⟩ := point_of hS
    exact ⟨i,Set.disjoint_left.mp hD hi⟩
  have h₁ := half_cut s hd ht (point_of hT) hc
  have h₂ := half_cut s hd (ha.join ht) ((point_of hS).mono Set.subset_union_left) hu
  have hg : cut R S = R := inter_eq_left.mpr hr
  have hf : cut R T ⊆ R := inter_subset_left
  have hm : (cut R T).card + (cut R (S ∪ T)).card = R.card := by
    rw [split_star hr hD,add_comm,card_sdiff_add_card_eq_card hf]
  have hi : localI R W T + localI R W (S ∪ T) = localI R W S := by
    unfold localI
    rw [hg,split_star hr hD,add_comm,sum_sdiff hf]
  have hm' : ((cut R T).card:ℝ) + (cut R (S ∪ T)).card = R.card := by exact_mod_cast hm
  linarith only [h₁,h₂,hi,congrArg (· * conn R W) hm']

#print axioms two_cuts

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
