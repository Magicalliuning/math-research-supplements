import PivotFaces

/-!
# Moving a zero trace sum to a containing pattern

If among subsets of E containing B only those containing P can have
nonzero moment, vanishing of the trace sum at B forces vanishing at P.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {d : ℕ} {B P T E : Finset α} {j : α} {μ : F → K}

theorem move_zero_cell (hbp : B ⊆ P) (hpe : P ⊆ E) (hc : cell μ B (E \ B) = 0)
    (hz : ∀ U, B ⊆ U → U ⊆ E → ¬ P ⊆ U → moment μ U = 0) :
    cell μ P (E \ P) = 0 := by
  generalize hn : P.card - B.card = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hb : P ⊆ B
    · rwa [Subset.antisymm hb hbp]
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hb
    obtain ⟨hip,hib⟩ := mem_sdiff.mp hi
    have hie := hpe hip
    have hbe := hbp.trans hpe
    have hbc := card_lt_card (show B ⊂ P from ⟨hbp,hb⟩)
    have hsub : insert i B ⊆ P := insert_subset_iff.mpr ⟨hip,hbp⟩
    let N := E \ insert i B
    have he : insert i N = E \ B := by
      ext a
      by_cases h : a = i
      · simp [h,hie,hib]
      simp [N,h]
    have hdis : Disjoint B N := disjoint_of_subset_left (subset_insert _ _) disjoint_sdiff
    have hne : i ∉ B ∪ N := by simp [N,hib]
    have hse : B ∪ N ⊆ E := union_subset hbe sdiff_subset
    have hvan (U : Finset α) (hbu : B ⊆ U) (hu : U ⊆ B ∪ N) : moment μ U = 0 :=
      hz U hbu (hu.trans hse) (fun hpu => hne (hu (hpu hip)))
    have hzero : cell μ B N = 0 := by
      rw [cell_formula_between μ B N hdis (fun U hu hsub _ => hvan U hu hsub),
        hvan _ subset_union_left Subset.rfl,mul_zero]
    rw [← he,cell_insert,hzero,zero_sub,neg_eq_zero] at hc
    have hlen := card_insert_of_notMem hib
    exact ih (P.card - (insert i B).card) (by omega) hsub hc
      (fun U hu => hz U ((subset_insert _ _).trans hu)) rfl

theorem zero_at_facet (ht : T.card = d) (hj : j ∉ T) (hpt : P ⊆ T)
    (hc : cell μ P (insert j T \ P) = 0) (hz : moment μ (insert j T) = 0)
    (hoff : ∀ S, P ⊆ S → S.card ≤ d → ¬ S ⊆ T → moment μ S = 0) :
    cell μ P (T \ P) = 0 := by
  have hjp : j ∉ P := fun hh => hj (hpt hh)
  have he : insert j T \ P = insert j (T \ P) := by
    ext i
    by_cases h : i = j
    · simp [h,hjp]
    simp [h]
  have hdis : Disjoint (insert j P) (T \ P) :=
    disjoint_insert_left.mpr ⟨fun h => hj (mem_sdiff.mp h).1,disjoint_sdiff⟩
  have hu : insert j P ∪ (T \ P) = insert j T := by
    rw [insert_union,union_sdiff_of_subset hpt]
  rw [he,cell_insert,sub_eq_zero] at hc
  rw [hc,cell_formula_between μ _ _ hdis ?_,hu,hz,mul_zero]
  intro S hs _ hsz
  rw [hu,card_insert_of_notMem hj,ht] at hsz
  exact hoff S ((subset_insert _ _).trans hs) (by omega)
    (fun hh => hj (hh (hs (mem_insert_self _ _))))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.move_zero_cell
#print axioms VCShadow.FieldProof.zero_at_facet
