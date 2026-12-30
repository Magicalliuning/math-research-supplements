import FarProjection

/-!
# At a missing singleton the double section needs no extra allowance
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q X Y T : Finset α} {z : α}

theorem double_strict (h : X ∈ double z P) : X ⊂ insert z X :=
  ⟨subset_insert _ _,fun hh => (mem_double.mp h).1 (hh (mem_insert_self _ _))⟩

theorem double_pairs (hac : IsAC F) :
    shadow 2 (double z (traces Q F)) ⊆ double z (traces Q (shadow 3 F)) := by
  intro S hs
  obtain ⟨hc,X,hx,hsx⟩ := mem_shadow.mp hs
  obtain ⟨hz,h0,h1⟩ := mem_double.mp hx
  have hzs : z ∉ S := fun hh => hz (hsx hh)
  obtain ⟨_,A,ha,he,_⟩ := trace_extends h0
  have hp := strict_outside hac ha he h1 (double_strict hx)
  have hf : S ∈ traces Q (shadow 3 F) :=
    complete_trace (hsx.trans he.symm.subset) (by omega) (by omega) ha
  exact mem_double.mpr ⟨hzs,hf,lift_triple (mem_shadow.mpr
    ⟨by rw [card_insert_of_notMem hzs,hc],_,h1,insert_subset_insert _ hsx⟩)⟩

theorem missing_min (hl : Large 3 F)
    (hn : ({z} : Finset α) ∉ traces Q (shadow 3 F)) :
    Large 1 (double z (traces Q F)) := by
  intro X hx
  obtain ⟨hz,_,h1⟩ := mem_double.mp hx
  obtain ⟨_,A,ha,he,_⟩ := trace_extends h1
  have := absent_single hn ha he (mem_insert_self _ _)
  have := hl _ ha
  have hc := dropped_card he
  rw [card_insert_of_notMem hz] at hc
  omega

theorem no_square_missing (hac : IsAC F) (hr : CrossDistance 2 F)
    (hn : ({z} : Finset α) ∉ traces Q (shadow 3 F))
    (hc : T.card = 2) : ¬ Strong (double z (traces Q F)) T := by
  rintro ⟨U,hd,hcube⟩
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  have hu := hcube ∅ (empty_subset _)
  rw [union_empty] at hu
  have hv := hcube {i} (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hw := hcube _ Subset.rfl
  have hi : i ∉ U := fun hh => disjoint_left.mp hd hh (mem_insert_self _ _)
  have hj : j ∉ U := fun hh => disjoint_left.mp hd hh (mem_insert_of_mem (mem_singleton_self _))
  have hiz : i ≠ z := fun hh => (mem_double.mp hw).1 (mem_union_right _
    (mem_insert.mpr (Or.inl hh.symm)))
  have hjz : j ≠ z := fun hh => (mem_double.mp hw).1 (mem_union_right _
    (mem_insert_of_mem (mem_singleton.mpr hh.symm)))
  obtain ⟨_,A,ha,he,_⟩ := trace_extends (mem_double.mp hu).2.2
  have hlt := absent_single hn ha he (mem_insert_self _ _)
  have hs : insert z U ⊂ insert z (U ∪ {i}) := by
    refine ⟨insert_subset_insert _ subset_union_left,fun hsub => ?_⟩
    have := hsub (mem_insert_of_mem (mem_union_right _ (mem_singleton_self _)))
    exact hi ((mem_insert.mp this).resolve_left hiz)
  have hs' : insert z (U ∪ {i}) ⊂ insert z (U ∪ {i,j}) := by
    refine ⟨insert_subset_insert _ (union_subset_union Subset.rfl
      (singleton_subset_iff.mpr (mem_insert_self _ _))),fun hsub => ?_⟩
    have := hsub (mem_insert_of_mem (mem_union_right _
      (mem_insert_of_mem (mem_singleton_self _))))
    simp [hjz,hj,hij.symm] at this
  exact (show ¬ 2 ≤ 1 by decide)
    ((twice_outside hac hr ha he (mem_double.mp hv).2.2 hs (mem_double.mp hw).2.2 hs').trans hlt)

theorem lower_paid (hac : IsAC F) (hr : CrossDistance 2 F)
    (hx : X ∈ double z (traces Q F)) (hy : Y ∈ double z (traces Q F)) (hs : X ⊂ Y) :
    X ⊆ budgetPoints (double z (traces Q (shadow 3 F))) := by
  obtain ⟨hz,hx0,hx1⟩ := mem_double.mp hx
  obtain ⟨_,hy0,hy1⟩ := mem_double.mp hy
  obtain ⟨_,A,ha,he,_⟩ := trace_extends hx0
  have h2 := twice_outside hac hr ha he hy0 hs hy1 (double_strict hy)
  obtain ⟨_,B,hb,he',_⟩ := trace_extends hx1
  have hh : insert z X ⊂ insert z Y := by
    refine ⟨insert_subset_insert _ hs.1,fun hsub => hs.2 ?_⟩
    intro i hi
    exact (mem_insert.mp (hsub (mem_insert_of_mem hi))).resolve_left
      (fun hh => (mem_double.mp hy).1 (hh ▸ hi))
  have h1 := strict_outside hac hb he' hy1 hh
  intro i hi
  have hzi : z ∉ ({i} : Finset α) := fun hh => hz ((mem_singleton.mp hh).symm ▸ hi)
  have hiX := singleton_subset_iff.mpr hi
  apply budget_mem.mpr
  refine mem_double.mpr ⟨hzi,?_,?_⟩
  · exact complete_trace (hiX.trans he.symm.subset)
      (by rw [card_singleton];decide) (by rw [card_singleton];omega) ha
  exact complete_trace ((insert_subset_insert _ hiX).trans he'.symm.subset)
    (by rw [card_insert_of_notMem hzi,card_singleton];decide)
    (by rw [card_insert_of_notMem hzi,card_singleton];omega) hb

theorem height_two_budget [Fintype α] (hv : P.vcDim ≤ 2) (hl : Large 1 P)
    (h2 : shadow 2 P ⊆ G)
    (hmark : ∀ X ∈ P, ∀ Y ∈ P, X ⊂ Y → X ⊆ budgetPoints G)
    (hsq : ∀ T : Finset α, T.card = 2 → ¬ Strong P T) : P.card ≤ G.card := by
  by_cases hac : IsAC P
  · exact (shadow_two_ge_card_of_large_one hac hv hl).trans (card_le_card h2)
  have hm : Marked P (budgetPoints G) := by
    intro w hw
    refine ⟨fun A ha _ => hl A ha,?_⟩
    intro A ha hwa B hb _ hs
    by_contra hn
    exact hw (hmark A ha B hb (ssubset_of_subset_of_ne hs hn) hwa)
  unfold IsAC at hac
  push Not at hac
  obtain ⟨A,ha,B,hb,hs,hn⟩ := hac
  have hus := hmark A ha B hb (ssubset_of_subset_of_ne hs hn)
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show 2 ≤ A.card from hl A ha)
  have hstrict : P.card < 1 + (budgetPoints G).card + (shadow 2 P).card := by
    refine lt_of_le_of_ne (marked_bound hm hv) ?_
    intro he
    have hp := marked_is_paid hm hv he
    refine hsq T hc (hp.strong ?_ (low_iff.mpr ⟨hc.le,A,ha,ht⟩))
    intro R hr hrs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_sdiff.mp hi).2 (hus (ht (singleton_subset_iff.mp hrs)))
  have := budget_card h2
  omega

theorem missing_singleton_cut [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : CrossDistance 2 F)
    (hn : ({z} : Finset α) ∉ traces Q (shadow 3 F)) :
    (double z (traces Q F)).card ≤ (double z (traces Q (shadow 3 F))).card :=
  height_two_budget (double_vc (traces_vc hv Q) z) (missing_min hl hn) (double_pairs hac)
    (fun _ hx _ hy hs => lower_paid hac hr hx hy hs) (fun _ hc => no_square_missing hac hr hn hc)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.height_two_budget
#print axioms VCShadow.FieldProof.missing_singleton_cut
