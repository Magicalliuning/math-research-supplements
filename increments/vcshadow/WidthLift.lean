import WidthFloor

/-!
# If all projected d-faces occur, the opposite VC dimension drops

A shattered d-set on the opposite side has all its traces witnessed
also by the d-shadow of the projection. This gives both sides of a
forbidden shattering.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G P : Finset (Finset α)}
    {x : α} {T A : Finset α} {k d : ℕ}

theorem shadow_keeps (h : G.Shatters T) (hc : T.card = d)
    (hl : ∀ A ∈ G, d ≤ A.card) : (shadow d G).Shatters T := by
  intro U hu
  obtain ⟨B,hb,he⟩ := h hu
  have hub := he.symm.subset.trans inter_subset_right
  obtain ⟨V,huv,hvb,hvc⟩ := exists_subsuperset_card_eq hub
    ((card_le_card hu).trans hc.le) (hl _ hb)
  exact ⟨V,mem_shadow.mpr ⟨hvc,B,hb,hvb⟩,Subset.antisymm
    ((inter_subset_inter Subset.rfl hvb).trans he.subset) (subset_inter hu huv)⟩

theorem floor_avoiding_vc (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hf : F.memberSubfamily x = shadow (k+1) (project x F)) :
    (F.nonMemberSubfamily x).vcDim ≤ k := by
  by_contra hn
  rw [vc_iff] at hn
  push Not at hn
  obtain ⟨S,hS,hs⟩ := hn
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs
  have hT := hS.mono_right ht
  obtain ⟨B,hb,htb⟩ := hT.exists_superset
  have hx : x ∉ T := fun he => (mem_nonMemberSubfamily.mp hb).2 (htb he)
  have hpos : (F.memberSubfamily x).Shatters T := by
    rw [hf]
    exact shadow_keeps (hT.mono_left (omit_project F x)) hc
      (fun _ ha => projected_size hl x ha)
  have := ((trace_split hx).mpr ⟨hpos,hT⟩).card_le_vcDim.trans hv
  rw [card_insert_of_notMem hx,hc] at this
  omega

theorem floor_avoiding_faces (hl : Large (k+1) F)
    (hf : F.memberSubfamily x = shadow (k+1) (project x F)) :
    shadow k (F.nonMemberSubfamily x) ⊆ shadow k (F.memberSubfamily x) := by
  intro T ht
  obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
  have hBp := omit_project F x hb
  obtain ⟨U,htu,hub,huc⟩ := exists_subsuperset_card_eq htb
    (by omega) (projected_size hl x hBp)
  exact mem_shadow.mpr ⟨hc,U,hf.symm.subset (mem_shadow.mpr ⟨huc,B,hBp,hub⟩),htu⟩

theorem inside_end (hl : Large d F) (hf : F.memberSubfamily x = shadow d (project x F))
    (ha : A ∈ F) (hx : x ∈ A) : A.card = d+1 := by
  have hu : A.erase x ∈ F.memberSubfamily x :=
    mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx],notMem_erase _ _⟩
  have he := (mem_shadow.mp (hf.subset hu)).1
  rw [card_erase_of_mem hx] at he
  have := hl _ ha
  omega

theorem Least.floor_impossible [Fintype α] (h : Least (k+1) F)
    (hf : F.memberSubfamily x = shadow (k+1) (project x F)) : False := by
  have hd := h.toResidualFamily.dimension
  obtain ⟨A,_,B,hB,ha,hlt,hm⟩ := h.middle
  have hn : B ∈ F.nonMemberSubfamily x := mem_nonMemberSubfamily.mpr ⟨hB,
    fun hh => by have := inside_end h.large hf hB hh;omega⟩
  have hl : Large k (F.nonMemberSubfamily x) :=
    fun _ hb => by have := h.large _ (mem_nonMemberSubfamily.mp hb).1;omega
  have hsub := floor_avoiding_faces h.large hf
  have hc : (F.nonMemberSubfamily x).card = (shadow k (F.memberSubfamily x)).card := by
    have hf' := congrArg card hf
    have := split_shadow F k x
    have := card_memberSubfamily_add_card_nonMemberSubfamily x F
    have := h.tight.equal
    omega
  have he := h.below k (by omega) (by omega) _ ⟨B,hn⟩
    (h.ac.subfamily (omit_sub F x)) (floor_avoiding_vc h.vc h.large hf) hl
  have hface := eq_of_subset_of_card_le hsub (hc.ge.trans he.1)
  have hl' : Large k (F.memberSubfamily x) :=
    fun _ hb => (mem_shadow.mp (hf.subset hb)).1.ge
  have hu := support_from_shadow (by omega : 1 ≤ k) hl' hface.symm.subset
  have hs : usedPoints F ⊆ insert x (usedPoints (F.nonMemberSubfamily x)) := by
    intro i hi
    obtain ⟨C,hC,hic⟩ := mem_used.mp hi
    by_cases hix : i = x
    · exact mem_insert.mpr (Or.inl hix)
    refine mem_insert_of_mem ?_
    by_cases hxc : x ∈ C
    · exact hu (in_used (mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxc],notMem_erase _ _⟩)
        (mem_erase.mpr ⟨hix,hic⟩))
    exact in_used (mem_nonMemberSubfamily.mpr ⟨hC,hxc⟩) hic
  have hs' := (card_le_card hs).trans (card_insert_le _ _)
  have hlayer := he.2.mp (hc.trans (congrArg card hface.symm))
  obtain ⟨r,Q,hr,hq,hN⟩ := hlayer
  rw [hN,layer_points hr hq] at hs'
  have := (mem_powersetCard.mp (hN.subset hn)).2
  omega

end VCShadow.Descent
#print axioms VCShadow.Descent.floor_avoiding_vc
#print axioms VCShadow.Descent.Least.floor_impossible
