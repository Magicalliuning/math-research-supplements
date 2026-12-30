import ClassCapacity

/-!
# Computing the cut directly on classes

Class vertices have their original multiplicities. Even when an edge
block is sparse, taking a whole left class reaches all vertices of
each adjacent right class by right regularity.
-/
namespace VCShadow.Hall
open Finset
variable {α β ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq β]
    {L S : Finset α} {R : Finset β} {c : α → ι} {e : β → κ}
    {N : α → Finset β} {J : Finset ι}

def takeClasses (L : Finset α) (c : α → ι) (J : Finset ι) :=
  L.filter fun a => c a ∈ J

def size (L : Finset α) (c : α → ι) (J : Finset ι) :=
  ∑ j ∈ J, (part L c j).card

def classNeighbors (L : Finset α) (N : α → Finset β) (c : α → ι) (e : β → κ) (i : ι) :=
  ((part L c i).biUnion N).image e

def quotientCost (L : Finset α) (R : Finset β) (N : α → Finset β)
    (c : α → ι) (e : β → κ) (J : Finset ι) :=
  (L.card - size L c J) + size R e (J.biUnion (classNeighbors L N c e))

theorem take_whole (L : Finset α) (c : α → ι) (J : Finset ι) :
    Whole L (takeClasses L c J) c := by
  refine ⟨filter_subset _ _,?_⟩
  intro a _ b hb he ha
  exact mem_filter.mpr ⟨hb,he ▸ (mem_filter.mp ha).2⟩

theorem Whole.assemble (h : Whole L S c) : takeClasses L c (S.image c) = S := by
  ext a
  rw [takeClasses,mem_filter]
  constructor
  · rintro ⟨ha,hh⟩
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    exact h.2 u (h.1 hu) a ha he hu
  exact fun ha => ⟨h.1 ha,mem_image_of_mem _ ha⟩

theorem take_size (L : Finset α) (c : α → ι) (J : Finset ι) :
    (takeClasses L c J).card = size L c J := by
  have hh : (takeClasses L c J : Set α).MapsTo c J := fun _ ha => (mem_filter.mp ha).2
  rw [card_eq_sum_card_fiberwise hh,size]
  refine sum_congr rfl ?_
  intro i hi
  apply congrArg card
  ext a
  simp only [takeClasses,mem_filter,mem_part]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩

theorem Equitable.neighbor_classes (h : Equitable L R N c e) (J : Finset ι) :
    (takeClasses L c J).biUnion N =
      takeClasses R e (J.biUnion (classNeighbors L N c e)) := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,hb'⟩ := mem_biUnion.mp hb
    obtain ⟨haL,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.inside a haL hb',mem_biUnion.mpr
      ⟨c a,hc,mem_image_of_mem e (mem_biUnion.mpr ⟨a,mem_part.mpr ⟨haL,rfl⟩,hb'⟩)⟩⟩
  intro hb
  obtain ⟨hbR,hh⟩ := mem_filter.mp hb
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hh
  obtain ⟨v,hv,hve⟩ := mem_image.mp he
  obtain ⟨u,hu,hvu⟩ := mem_biUnion.mp hv
  have hvr := h.inside u (mem_part.mp hu).1 hvu
  have hp : 0 < rightDeg (part L c i) N b := by
    rw [← h.right _ hvr _ hbR hve i]
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,hvu⟩⟩
  obtain ⟨a,ha⟩ := card_pos.mp hp
  obtain ⟨ha',hba⟩ := mem_filter.mp ha
  obtain ⟨haL,hca⟩ := mem_part.mp ha'
  exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨haL,hca.symm ▸ hi⟩,hba⟩

theorem Equitable.value [DecidableEq α] (h : Equitable L R N c e) (J : Finset ι) :
    capacity L N (takeClasses L c J) = quotientCost L R N c e J := by
  rw [capacity,card_sdiff_of_subset (take_whole L c J).1,take_size,
    h.neighbor_classes,take_size,quotientCost]

theorem Equitable.quotient_min [DecidableEq α] (h : Equitable L R N c e) :
    ∃ J ⊆ L.image c, ∀ S ⊆ L,
      quotientCost L R N c e J ≤ capacity L N S ∧
      deficit N S ≤ size L c J - size R e (J.biUnion (classNeighbors L N c e)) := by
  obtain ⟨V,hv,hm⟩ := h.min_cut
  refine ⟨V.image c,image_mono c hv.1,?_⟩
  intro U hu
  obtain ⟨h1,h2⟩ := hm U hu
  rw [← h.value,hv.assemble,← take_size,← take_size,← h.neighbor_classes,hv.assemble]
  exact ⟨h1,h2⟩

end VCShadow.Hall
#print axioms VCShadow.Hall.Equitable.value
#print axioms VCShadow.Hall.Equitable.quotient_min
