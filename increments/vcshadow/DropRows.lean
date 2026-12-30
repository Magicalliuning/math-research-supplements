import BlockScope
import HighLink

/-!
# Deleting one coordinate on a specified collection of rows

A row can be shortened at x when its tail is in no other member.
On a minimal tight family its new size still exceeds the VC bound.
All of these shortenings may be done simultaneously, preserving
incomparability and the number of distinct members.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {A B T : Finset α} {d : ℕ}

def cost (F : Finset (Finset α)) := ∑ A ∈ F, A.card

def Free (F : Finset (Finset α)) (x : α) (A : Finset α) : Prop :=
  x ∈ A ∧ ∀ B ∈ F, A.erase x ⊆ B → B = A

structure Selection (F : Finset (Finset α)) (x : α) (G : Finset (Finset α)) : Prop where
  sub : G ⊆ F
  ne : G.Nonempty
  free : ∀ A ∈ G, Free F x A

def dropAt (x : α) (G : Finset (Finset α)) (A : Finset α) :=
  if A ∈ G then A.erase x else A

def lower (F : Finset (Finset α)) (x : α) (G : Finset (Finset α)) :=
  F.image (dropAt x G)

theorem drop_sub (x : α) (G : Finset (Finset α)) (A : Finset α) :
    dropAt x G A ⊆ A := by
  unfold dropAt
  split
  · exact erase_subset _ _
  exact Subset.rfl

theorem free_large (h : Free F x A) (ha : A ∈ F) (ht : Tight d F)
    (hd : 1 ≤ d) (hl : Large d F) : d+1 ≤ (A.erase x).card := by
  by_contra! hsmall
  have he : (A.erase x).card = d := by
    rw [card_erase_of_mem h.1] at hsmall ⊢
    have := hl _ ha
    omega
  have hm : A.erase x ∈ shadow d (F.erase A) := by
    rw [ht.erase_shadow hd hl ha]
    exact mem_shadow.mpr ⟨he,A,ha,erase_subset _ _⟩
  obtain ⟨_,C,hc,hsub⟩ := mem_shadow.mp hm
  exact (mem_erase.mp hc).1 (h.2 _ (mem_erase.mp hc).2 hsub)

theorem Selection.unique (h : Selection F x G) (hac : IsAC F)
    (ha : A ∈ F) (hb : B ∈ F) (hs : dropAt x G A ⊆ dropAt x G B) : A = B := by
  have hh := hs.trans (drop_sub _ _ _)
  by_cases hu : A ∈ G
  · rw [dropAt,if_pos hu] at hh
    exact ((h.free _ hu).2 _ hb hh).symm
  rw [dropAt,if_neg hu] at hh
  exact hac _ ha _ hb hh

theorem Selection.inj (h : Selection F x G) (hac : IsAC F) :
    Set.InjOn (dropAt x G) F :=
  fun _ ha _ hb he => h.unique hac ha hb he.subset

theorem Selection.count (h : Selection F x G) (hac : IsAC F) :
    (lower F x G).card = F.card := card_image_of_injOn (h.inj hac)

theorem Selection.ac (h : Selection F x G) (hac : IsAC F) : IsAC (lower F x G) := by
  intro U hu V hv hs
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
  exact congrArg _ (h.unique hac ha hb hs)

theorem Selection.large (h : Selection F x G) (ht : Tight d F) (hd : 1 ≤ d)
    (hl : Large d F) : Large d (lower F x G) := by
  intro U hu
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  unfold dropAt
  split
  · exact free_large (h.free _ ‹A ∈ G›) ha ht hd hl
  exact hl _ ha

theorem lower_support (F G : Finset (Finset α)) (x : α) :
    usedPoints (lower F x G) ⊆ usedPoints F := by
  intro i hi
  obtain ⟨U,hu,hU⟩ := mem_used.mp hi
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  exact in_used ha (drop_sub _ _ _ hU)

theorem lower_shadow (F G : Finset (Finset α)) (x : α) (d : ℕ) :
    shadow d (lower F x G) ⊆ shadow d F := by
  intro S hs
  obtain ⟨hc,U,hu,hsu⟩ := mem_shadow.mp hs
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  exact mem_shadow.mpr ⟨hc,A,ha,hsu.trans (drop_sub _ _ _)⟩

theorem Selection.cheaper (h : Selection F x G) (hac : IsAC F) :
    cost (lower F x G) < cost F := by
  unfold cost lower
  rw [sum_image (h.inj hac)]
  obtain ⟨A,ha⟩ := h.ne
  exact sum_lt_sum (fun _ _ => card_le_card (drop_sub _ _ _)) ⟨A,h.sub ha,
    by rw [dropAt,if_pos ha];exact card_erase_lt_of_mem (h.free _ ha).1⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Selection.large
#print axioms VCShadow.Descent.Selection.cheaper
