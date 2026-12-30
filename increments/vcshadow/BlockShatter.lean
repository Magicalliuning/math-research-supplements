import BlockSection

/-!
# Exchanging the order of two traces

A fixed outside test T collects the traces that charge it. Above the
cutoff d-|T| each fiber shatters T. A shattered set among these traces
can therefore be joined disjointly to T in the original family.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {E U V X T A S : Finset α} {d : ℕ}

def posted (d : ℕ) (F : Finset (Finset α)) (E T : Finset α) :=
  (traces E F).filter fun U => T ∈ charges (d-U.card) (fiber F E U)

def upperPosts (d : ℕ) (F : Finset (Finset α)) (E T : Finset α) :=
  (posted d F E T).filter fun U => d-T.card < U.card

def slot (d : ℕ) (F : Finset (Finset α)) (E T : Finset α) :=
  (shadow d F).filter fun A => A \ E = T

theorem post_iff : U ∈ posted d F E T ↔
    U ∈ traces E F ∧ T ∈ charges (d-U.card) (fiber F E U) := mem_filter

theorem upper_iff : U ∈ upperPosts d F E T ↔
    U ∈ posted d F E T ∧ d-T.card < U.card := mem_filter

theorem from_post (hu : U ∈ posted d F E T) :
    U ⊆ E ∧ Disjoint E T ∧ d ≤ U.card + T.card ∧ ∃ A ∈ F, U ∪ T ⊆ A := by
  have ht := (post_iff.mp hu).2
  obtain ⟨hc,X,hx,htx⟩ := charged ht
  obtain ⟨hs,_,ha⟩ := fiber_inside hx
  exact ⟨hs,charged_outside ht,by omega,_,ha,union_subset_union Subset.rfl htx⟩

theorem upper_shatters (hu : U ∈ upperPosts d F E T) : (fiber F E U).Shatters T := by
  obtain ⟨hu',hc⟩ := upper_iff.mp hu
  obtain ⟨hm,ht⟩ := post_iff.mp hu'
  rcases T.eq_empty_or_nonempty with rfl | hn
  · obtain ⟨A,ha⟩ := fiber_ne hm
    intro S hs
    exact ⟨A,ha,by rw [empty_inter,subset_empty.mp hs]⟩
  have hp := card_pos.mpr hn
  rcases mem_union.mp ht with hh | hh
  · have := (mem_shadow.mp hh).1
    omega
  exact (mem_high.mp hh).1

theorem joint_shattering (hs : (upperPosts d F E T).Shatters S) :
    Disjoint S T ∧ F.Shatters (S ∪ T) := by
  obtain ⟨U,hu,hsu⟩ := hs.exists_superset
  obtain ⟨hue,hd,_⟩ := from_post (upper_iff.mp hu).1
  have hse := hsu.trans hue
  refine ⟨disjoint_of_subset_left hse hd,?_⟩
  intro V hv
  obtain ⟨B,hb,hb'⟩ := hs (inter_subset_left : S ∩ V ⊆ S)
  obtain ⟨X,hx,hx'⟩ := upper_shatters hb (inter_subset_left : T ∩ V ⊆ T)
  obtain ⟨hbe,hd',hef⟩ := fiber_inside hx
  refine ⟨_,hef,?_⟩
  have h1 : S ∩ X = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hse hd')
  have h2 : T ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hbe hd).symm
  rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left,h1,h2,
    union_empty,empty_union,hb',hx',← union_inter_distrib_right,inter_eq_right.mpr hv]

theorem upper_vc (hv : F.vcDim ≤ d) (E T : Finset α) :
    (upperPosts d F E T).vcDim ≤ d-T.card := by
  apply vc_iff.mpr
  intro S hs
  obtain ⟨hd,hsh⟩ := joint_shattering hs
  have hle := hsh.card_le_vcDim.trans hv
  rw [card_union_of_disjoint hd] at hle
  omega

theorem post_size (hv : F.vcDim ≤ d) (hu : U ∈ posted d F E T) : T.card ≤ d := by
  rcases mem_union.mp (post_iff.mp hu).2 with hh | hh
  · have := (mem_shadow.mp hh).1
    omega
  have hsh := (mem_high.mp hh).1
  have hfull : F.Shatters T := by
    intro S hs
    obtain ⟨A,ha,he⟩ := hsh hs
    obtain ⟨huE,_,hF⟩ := fiber_inside ha
    have htu := disjoint_of_subset_left huE (from_post hu).2.1
    exact ⟨_,hF,by rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp htu.symm,empty_union,he]⟩
  exact hfull.card_le_vcDim.trans hv

end VCShadow.High
#print axioms VCShadow.High.joint_shattering
#print axioms VCShadow.High.upper_vc
