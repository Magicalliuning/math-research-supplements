import BlockShatter

/-!
# A column bound for the outside tests

For an antichain of traces, those of size k = d-|T| are disjoint
from the k-shadow of the larger traces. A k-face with the fixed
outside part T then gives a distinct actual d-face.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {E T U V : Finset α} {d : ℕ}

theorem post_partition (hp : IsAC (traces E F)) (d : ℕ) (T : Finset α) :
    (posted d F E T \ upperPosts d F E T).card +
      (shadow (d-T.card) (upperPosts d F E T)).card ≤
      (shadow (d-T.card) (posted d F E T)).card := by
  let P := posted d F E T
  let G := upperPosts d F E T
  let k := d - T.card
  have hsub : G ⊆ P := filter_subset _ _
  have hP : P ⊆ traces E F := filter_subset _ _
  have he (U : Finset α) (hu : U ∈ P \ G) : U.card = k := by
    obtain ⟨hU,hno⟩ := mem_sdiff.mp hu
    have := (from_post hU).2.2.1
    have hn : ¬ d-T.card < U.card := fun h => hno (upper_iff.mpr ⟨hU,h⟩)
    unfold k
    omega
  have hleft : P \ G ⊆ shadow k P :=
    fun U hu => mem_shadow.mpr ⟨he _ hu,U,(mem_sdiff.mp hu).1,Subset.rfl⟩
  have hd : Disjoint (P \ G) (shadow k G) := by
    refine disjoint_left.mpr ?_
    intro U hu hh
    obtain ⟨_,B,hb,hub⟩ := mem_shadow.mp hh
    exact (mem_sdiff.mp hu).2 ((hp U (hP (mem_sdiff.mp hu).1) B
      (hP (hsub hb)) hub).symm ▸ hb)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hleft (shadow_mono hsub))

theorem slot_member (hv : F.vcDim ≤ d)
    (hv' : V ∈ shadow (d-T.card) (posted d F E T)) :
    V ∪ T ∈ slot d F E T ∧ E ∩ (V ∪ T) = V := by
  obtain ⟨hc,U,hu,hvu⟩ := mem_shadow.mp hv'
  obtain ⟨hue,hd,_,A,ha,hA⟩ := from_post hu
  have hve := hvu.trans hue
  have ht := post_size hv hu
  have hvt := disjoint_of_subset_left hve hd
  refine ⟨mem_filter.mpr ⟨mem_shadow.mpr ⟨?_,A,ha,
    (union_subset_union hvu Subset.rfl).trans hA⟩,?_⟩,?_⟩
  · rw [card_union_of_disjoint hvt,hc]
    omega
  · ext i
    have h1 : i ∈ V → i ∈ E := fun hi => hve hi
    have h2 : i ∈ E → i ∉ T := fun hi => disjoint_left.mp hd hi
    simp only [mem_sdiff,mem_union]
    tauto
  rw [inter_union_distrib_left,inter_eq_right.mpr hve,disjoint_iff_inter_eq_empty.mp hd,union_empty]

theorem post_bound (hp : IsAC (traces E F)) (hv : F.vcDim ≤ d)
    (hupper : (upperPosts d F E T).card ≤
      (shadow (d-T.card) (upperPosts d F E T)).card) :
    (posted d F E T).card ≤ (slot d F E T).card := by
  have h1 := post_partition hp d T
  have h2 := card_sdiff_add_card_eq_card
    (show upperPosts d F E T ⊆ posted d F E T from filter_subset _ _)
  have h3 : (shadow (d-T.card) (posted d F E T)).card ≤ (slot d F E T).card := by
    refine card_le_card_of_injOn (fun V => V ∪ T) (fun _ h => (slot_member hv h).1) ?_
    intro V hV W hW he
    exact (slot_member hv hV).2.symm.trans ((congrArg (E ∩ ·) he).trans (slot_member hv hW).2)
  omega

theorem swap_count [Fintype α] (d : ℕ) (F : Finset (Finset α)) (E : Finset α) :
    (∑ U ∈ traces E F, (charges (d-U.card) (fiber F E U)).card) =
    ∑ T : Finset α, (posted d F E T).card := by
  let c := fun U : Finset α => charges (d-U.card) (fiber F E U)
  have hc (U : Finset α) : (c U).card =
      ∑ T : Finset α, if T ∈ c U then 1 else 0 := by simp
  change (∑ U ∈ traces E F, (c U).card) = _
  simp_rw [hc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T _
  rw [← sum_filter]
  simp [posted,c]

theorem slot_count [Fintype α] (d : ℕ) (F : Finset (Finset α)) (E : Finset α) :
    (shadow d F).card = ∑ T : Finset α, (slot d F E T).card :=
  card_eq_sum_card_fiberwise (f := fun A => A \ E) fun _ _ => mem_univ _

end VCShadow.High
#print axioms VCShadow.High.post_bound
#print axioms VCShadow.High.swap_count
