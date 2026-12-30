import FittedCut

/-!
# A complete layer one step below the VC bound

Suppose the traces on Q have maximum size m and include every m-set,
with |Q| = m + k and VC dimension at most k + 1. Each trace is
determined from above by avoiding just k or k+1 points. This gives
a count by two consecutive layers.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k m : ℕ} {Q E X D : Finset α}

theorem traces_pair_pattern (hq : Q.card = m+k) (he : E ⊆ Q) (hc : E.card = k+2)
    (hfull : Q.powersetCard m ⊆ traces Q F) {B : Finset α} (hb : B ⊆ E)
    (hsmall : B.card ≤ m) (hl : 2 ≤ B.card) :
    ∃ A ∈ F, E ∩ A = B := by
  have hd : Disjoint B (Q \ E) := disjoint_of_subset_left hb disjoint_sdiff
  have ht : m ≤ (B ∪ (Q \ E)).card := by
    rw [card_union_of_disjoint hd,card_sdiff_of_subset he]
    omega
  obtain ⟨U,hbu,hu,huc⟩ := exists_subsuperset_card_eq subset_union_left hsmall ht
  have huq : U ⊆ Q := hu.trans (union_subset (hb.trans he) sdiff_subset)
  obtain ⟨A,ha,heq⟩ := mem_image.mp (hfull (mem_powersetCard.mpr ⟨huq,huc⟩))
  refine ⟨A,ha,?_⟩
  have hA : E ∩ A = E ∩ U := by
    rw [← heq,← inter_assoc,inter_eq_left.mpr he]
  rw [hA]
  refine Subset.antisymm ?_ (subset_inter hb hbu)
  intro i hi
  obtain ⟨hie,hiu⟩ := mem_inter.mp hi
  exact (mem_union.mp (hu hiu)).resolve_right fun h => (mem_sdiff.mp h).2 hie

theorem shrink_avoidance (hq : Q.card = m+k) (hm : k+2 ≤ m)
    (hv : F.vcDim ≤ k+1) (hfull : Q.powersetCard m ⊆ traces Q F)
    (hx : X ∈ traces Q F) (hd : D ⊆ Q \ X) (hs : k+1 ≤ D.card) :
    ∃ T ⊆ D, T.card = k+1 ∧ ∀ A ∈ F, Disjoint T A → Disjoint D A := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases hs.eq_or_lt with he | hlt
    · exact ⟨D,Subset.rfl,he.symm,fun _ _ h => h⟩
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show k+2 ≤ D.card from hlt)
    obtain ⟨B,hB⟩ := exists_missing hv hc
    have huq : U ⊆ Q := hu.trans (hd.trans sdiff_subset)
    have hne : B.Nonempty := by
      obtain ⟨A,ha,hh⟩ := mem_image.mp hx
      by_contra! he
      apply hB.absent A ha
      rw [he]
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr fun i hi hia =>
        (mem_sdiff.mp (hd (hu hi))).2 (hh ▸ mem_inter.mpr ⟨huq hi,hia⟩)
    have hb := hB.sub
    have hbc : B.card = 1 := by
      have hp := card_pos.mpr hne
      have hle := card_le_card hb
      by_contra hn
      obtain ⟨A,ha,he⟩ := traces_pair_pattern hq huq hc hfull hb (by omega) (by omega)
      exact hB.absent A ha he
    obtain ⟨i,rfl⟩ := card_eq_one.mp hbc
    have hi := singleton_subset_iff.mp hb
    have hid := hu hi
    have hde := erase_ssubset hid
    obtain ⟨T,ht,htc,ht'⟩ := ih (D.erase i) hde (hde.1.trans hd)
      (by rw [card_erase_of_mem hid];omega)
    refine ⟨T,ht.trans hde.1,htc,?_⟩
    intro A ha hta
    have he := ht' A ha hta
    refine disjoint_left.mpr ?_
    intro j hj hja
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp he (mem_erase.mpr ⟨hn,hj⟩) hja
    subst j
    apply hB.absent A ha
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hi,hja⟩))
    intro z hz
    apply mem_singleton.mpr
    by_contra hn
    exact disjoint_left.mp he (mem_erase.mpr ⟨hn,hu (mem_inter.mp hz).1⟩) (mem_inter.mp hz).2

theorem two_layer_trace_bound (hq : Q.card = m+k) (hm : k+2 ≤ m)
    (hv : F.vcDim ≤ k+1) (hfull : Q.powersetCard m ⊆ traces Q F)
    (hmax : ∀ A ∈ F, (Q ∩ A).card ≤ m) :
    (traces Q F).card ≤ (Q.powersetCard k ∪ Q.powersetCard (k+1)).card := by
  classical
  have chooseT (X : Finset α) (hx : X ∈ traces Q F) :
      ∃ T ∈ Q.powersetCard k ∪ Q.powersetCard (k+1), T ⊆ Q \ X ∧
        ∀ A ∈ F, Disjoint T A → Q ∩ A ⊆ X := by
    have hxq : X ⊆ Q ∧ X.card ≤ m := by
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
      exact ⟨inter_subset_left,hmax A ha⟩
    have hc := card_sdiff_of_subset hxq.1
    have hh (A : Finset α) (hd : Disjoint (Q \ X) A) : Q ∩ A ⊆ X := by
      intro i hi
      by_contra hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩) (mem_inter.mp hi).2
    by_cases he : X.card = m
    · exact ⟨Q \ X,mem_union_left _ (mem_powersetCard.mpr ⟨sdiff_subset,by omega⟩),
        Subset.rfl,fun A _ => hh A⟩
    obtain ⟨T,ht,htc,hf⟩ := shrink_avoidance hq hm hv hfull hx
      (Subset.rfl : Q \ X ⊆ Q \ X) (by omega)
    exact ⟨T,mem_union_right _ (mem_powersetCard.mpr ⟨ht.trans sdiff_subset,htc⟩),
      ht,fun A ha hd => hh A (hf A ha hd)⟩
  choose! f hf hsub hdet using chooseT
  have le (X Y : Finset α) (hx : X ∈ traces Q F) (hy : Y ∈ traces Q F)
      (he : f X = f Y) : X ⊆ Y := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    apply hdet Y hy A ha
    rw [← he]
    exact disjoint_left.mpr fun i hi hia => (mem_sdiff.mp (hsub _ hx hi)).2
      (mem_inter.mpr ⟨(mem_sdiff.mp (hsub _ hx hi)).1,hia⟩)
  exact card_le_card_of_injOn f hf (fun X hx Y hy he =>
    Subset.antisymm (le X Y hx hy he) (le Y X hy hx he.symm))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.shrink_avoidance
#print axioms VCShadow.FieldProof.two_layer_trace_bound
