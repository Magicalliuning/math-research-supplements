import BlockStrict
import LastAll

/-!
# A strict shadow bound from a block meeting each member often

Allow different numbers of points in the block. When the traces form
an antichain, it suffices to separate traces of differing sizes up to
the smaller of d-1 and the smaller trace size minus two.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {E T U V A : Finset α} {d k : ℕ}

omit [Fintype α] in
theorem zero_bound (hv : F.vcDim ≤ 0) : F.card ≤ (shadow 0 F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A,ha⟩
  · simp
  have he : high 0 F = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro S hs
    obtain ⟨hsh,hc⟩ := mem_high.mp hs
    exact hc.not_ge (hsh.card_le_vcDim.trans hv)
  have hh := zero_pajor F
  rw [he,card_empty] at hh
  have := card_pos.mpr (show (shadow 0 F).Nonempty from
    ⟨∅,mem_shadow.mpr ⟨card_empty,A,ha,empty_subset _⟩⟩)
  omega

theorem separated_posts (hv : F.vcDim ≤ d) (hp : IsAC (traces E F))
    (hs : ∀ U ∈ traces E F, ∀ V ∈ traces E F, U.card < V.card →
      min (d-1) (U.card-2) ≤ (U \ V).card) : Affordable d F E := by
  intro T
  have hsub : upperPosts d F E T ⊆ traces E F := fun _ hu =>
    (post_iff.mp (upper_iff.mp hu).1).1
  have hc := upper_vc hv E T
  by_cases hk : d-T.card = 0
  · rw [hk] at hc ⊢
    exact zero_bound hc
  rcases (upperPosts d F E T).eq_empty_or_nonempty with he | hn
  · simp [he]
  have hl : Large (d-T.card) (upperPosts d F E T) := fun _ hu => (upper_iff.mp hu).2
  refine (last_distance_shadow (by omega) hn (hp.subfamily hsub) hc hl ?_).1
  intro U hu V hv' hlt
  exact le_trans (by have := hl _ hu;omega) (hs U (hsub hu) V (hsub hv') hlt)

theorem projected_antichain_strict (hd : 1 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hp : IsAC (traces E F))
    (hm : ∀ U ∈ traces E F, d ≤ U.card+2)
    (hs : ∀ U ∈ traces E F, ∀ V ∈ traces E F, U.card < V.card →
      min (d-1) (U.card-2) ≤ (U \ V).card)
    (ha : A ∈ F) (hi : (E ∩ A).Nonempty) (ho : (A \ E).Nonempty) :
    F.card < (shadow d F).card :=
  strict_cut hd hl hv hp ha hi ho (fun _ hu => fiber_bound hac hl (hm _ hu))
    (separated_posts hv hp hs)

theorem fixed_intersection_strict (hd : 1 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hk : 1 ≤ k) (hm : d ≤ k+2)
    (he : ∀ B ∈ F, (E ∩ B).card = k) (ha : A ∈ F) (ho : (A \ E).Nonempty) :
    F.card < (shadow d F).card := by
  have hu (U : Finset α) (hU : U ∈ traces E F) : U.card = k := by
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hU
    exact he B hb
  have hp : IsAC (traces E F) := fun U hU V hV hs =>
    eq_of_subset_of_card_le hs (by rw [hu U hU,hu V hV])
  refine projected_antichain_strict hd hac hv hl hp (fun U hU => by rw [hu U hU];exact hm)
    ?_ ha (card_pos.mp (by rw [he A ha];omega)) ho
  intro U hU V hV hlt
  rw [hu U hU,hu V hV] at hlt
  omega

end VCShadow.High
#print axioms VCShadow.High.projected_antichain_strict
#print axioms VCShadow.High.fixed_intersection_strict
