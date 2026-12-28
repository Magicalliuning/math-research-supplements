import ShadowOutsideRank

/-!
# Equality under the exterior tests for single deletions
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
variable {d p : ℕ} {μ : F → ℚ}

theorem EitherPlus.no_shorter (h : EitherPlus d F) (hac : IsAC F)
    (hsize : Large d F) (hvc : F.vcDim ≤ d) (B : F) (i : α)
    (he : incidence d F μ = row d F (B.val.erase i))
    (A : F) (hlt : A.val.card < B.val.card) : μ A = 0 := by
  generalize hk : A.val.card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have hs (C : F) (hc : C.val.card < A.val.card) : μ C = 0 :=
      ih C.val.card (by omega) C (by omega) rfl
    have hx : InHull F (B.val.erase i) := ⟨B.val, B.property, erase_subset _ _⟩
    have hle : A.val.card ≤ (B.val.erase i).card := by
      by_cases hi : i ∈ B.val
      · rw [card_erase_of_mem hi]; omega
      · rw [erase_eq_of_notMem hi]; omega
    have ha : A.val ∈ shadow A.val.card F :=
      mem_shadow.mpr ⟨rfl, A.val, A.property, Subset.rfl⟩
    have hnot : ¬ A.val ⊆ B.val.erase i :=
      fun hsub => row_no_original hac B.property hlt (erase_subset _ _)
        ⟨A.val, ha⟩ hsub A.property
    have hdr := Nat.le_of_succ_le (hsize _ A.property)
    let g := lowerRow d A.val.card F (B.val.erase i) 1
    let ν := lowerFamily d A.val.card μ - g
    have hz (T : Finset α) (ht : T.card = d) : moment ν T = 0 := by
      unfold ν g
      rw [moment_sub, lowerFamily_moment hdr hs ht, matches_row hx he T ht,
        lowerRow_moment hx hdr (Or.inl hle) ht, sub_self]
    have htest : InsideAt d F A.val ∨ ∑ R ∈ residual F A.val.card, ν R * ν R = 0 := by
      rcases h _ A.property with hi | ho
      · exact Or.inl hi
      right
      have h1 := residual_dot_family hac hdr (plus_to_weak ho) μ ν hz
      have h2 := residual_dot_zero (d := d) ν 1
        (row_no_original hac B.property hlt (erase_subset i _))
        ((ho _ B.property hlt i).test hdr ν hz)
      calc
        _ = ∑ R ∈ residual F A.val.card,
            (ν R * lowerFamily d A.val.card μ R - ν R * g R) :=
          sum_congr rfl fun R _ => by rw [← mul_sub]; rfl
        _ = 0 := by rw [sum_sub_distrib, h1, show ∑ R ∈ residual F A.val.card,
          ν R * g R = 0 from h2, sub_zero]
    have hm := either_zero hvc htest hdr hz
    have hzA : ν ⟨A.val, ha⟩ = 0 :=
      (moment_member ν (shadow_ac _ _) ⟨A.val, ha⟩).symm.trans hm
    unfold ν at hzA
    rw [Pi.sub_apply, lowerFamily_at_member hac,
        show g ⟨A.val, ha⟩ = 0 from if_neg hnot, sub_zero] at hzA
    exact hzA

theorem Tight.plus_uniform (ht : Tight d F) (hac : IsAC F) (hsize : Large d F)
    (hvc : F.vcDim ≤ d) (h : EitherPlus d F) : ∃ p : ℕ, ∀ A ∈ F, A.card = p := by
  have hsur : Function.Surjective (incidence d F) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d F) ?_).mp (h.weak.injective hac hsize hvc)
    simpa only [Module.finrank_pi, Fintype.card_coe] using ht.equal
  obtain ⟨B, hb, hmax⟩ := F.exists_max_image card ht.nonempty
  let G := F.filter (fun A => A.card = B.card)
  have hgf : G ⊆ F := filter_subset _ _
  have hne : G.Nonempty := ⟨B, mem_filter.mpr ⟨hb, rfl⟩⟩
  have hc : ClosedAtOne d F G := by
    intro C hcg i
    obtain ⟨hcf, hcb⟩ := mem_filter.mp hcg
    obtain ⟨μ, hμ⟩ := hsur (row d F (C.erase i))
    rw [← hμ, incidence_as_sum]
    refine Submodule.sum_mem _ ?_
    intro A _
    by_cases heq : A.val.card = B.card
    · exact Submodule.smul_mem _ _ (row_mem (mem_filter.mpr ⟨A.property, heq⟩))
    · have hlt : A.val.card < C.card := by
        have ha := hmax _ A.property
        omega
      have hz := h.no_shorter hac hsize hvc ⟨C, hcf⟩ i hμ A hlt
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
  have hfg : F ⊆ G := by
    by_contra hn
    exact (ht.strict G ⟨hgf, hn⟩ hne).not_ge (hc.shadow_le hgf)
  exact ⟨B.card, fun _ ha => (mem_filter.mp (hfg ha)).2⟩

theorem either_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (h : EitherPlus d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨either_inequality h.weak hac hsize hvc, ?_, layer_eq_card⟩
  intro he
  obtain ⟨G,hgf,ht⟩ := exists_tight hd hne hsize he.ge
  have hc := hac.subfamily hgf
  have hv := subfamily_vc hvc hgf
  have hs := hsize.subfamily hgf
  obtain ⟨p,hp⟩ := ht.plus_uniform hc hs hv (h.subfamily hgf)
  obtain ⟨r,Q,hr,hq,hg⟩ := (uniform_shadow hd ht.nonempty hc hv hs hp).2.mp ht.equal
  exact ⟨r,Q,hr,hq,eq_of_layer_subset hac hvc hr hq (hg ▸ hgf)⟩

theorem mixed_upper_shadow {Q : Finset α} (hs : ∀ B ∈ F, B ⊆ Q)
    (hlevels : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (Q \ B).card < d)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  apply either_shadow hd hne hac hvc hsize
  intro A ha
  right
  intro B hb hlt i
  apply outside_of_few hs
  have hh := hlevels A ha B hb hlt
  rw [card_sdiff_of_subset (hs B hb)] at hh
  rw [card_sdiff_of_subset ((erase_subset i B).trans (hs B hb))]
  by_cases hi : i ∈ B
  · rw [card_erase_of_mem hi]; omega
  · rw [erase_eq_of_notMem hi]; omega

theorem short_ground_shadow {Q : Finset α} (hs : ∀ B ∈ F, B ⊆ Q)
    (hq : Q.card ≤ 2*d+1) (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine mixed_upper_shadow hs ?_ hd hne hac hvc hsize
  intro A ha B hb hlt
  have := hsize A ha
  rw [card_sdiff_of_subset (hs B hb)]
  omega

end VCShadow
