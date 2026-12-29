import SplitMoments

/-!
# Outside points separate two uniform ranks

When the bottom members all use a point outside the upper support, a
nonzero relation would shatter a bottom member of minimum intersection
with that support. Different bottom members may use different points.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {Q S : Finset α} {d b : ℕ} {μ ν : F → ℚ}

theorem split_zero_interior (hμ : AtSize (d+1) μ)
    (he : ∀ B : F, μ B ≠ 0 → ¬ B.val ⊆ Q)
    (hout : ∀ T : Finset α, T.card ≤ d → ¬ T ⊆ Q → moment μ T = 0)
    (hs : S ⊆ Q) (hsm : ∀ B : F, μ B ≠ 0 → S.card < (B.val ∩ Q).card) :
    moment μ S = 0 := by
  let V := univ \ Q
  have hdis : Disjoint S V := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hj).2 (hs hi)
  have hzero : cell μ S V = 0 := by
    refine sum_eq_zero ?_
    intro B _
    by_cases hz : μ B = 0
    · simp [hz]
    apply if_neg
    intro h
    apply he B hz
    intro i hi
    by_contra hn
    exact disjoint_left.mp h.2 (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hi
  refine (cell_no_higher μ hdis ?_).symm.trans hzero
  intro T hst ht
  have hsub : T ∩ Q ⊆ S := by
    intro i hi
    obtain ⟨hit,hiq⟩ := mem_inter.mp hi
    exact (mem_union.mp (ht hit)).resolve_right (fun hh => (mem_sdiff.mp hh).2 hiq)
  by_cases hc : T.card ≤ d
  · exact hout T hc fun htq => hst.2 (fun i hi => hsub (mem_inter.mpr ⟨hi,htq hi⟩))
  refine sum_eq_zero ?_
  intro B _
  by_cases hb : μ B = 0
  · simp [hb]
  apply if_neg
  intro htb
  have ha := hμ B hb
  have heq := eq_of_subset_of_card_le htb (by omega)
  rw [heq] at hsub
  exact (hsm _ hb).not_ge (card_le_card hsub)

theorem split_lower_zero (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hμ : AtSize (d+1) μ) (hν : AtSize b ν) (hb : d ≤ b)
    (he : ∀ B : F, μ B ≠ 0 → ¬ B.val ⊆ Q)
    (hi : ∀ B : F, ν B ≠ 0 → B.val ⊆ Q)
    (hz : ∀ T : Finset α, T.card = d → moment μ T + moment ν T = 0) :
    μ = 0 := by
  classical
  by_contra hn
  let L := univ.filter (fun A : F => μ A ≠ 0)
  have hne : L.Nonempty := by
    by_contra hh
    apply hn
    funext A
    by_contra ha
    exact hh ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨A,ha,hmin⟩ := L.exists_min_image (fun B => (B.val ∩ Q).card) hne
  have hnA := (mem_filter.mp ha).2
  have hc := hμ A hnA
  let U := A.val ∩ Q
  have hu : U.card ≤ d := by
    have hlt := card_lt_card (show U ⊂ A.val from
      ⟨inter_subset_left,fun hh => he _ hnA (hh.trans inter_subset_right)⟩)
    omega
  have htransfer (T : Finset α) (ht : T.card ≤ d) :=
    hμ.transfer hν (Nat.le_succ d) hb hz ht
  have hout (T : Finset α) (ht : T.card ≤ d) (hnt : ¬ T ⊆ Q) : moment μ T = 0 := by
    apply (htransfer T ht).mpr
    refine sum_eq_zero ?_
    intro B _
    by_cases hz' : ν B = 0
    · simp [hz']
    exact if_neg fun htb => hnt (htb.trans (hi _ hz'))
  have hproper (S : Finset α) (hs : S ⊆ U) (hsc : S.card < U.card) : moment μ S = 0 :=
    split_zero_interior hμ he hout (hs.trans inter_subset_right)
      (fun B hnB => hsc.trans_le (hmin B (mem_filter.mpr ⟨mem_univ _,hnB⟩)))
  have hma : moment μ A.val ≠ 0 := by rw [moment_member μ hac A];exact hnA
  have hmu : moment μ U ≠ 0 := by
    intro hz'
    have hm (T : Finset α) (ht : T ⊆ A.val) (htc : T.card < A.val.card) : moment μ T = 0 := by
      by_cases htq : T ⊆ Q
      · have hsu : T ⊆ U := subset_inter ht htq
        rcases (card_le_card hsu).eq_or_lt with heq | hlt
        · rwa [eq_of_subset_of_card_le hsu heq.ge]
        exact hproper T hsu hlt
      · exact hout T (by omega) htq
    have := (shatters_of_min_moment hma hm).card_le_vcDim.trans hv
    omega
  have hnu : moment ν U ≠ 0 := fun hh => hmu ((htransfer U hu).mpr hh)
  have hnup (T : Finset α) (ht : T ⊆ U) (htc : T.card < U.card) : moment ν T = 0 :=
    (htransfer T (by omega)).mp (hproper T ht htc)
  have hsh : F.Shatters A.val := by
    intro P hp
    by_cases hpq : P ⊆ Q
    · obtain ⟨B,hB,hb'⟩ := moment_trace_on_support hnu hnup (subset_inter hp hpq)
      refine ⟨B.val,B.property,?_⟩
      calc
        A.val ∩ B.val = (A.val ∩ Q) ∩ B.val := by
          rw [inter_assoc,inter_eq_right.mpr (hi B hB)]
        _ = P := hb'
    have hcell : cell μ P (A.val \ P) ≠ 0 := by
      rw [cell_formula_between μ _ _ disjoint_sdiff (by
        rw [union_sdiff_of_subset hp]
        exact fun T ht _ htc => hout T (by omega) (fun hh => hpq (ht.trans hh))),
        union_sdiff_of_subset hp]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hma
    by_contra hnot
    apply hcell
    refine sum_eq_zero ?_
    intro B _
    apply if_neg
    rintro ⟨hpb,hdis⟩
    apply hnot
    refine ⟨B.val,B.property,Subset.antisymm ?_ (subset_inter hp hpb)⟩
    intro i hi'
    by_contra hni
    exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨(mem_inter.mp hi').1,hni⟩) (mem_inter.mp hi').2
  have := hsh.card_le_vcDim.trans hv
  omega

end VCShadow
#print axioms VCShadow.split_lower_zero
