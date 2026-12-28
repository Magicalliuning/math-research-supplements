import ShadowObstruction

/-!
# A conditional shattered set forced by a low-order gap

For some member A containing S the link at S shatters a set outside A
of size strictly larger than d - |S|. This is obtained by cancelling
the mass at the empty trace, not by assuming a dimension drop on links.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}
variable {S T : Finset α} {μ : F → ℚ}

def starAt (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter (fun A => S ⊆ A)

theorem LowGap.nonconstant (h : LowGap d F S μ) (hsize : Large d F) :
    ∃ A : F, S ⊆ A.val ∧ μ A ≠ moment μ S := by
  obtain ⟨B, hb, hsb⟩ := h.exists_member
  have hc := hsize _ hb
  have hlt := h.2.1
  obtain ⟨i, hi⟩ := card_pos.mp
    (show 0 < (B \ S).card by rw [card_sdiff_of_subset hsb]; omega)
  obtain ⟨hib, hiS⟩ := mem_sdiff.mp hi
  have hsub : S ⊂ insert i S :=
    ⟨subset_insert _ _, fun hs => hiS (hs (mem_insert_self _ _))⟩
  have hz := h.2.2.2 (insert i S) hsub (by rw [card_insert_of_notMem hiS]; omega)
  let G := univ.filter (fun A : F => insert i S ⊆ A.val)
  have hne : G.Nonempty := ⟨⟨B,hb⟩, mem_filter.mpr
    ⟨mem_univ _, insert_subset_iff.mpr ⟨hib, hsb⟩⟩⟩
  by_contra! heq
  unfold moment at hz
  rw [← sum_filter] at hz
  have hsum : ∑ A ∈ G, μ A = ∑ _A ∈ G, moment μ S :=
    sum_congr rfl fun A ha => heq A ((subset_insert i S).trans (mem_filter.mp ha).2)
  rw [sum_const, nsmul_eq_mul] at hsum
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne') h.2.2.1
    (hsum.symm.trans hz)

theorem shatters_star_of_min {ν : F → ℚ}
    (hsupp : ∀ A : F, ¬ S ⊆ A.val → ν A = 0) (ht : moment ν T ≠ 0)
    (hmin : ∀ U ⊆ T, U.card < T.card → moment ν U = 0) :
    (starAt S F).Shatters T := by
  intro P hp
  have hu := union_sdiff_of_subset hp
  have hne : cell ν P (T \ P) ≠ 0 := by
    rw [cell_formula ν P _ disjoint_sdiff (by rw [hu]; exact hmin), hu]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht
  by_contra hn
  apply hne
  refine sum_eq_zero ?_
  intro A _
  by_cases hs : S ⊆ A.val
  · apply if_neg
    rintro ⟨hpa, hd⟩
    apply hn
    refine ⟨A.val, mem_filter.mpr ⟨A.property, hs⟩,
      Subset.antisymm ?_ (subset_inter hp hpa)⟩
    intro i hi
    by_contra hnot
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hnot⟩)
      (mem_inter.mp hi).2
  · simp [hsupp A hs]

variable [Fintype α]

theorem LowGap.away (h : LowGap d F S μ) (hac : IsAC F)
    (A : F) (hsa : S ⊆ A.val) (hneq : μ A ≠ moment μ S) :
    ∃ T : Finset α, Disjoint T A.val ∧ d < S.card + T.card ∧ (starAt S F).Shatters T := by
  classical
  let ν := fun B : F => restrictTo S μ B - if A = B then moment μ S else 0
  have hsupp (B : F) (hn : ¬ S ⊆ B.val) : ν B = 0 := by
    have hne : A ≠ B := fun he => hn (he ▸ hsa)
    simp [ν, restrictTo, hn, hne]
  have hnon : ν A ≠ 0 := by simpa [ν, restrictTo, hsa, sub_eq_zero] using hneq
  let R := univ \ A.val
  have hlow (U : Finset α) (hu : U ⊆ R) (hc : S.card + U.card ≤ d) : moment ν U = 0 := by
    unfold ν
    rw [moment_sub_point, moment_restrictTo]
    rcases U.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨i, hi⟩ := hne
    have hia := (mem_sdiff.mp (hu hi)).2
    have hsub : S ⊂ S ∪ U :=
      ⟨subset_union_left, fun h' => hia (hsa (h' (mem_union_right _ hi)))⟩
    rw [if_neg (show ¬ U ⊆ A.val from fun h' => hia (h' hi)), sub_zero]
    exact h.2.2.2 _ hsub ((card_union_le _ _).trans hc)
  let C := R.powerset.filter (fun U => moment ν U ≠ 0)
  have hne : C.Nonempty := by
    by_contra hn
    have hz (U : Finset α) (hu : U ⊆ R) : moment ν U = 0 := by
      by_contra hne'
      exact hn ⟨U, mem_filter.mpr ⟨mem_powerset.mpr hu, hne'⟩⟩
    apply hnon
    rw [← cell_complement ν hac A]
    change cell ν ∅ R = 0
    rw [cell_formula ν _ _ (by simp) (by
      rw [empty_union]
      exact fun U hu _ => hz U hu),
      empty_union, hz R Subset.rfl, mul_zero]
  obtain ⟨T, ht, hmin⟩ := C.exists_min_image card hne
  obtain ⟨htr', hnt⟩ := mem_filter.mp ht
  have htr := mem_powerset.mp htr'
  refine ⟨T, (subset_sdiff.mp htr).2, lt_of_not_ge (fun hle => hnt (hlow T htr hle)),
    shatters_star_of_min hsupp hnt ?_⟩
  intro U hut hc
  by_contra hn
  exact hc.not_ge (hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hut.trans htr), hn⟩))

theorem LowGap.witness (h : LowGap d F S μ) (hac : IsAC F)
    (hsize : Large d F) (hvc : F.vcDim ≤ d) :
    ∃ A ∈ F, S ⊆ A ∧ ∃ T : Finset α,
      Disjoint T A ∧ d < S.card + T.card ∧ T.card ≤ d ∧ (starAt S F).Shatters T := by
  obtain ⟨A, ha, hne⟩ := h.nonconstant hsize
  obtain ⟨T, hd, hc, hsh⟩ := h.away hac A ha hne
  exact ⟨A.val, A.property, ha, T, hd, hc, hsh.card_le_vcDim.trans
    (subfamily_vc hvc (filter_subset _ _)), hsh⟩

theorem failure_forces_gap (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ G ⊆ F, Tight d G ∧ ¬ InternalVC d G ∧
      ∃ S : Finset α, ∃ μ : G → ℚ, LowGap d G S μ ∧
        (∀ A : G, ¬ S ⊆ A.val → μ A = 0) ∧
        ∃ A ∈ G, S ⊆ A ∧ ∃ T : Finset α,
          Disjoint T A ∧ d < S.card + T.card ∧ T.card ≤ d ∧ (starAt S G).Shatters T := by
  obtain ⟨G, hgf, ht⟩ := exists_tight hd hne hsize hbad
  have hc := hac.subfamily hgf
  have hv := subfamily_vc hvc hgf
  have hs := hsize.subfamily hgf
  have hnG : ¬ Layer d G := by
    rintro ⟨r, Q, hr, hq, hg⟩
    exact hn ⟨r, Q, hr, hq, eq_of_layer_subset hac hvc hr hq (hg ▸ hgf)⟩
  have hng : ¬ NoGap d G :=
    fun h => hnG ((noGap_shadow hd ht.nonempty hc hv hs h).2.mp ht.equal)
  unfold NoGap at hng
  push Not at hng
  obtain ⟨S, μ, hm⟩ := hng
  exact ⟨G, hgf, ht, fun hin =>
    hnG ((internal_shadow hd ht.nonempty hc hv hs hin).2.mp ht.equal), S, restrictTo S μ,
    hm.restrict, fun A hnot => if_neg hnot, hm.restrict.witness hc hs hv⟩

end VCShadow
