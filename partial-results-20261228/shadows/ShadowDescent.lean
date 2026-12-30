import ShadowSigns

/-!
# Descent of missing traces

The diagonal and adjacent off-diagonal identities below are finite
weighted versions of the ones used by Zhao and Ge, Sections 2 and 3.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d : ℕ} {F : Finset (Finset α)}
variable {w : α → ℚ} {c : ℚ}

structure Extremal (d : ℕ) (F : Finset (Finset α)) (w : α → ℚ) (c : ℚ) : Prop
    extends Balanced d F w c where
  ac : IsAC F
  vc : F.vcDim ≤ d
  bij : Function.Bijective (incidence d F)

variable {E B C T : Finset α} {y z i : α} {μ : F → ℚ}

theorem Extremal.dual (h : Extremal d F w c) (ht : T ∈ shadow d F) :
    ∃ μ : F → ℚ, Dual d F T μ :=
  of_incidence_surjective h.bij.2 ⟨T, ht⟩

theorem hull_of_nonzero (h : moment μ E ≠ 0) : InHull F E := by
  by_contra hn
  exact h (sum_eq_zero fun A _ => if_neg fun ha => hn ⟨_, A.property, ha⟩)

omit [DecidableEq α] in
theorem hull_sub (h : InHull F E) (ht : T ⊆ E) : InHull F T := by
  obtain ⟨A, ha, he⟩ := h
  exact ⟨A, ha, ht.trans he⟩

theorem subface (he : E ∈ shadow (d + 1) F) (hi : i ∈ E) :
    E.erase i ∈ shadow d F := by
  obtain ⟨hc, A, ha, he'⟩ := mem_shadow.mp he
  exact mem_shadow.mpr ⟨by rw [card_erase_of_mem hi, hc]; omega, A, ha,
    (erase_subset _ _).trans he'⟩

theorem subset_facet_iff (hb : B ⊆ E) (i : α) : B ⊆ E.erase i ↔ i ∉ B :=
  subset_erase.trans (and_iff_right hb)

variable [Fintype α]

theorem Extremal.unique (h : Extremal d F w c) (he : E ∈ shadow (d + 1) F)
    (hb : Missing d F E B) (hc : Missing d F E C) : B = C := by
  ext i
  by_cases hi : i ∈ E
  · obtain ⟨μ, hμ⟩ := h.dual (subface he hi)
    have hiff := (hμ.missing_iff h.toBalanced hb).symm.trans (hμ.missing_iff h.toBalanced hc)
    rw [subset_facet_iff hb.sub, subset_facet_iff hc.sub] at hiff
    exact not_iff_not.mp hiff
  · exact iff_of_false (fun hib => hi (hb.sub hib)) (fun hic => hi (hc.sub hic))

theorem Extremal.extension (h : Extremal d F w c) (ht : T ∈ shadow d F) :
    ∃ z ∉ T, insert z T ∈ shadow (d + 1) F ∧ ∃ C ⊆ T, Missing d F (insert z T) C := by
  obtain ⟨μ, hμ⟩ := h.dual ht
  have hc := hμ.size
  have hp := h.toBalanced.gap (S := T) (mem_shadow.mp ht).2 hc.le
  have he := h.toBalanced.moment_sum μ T
  rw [hμ.one, mul_one] at he
  by_contra hn
  apply hp.ne'
  rw [he]
  refine sum_eq_zero ?_
  intro z hz
  have hzt := (mem_sdiff.mp hz).2
  have hcard : (insert z T).card = d + 1 := by rw [card_insert_of_notMem hzt, hc]
  obtain ⟨C, hm⟩ := exists_missing h.vc hcard
  suffices hz0 : moment μ (insert z T) = 0 by rw [hz0, mul_zero]
  by_contra hne
  have hface := mem_shadow.mpr ⟨hcard, hull_of_nonzero hne⟩
  exact hn ⟨z, hzt, hface, C, (hμ.missing_iff h.toBalanced hm).mp hne, hm⟩

/-- If the off-diagonal contribution indexed by y vanishes, all
    the remaining contributions vanish, and conversely. -/
theorem Extremal.compatible (h : Extremal d F w c) (hi : i ∈ T)
    (hy : y ∉ T) (he : insert y T ∈ shadow (d + 1) F)
    (hb : Missing d F (insert y T) B) :
    i ∈ B ↔ ∀ z, z ∉ T → z ≠ y → ∀ C ⊆ T, Missing d F (insert z T) C → i ∈ C := by
  let U := (insert y T).erase i
  have hu : U ∈ shadow d F := subface he (mem_insert_of_mem hi)
  obtain ⟨μ, hμ⟩ := h.dual hu
  have hit : i ∉ U := notMem_erase _ _
  have hne : T ≠ U := fun eq => hit (eq ▸ hi)
  have htc : T.card = d := by
    have hh := hb.size
    rw [card_insert_of_notMem hy] at hh
    omega
  have hd : 1 ≤ d := by
    have hp := card_pos.mpr (show T.Nonempty from ⟨i, hi⟩)
    omega
  have heq := h.toBalanced.moment_sum μ T
  rw [hμ.values T htc, if_neg hne, mul_zero] at heq
  have hmem : y ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _, hy⟩
  have hsum := sum_erase_add (univ \ T) (fun z => w z * moment μ (insert z T)) hmem
  rw [← heq] at hsum
  have hnonpos : ∀ z ∈ (univ \ T).erase y, w z * moment μ (insert z T) ≤ 0 := by
    intro z hz
    obtain ⟨hzy, hzt'⟩ := mem_erase.mp hz
    have hzt := (mem_sdiff.mp hzt').2
    have hcard : (insert z T).card = d + 1 := by rw [card_insert_of_notMem hzt, htc]
    obtain ⟨C, hm⟩ := exists_missing h.vc hcard
    by_cases hct : C ⊆ U
    · have hp := hμ.missing_pos h.toBalanced hm hct
      have hcut : insert z T ∩ U = T.erase i := by
        ext j
        simp only [U, mem_inter, mem_insert, mem_erase]
        by_cases hj : j = y
        · subst j; simp [hy, Ne.symm hzy]
        · simp [hj, and_comm]
          exact fun _ hjt => Or.inr hjt
      have hc : d - (insert z T ∩ U).card = 1 := by
        rw [hcut, card_erase_of_mem hi, htc]
        omega
      rw [hc, pow_one, neg_one_mul, neg_pos] at hp
      exact (mul_neg_of_pos_of_neg (h.pos z) hp).le
    · rw [hμ.missing_zero h.toBalanced hm hct, mul_zero]
  have hziff := sum_eq_zero_iff_of_nonpos hnonpos
  have hzero : moment μ (insert y T) = 0 ↔ i ∈ B := by
    have he' := hμ.missing_iff h.toBalanced hb
    rw [show U = (insert y T).erase i from rfl, subset_facet_iff hb.sub] at he'
    exact not_iff_not.mp he'
  constructor
  · intro hib z hzt hzy C hct hm
    rw [hzero.mpr hib, mul_zero, add_zero] at hsum
    have hm0 := hziff.mp hsum z
      (mem_erase.mpr ⟨hzy, mem_sdiff.mpr ⟨mem_univ _, hzt⟩⟩)
    by_contra hni
    exact (hμ.missing_iff h.toBalanced hm).mpr
      (subset_erase.mpr ⟨hct.trans (subset_insert _ _), hni⟩)
      ((mul_eq_zero.mp hm0).resolve_left (h.pos z).ne')
  · intro hall
    have hv : ∑ z ∈ (univ \ T).erase y, w z * moment μ (insert z T) = 0 := by
      apply hziff.mpr
      intro z hz
      obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
      have hzt := (mem_sdiff.mp hz').2
      have hcard : (insert z T).card = d + 1 := by rw [card_insert_of_notMem hzt, htc]
      obtain ⟨C, hm⟩ := exists_missing h.vc hcard
      have hnot : ¬ C ⊆ U := by
        intro hcu
        have hct : C ⊆ T := by
          intro j hj
          rcases mem_insert.mp (hm.sub hj) with rfl | hjt
          · exact (mem_insert.mp (mem_erase.mp (hcu hj)).2).resolve_left hzy
          · exact hjt
        exact hit (hcu (hall z hzt hzy C hct hm))
      rw [hμ.missing_zero h.toBalanced hm hnot, mul_zero]
    rw [hv, zero_add] at hsum
    exact hzero.mp ((mul_eq_zero.mp hsum).resolve_left (h.pos y).ne')


theorem Extremal.descend (h : Extremal d F w c) (he : E ∈ shadow (d + 1) F)
    (hb : Missing d F E B) (hy : y ∈ B) :
    ∃ D ∈ shadow (d + 1) F, Missing d F D (B.erase y) := by
  let R := E.erase y
  have hyE := hb.sub hy
  have hr : R ∈ shadow d F := subface he hyE
  have hyr : y ∉ R := notMem_erase _ _
  have her : insert y R = E := insert_erase hyE
  obtain ⟨z, hz, hed, C, hc, hm⟩ := h.extension hr
  have hzy : z ≠ y := by
    intro hzy
    subst z
    rw [her] at hm
    have heq := h.unique he hb hm
    exact hyr (hc (heq ▸ hy))
  have he' : insert y R ∈ shadow (d + 1) F := her.symm ▸ he
  have hb' : Missing d F (insert y R) B := by rw [her]; exact hb
  refine ⟨insert z R, hed, ?_⟩
  have heq : B.erase y = C := by
    ext i
    constructor
    · intro hi
      have hiR : i ∈ R := erase_subset_erase y hb.sub hi
      exact (h.compatible hiR hyr he' hb').mp (mem_erase.mp hi).2 z hz hzy C hc hm
    · intro hi
      have hiR := hc hi
      refine mem_erase.mpr ⟨(mem_erase.mp hiR).1, ?_⟩
      apply (h.compatible hiR hyr he' hb').mpr
      intro u hu _ D hd hmd
      by_cases huz : u = z
      · subst u
        exact (h.unique hed hm hmd) ▸ hi
      · exact (h.compatible hiR hz hed hm).mp hi u hu huz D hd hmd
  rw [heq]
  exact hm

theorem Extremal.reduce_missing (h : Extremal d F w c)
    (he : E ∈ shadow (d + 1) F) (hb : Missing d F E B) {D : Finset α}
    (hd : D ⊆ B) : ∃ Y ∈ shadow (d + 1) F, Missing d F Y D := by
  generalize hk : B.card = k
  induction k using Nat.strong_induction_on generalizing E B with
  | h k ih =>
    by_cases hbd : B ⊆ D
    · exact ⟨E, he, (Subset.antisymm hbd hd) ▸ hb⟩
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr hbd
    obtain ⟨hib, hid⟩ := mem_sdiff.mp hi
    obtain ⟨Y, hy, hmy⟩ := h.descend he hb hib
    exact ih (B.erase i).card (by have := card_erase_add_one hib; omega) hy hmy
      (subset_erase.mpr ⟨hd, hid⟩) rfl

end VCShadow
