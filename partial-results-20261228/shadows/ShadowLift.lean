import ShadowLocal
import Mathlib.Data.Finset.Max

/-!
# Lowering members to a specified rank

An r-subset of X receives equal weight from X, normalized so that the
inclusion moments of order d do not change. We only need a VC bound
inside each single member at its own rank.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d r : ℕ} {F : Finset (Finset α)}
variable {X S A : Finset α}

def InHull (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∃ B ∈ F, X ⊆ B

def InternalVC (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ S ⊆ A, (shadow A.card F).Shatters S → S.card ≤ d

theorem fibre_card (h : InHull F X) (hsx : S ⊆ X) (r : ℕ) (hsr : S.card ≤ r) :
    (univ.filter (fun T : shadow r F => S ⊆ T.val ∧ T.val ⊆ X)).card =
      (X.card - S.card).choose (r - S.card) := by
  · rw [← card_sdiff_of_subset hsx, ← card_powersetCard]
    refine card_bij (fun T _ => T.val \ S) ?_ ?_ ?_
    · intro T ht
      obtain ⟨_, hst, htx⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left S htx, by
        rw [card_sdiff_of_subset hst, (mem_shadow.mp T.property).1]⟩
    · intro T ht U hu he
      apply Subtype.ext
      rw [← union_sdiff_of_subset (mem_filter.mp ht).2.1, he,
        union_sdiff_of_subset (mem_filter.mp hu).2.1]
    · intro Y hy
      obtain ⟨hyx, hyc⟩ := mem_powersetCard.mp hy
      obtain ⟨B, hb, hxb⟩ := h
      have hdis := (subset_sdiff.mp hyx).2.symm
      have hsub := union_subset hsx (hyx.trans sdiff_subset)
      have hcard : (S ∪ Y).card = r := by
        rw [card_union_of_disjoint hdis]
        omega
      refine ⟨⟨S ∪ Y, mem_shadow.mpr ⟨hcard, B, hb, hsub.trans hxb⟩⟩,
        mem_filter.mpr ⟨mem_univ _, subset_union_left, hsub⟩, ?_⟩
      exact (union_sdiff_left S Y).trans (sdiff_eq_self_of_disjoint hdis.symm)

def lowerRow (d r : ℕ) (F : Finset (Finset α)) (X : Finset α)
    (q : ℚ) (T : shadow r F) : ℚ :=
  if T.val ⊆ X then q / ((X.card - d).choose (r - d) : ℚ) else 0

theorem lowerRow_moment (h : InHull F X) (hdr : d ≤ r)
    {q : ℚ} (hr : r ≤ X.card ∨ q = 0) (hs : S.card = d) :
    moment (lowerRow d r F X q) S = if S ⊆ X then q else 0 := by
  rcases hr with hr | rfl
  · unfold moment lowerRow
    by_cases hsx : S ⊆ X
    · rw [if_pos hsx]
      have hi (T : shadow r F) :
          (if S ⊆ T.val then (if T.val ⊆ X then q / ((X.card - d).choose (r - d) : ℚ)
            else 0) else 0) =
          (if S ⊆ T.val ∧ T.val ⊆ X then q / ((X.card - d).choose (r - d) : ℚ)
            else 0) := by
        by_cases hst : S ⊆ T.val <;> simp [hst]
      simp_rw [hi]
      rw [← sum_filter, sum_const, nsmul_eq_mul, fibre_card h hsx r (by omega), hs]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    · rw [if_neg hsx]
      refine sum_eq_zero ?_
      intro T _
      by_cases hst : S ⊆ T.val
      · simp [hst, show ¬ T.val ⊆ X from fun htx => hsx (hst.trans htx)]
      · simp [hst]
  · simp [moment, lowerRow]

def lowerFamily (d r : ℕ) (μ : F → ℚ) (T : shadow r F) : ℚ :=
  ∑ B : F, lowerRow d r F B.val (μ B) T

theorem lowerFamily_moment {μ : F → ℚ} (hdr : d ≤ r)
    (hsupp : ∀ B : F, B.val.card < r → μ B = 0) (hs : S.card = d) :
    moment (lowerFamily d r μ) S = moment μ S := by
  unfold moment lowerFamily
  simp_rw [show ∀ T : shadow r F,
    (if S ⊆ T.val then ∑ B : F, lowerRow d r F B.val (μ B) T else 0) =
      ∑ B : F, if S ⊆ T.val then lowerRow d r F B.val (μ B) T else 0 from
        fun T => by by_cases ht : S ⊆ T.val <;> simp [ht]]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro B _
  exact lowerRow_moment (F := F) (X := B.val) ⟨_, B.property, Subset.rfl⟩ hdr
    (or_iff_not_imp_left.mpr fun h => hsupp B (lt_of_not_ge h)) hs

theorem lowerFamily_at_member (hac : IsAC F) (μ : F → ℚ) (A : F)
    (ha : A.val ∈ shadow A.val.card F) :
    lowerFamily d A.val.card μ ⟨A.val, ha⟩ = μ A := by
  unfold lowerFamily
  rw [sum_eq_single A]
  · simp [lowerRow]
  · intro B _ hne
    exact if_neg fun h => hne (Subtype.ext (hac _ A.property _ B.property h).symm)
  · intro h
    exact (h (mem_univ _)).elim

variable [Fintype α]

theorem uniform_moments {ν : shadow r F → ℚ} (hdr : d ≤ r)
    (hz : ∀ T : Finset α, T.card = d → moment ν T = 0)
    (T : Finset α) (ht : T.card ≤ d) : moment ν T = 0 := by
  generalize hk : d - T.card = k
  induction k using Nat.strong_induction_on generalizing T with
  | h k ih =>
    rcases ht.eq_or_lt with he | hlt
    · exact hz T he
    have hdiv : ((r - T.card : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw (U : Finset α) (hu : U ∈ shadow r F) (htu : T ⊆ U) :
        (∑ _i ∈ U \ T, (1 : ℚ) / ((r - T.card : ℕ) : ℚ)) = 1 := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset htu, (mem_shadow.mp hu).1,
        mul_div_cancel₀ _ hdiv]
    rw [moment_from_link ν T _ hw]
    refine sum_eq_zero ?_
    intro i hi
    have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
    rw [ih (d - (insert i T).card) (by omega) (insert i T) (by omega) rfl, mul_zero]

theorem internal_zero {ν : shadow A.card F → ℚ} (hin : InternalVC d F)
    (ha : A ∈ F) (hdr : d ≤ A.card)
    (hz : ∀ T : Finset α, T.card = d → moment ν T = 0) :
    moment ν A = 0 := by
  suffices hh : ∀ S ⊆ A, moment ν S = 0 from hh _ Subset.rfl
  intro S hs
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_contra hne
    have hsh := shatters_of_min_moment hne
      (fun U hus hu => ih U.card (by omega) U (hus.trans hs) rfl)
    exact hne (uniform_moments hdr hz S (hin A ha S hs hsh))

omit [Fintype α] in
theorem shadow_ac (r : ℕ) (F : Finset (Finset α)) : IsAC (shadow r F) := by
  intro U hu V hv huv
  exact eq_of_subset_of_card_le huv (by
    rw [(mem_shadow.mp hu).1, (mem_shadow.mp hv).1])

omit [Fintype α] in
theorem moment_sub (μ ν : F → ℚ) (S : Finset α) :
    moment (μ - ν) S = moment μ S - moment ν S := by
  unfold moment
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun A _ => by by_cases h : S ⊆ A.val <;> simp [h])

/-- Identifying an individual coefficient does not need any moments below rank d. -/
theorem isolate_member (hac : IsAC F) (hsize : Large d F)
    (hin : InternalVC d F) (μ : F → ℚ) (A : F)
    (hsupp : ∀ B : F, B.val.card < A.val.card → μ B = 0)
    (ν : shadow A.val.card F → ℚ)
    (hmatch : ∀ T : Finset α, T.card = d → moment μ T = moment ν T)
    (ha : A.val ∈ shadow A.val.card F) : μ A = ν ⟨A.val, ha⟩ := by
  have hdr : d ≤ A.val.card := Nat.le_of_succ_le (hsize _ A.property)
  let ρ := lowerFamily d A.val.card μ - ν
  have hz : ∀ T : Finset α, T.card = d → moment ρ T = 0 := by
    intro T ht
    unfold ρ
    rw [moment_sub, lowerFamily_moment hdr hsupp ht, hmatch T ht, sub_self]
  have h0 := internal_zero hin A.property hdr hz
  have hzA : ρ ⟨A.val, ha⟩ = 0 :=
    (moment_member ρ (shadow_ac _ _) ⟨A.val, ha⟩).symm.trans h0
  unfold ρ at hzA
  rw [Pi.sub_apply, lowerFamily_at_member hac, sub_eq_zero] at hzA
  exact hzA

theorem internal_injective (hac : IsAC F) (hsize : Large d F) (hin : InternalVC d F) :
    Function.Injective (incidence d F) := by
  intro μ ν he
  let ρ := μ - ν
  have hρ : incidence d F ρ = 0 := by unfold ρ; rw [map_sub, he, sub_self]
  suffices hz : ρ = 0 from sub_eq_zero.mp hz
  funext A
  generalize hk : A.val.card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have hs (B : F) (hb : B.val.card < A.val.card) : ρ B = 0 :=
      ih B.val.card (by omega) B rfl
    have ha : A.val ∈ shadow A.val.card F :=
      mem_shadow.mpr ⟨rfl, A.val, A.property, Subset.rfl⟩
    exact isolate_member hac hsize hin ρ A hs 0
      (fun T ht => (exact_moments_zero hρ T ht).trans (by simp [moment])) ha

theorem internal_shadow_bound (hac : IsAC F) (hsize : Large d F)
    (hin : InternalVC d F) : F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (internal_injective hac hsize hin)

def row (d : ℕ) (F : Finset (Finset α)) (X : Finset α)
    (T : shadow d F) : ℚ := if T.val ⊆ X then 1 else 0

omit [Fintype α] in
theorem matches_row (hx : InHull F X) {μ : F → ℚ} (he : incidence d F μ = row d F X)
    (T : Finset α) (ht : T.card = d) :
    moment μ T = if T ⊆ X then 1 else 0 := by
  by_cases ht' : T ∈ shadow d F
  · exact congrFun he ⟨T, ht'⟩
  · obtain ⟨B, hb, hxb⟩ := hx
    have hn : ¬T ⊆ X :=
      fun h => ht' (mem_shadow.mpr ⟨ht, B, hb, h.trans hxb⟩)
    rw [if_neg hn]
    exact sum_eq_zero fun A _ =>
      if_neg fun h => ht' (mem_shadow.mpr ⟨ht, A.val, A.property, h⟩)

/-- A deletion from a largest member cannot use any shorter row in its
    expansion in the incidence basis. -/
theorem deletion_no_shorter (hac : IsAC F) (hsize : Large d F)
    (hin : InternalVC d F) (B : F) (i : α) {μ : F → ℚ}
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
    have hn : ¬ A.val ⊆ B.val.erase i := by
      intro h
      have eq := hac _ A.property _ B.property (h.trans (erase_subset _ _))
      exact hlt.ne (congrArg Finset.card eq)
    have ha : A.val ∈ shadow A.val.card F :=
      mem_shadow.mpr ⟨rfl, A.val, A.property, Subset.rfl⟩
    have hdr := Nat.le_of_succ_le (hsize _ A.property)
    rw [isolate_member hac hsize hin μ A hs (lowerRow d A.val.card F (B.val.erase i) 1)
      (fun T ht => (matches_row hx he T ht).trans
        (lowerRow_moment hx hdr (Or.inl hle) ht).symm) ha]
    exact if_neg hn

end VCShadow
