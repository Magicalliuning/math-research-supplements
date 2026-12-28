import ShadowLift

/-!
# Dual weights for an exact shadow basis

The equal-weight hypothesis is explicit throughout this module.
Weights of individual points may vary. All operations use rational numbers.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d : ℕ}
variable {F : Finset (Finset α)} {w : α → ℚ} {c : ℚ} {T P N S : Finset α}

structure Balanced (d : ℕ) (F : Finset (Finset α)) (w : α → ℚ) (c : ℚ) : Prop where
  large : Large d F
  pos : ∀ i, 0 < w i
  total : ∀ A ∈ F, ∑ i ∈ A, w i = c

structure Dual (d : ℕ) (F : Finset (Finset α)) (T : Finset α) (μ : F → ℚ) : Prop where
  face : T ∈ shadow d F
  values : ∀ S : Finset α, S.card = d → moment μ S = if S = T then 1 else 0

variable {μ : F → ℚ}

theorem Dual.size (h : Dual d F T μ) : T.card = d := (mem_shadow.mp h.face).1

theorem Dual.one (h : Dual d F T μ) : moment μ T = 1 := by
  simpa using h.values T h.size

theorem of_incidence_surjective (h : Function.Surjective (incidence d F)) (T : shadow d F) :
    ∃ μ : F → ℚ, Dual d F T.val μ := by
  obtain ⟨μ, hμ⟩ := h (fun S => if S.val = T.val then 1 else 0)
  refine ⟨μ, T.property, ?_⟩
  intro S hs
  by_cases hmem : S ∈ shadow d F
  · exact congrFun hμ ⟨S, hmem⟩
  · have hne : S ≠ T.val := fun he => hmem (he.symm ▸ T.property)
    rw [if_neg hne]
    exact sum_eq_zero fun A _ =>
      if_neg fun hsa => hmem (mem_shadow.mpr ⟨hs, A.val, A.property, hsa⟩)

theorem Balanced.remainder (h : Balanced d F w c) {A : Finset α}
    (ha : A ∈ F) (hs : S ⊆ A) :
    ∑ i ∈ A \ S, w i = c - ∑ i ∈ S, w i :=
  eq_sub_of_add_eq ((sum_sdiff hs).trans (h.total A ha))

theorem Balanced.gap (h : Balanced d F w c) (hs : InHull F S) (hc : S.card ≤ d) :
    0 < c - ∑ i ∈ S, w i := by
  obtain ⟨A, ha, hsa⟩ := hs
  have hlarge := h.large _ ha
  rw [← h.remainder ha hsa]
  exact sum_pos (fun i _ => h.pos i)
    (card_pos.mp (by rw [card_sdiff_of_subset hsa]; omega))

theorem cell_formula_between (μ : F → ℚ) (P N : Finset α) (hdis : Disjoint P N)
    (hz : ∀ U : Finset α, P ⊆ U → U ⊆ P ∪ N → U.card < (P ∪ N).card → moment μ U = 0) :
    cell μ P N = (-1 : ℚ) ^ N.card * moment μ (P ∪ N) := by
  induction N using Finset.induction_on generalizing P with
  | empty => simp [cell, moment]
  | @insert i N hi ih =>
    obtain ⟨hiP, hd⟩ := disjoint_insert_right.mp hdis
    have hn : i ∉ P ∪ N := by simp [hiP, hi]
    have hdi : Disjoint (insert i P) N := disjoint_insert_left.mpr ⟨hi, hd⟩
    have heq : insert i P ∪ N = P ∪ insert i N := by rw [union_insert, insert_union]
    have hl : (P ∪ N).card < (P ∪ insert i N).card := by
      rw [union_insert, card_insert_of_notMem hn]
      omega
    have hs : P ∪ N ⊆ P ∪ insert i N := by
      rw [union_insert]
      exact subset_insert _ _
    have hzero := hz _ subset_union_left hs hl
    rw [cell_insert, ih P hd (fun U hp hu hh => hz U hp (hu.trans hs) (hh.trans hl)),
      hzero, mul_zero, ih (insert i P) hdi (by
        rw [heq]
        exact fun U hp => hz U ((subset_insert _ _).trans hp)),
      heq, card_insert_of_notMem hi, pow_succ]
    simp

variable [Fintype α]

theorem Balanced.cell_sum (h : Balanced d F w c) (μ : F → ℚ) (P N : Finset α) :
    (c - ∑ i ∈ P, w i) * cell μ P N =
      ∑ i ∈ univ \ (P ∪ N), w i * cell μ (insert i P) N := by
  unfold cell
  simp_rw [mul_sum]
  rw [sum_comm (s := univ \ (P ∪ N))]
  refine sum_congr rfl ?_
  intro A _
  by_cases hpa : P ⊆ A.val
  · by_cases hna : Disjoint N A.val
    · rw [if_pos ⟨hpa, hna⟩, ← h.remainder A.property hpa, sum_mul]
      have hsub : A.val \ P ⊆ univ \ (P ∪ N) := by
        intro i hi
        obtain ⟨hia, hip⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨mem_univ _, fun hpn =>
          (mem_union.mp hpn).elim hip (fun hin => disjoint_left.mp hna hin hia)⟩
      rw [← sum_subset hsub (f := fun i => w i *
        (if insert i P ⊆ A.val ∧ Disjoint N A.val then μ A else 0)) (by
          intro i hi hn
          have hni : i ∉ A.val := fun hia => hn (mem_sdiff.mpr
            ⟨hia, fun hip => (mem_sdiff.mp hi).2 (mem_union_left _ hip)⟩)
          simp [insert_subset_iff, hni])]
      exact sum_congr rfl fun i hi => by
        rw [if_pos ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, hpa⟩, hna⟩]
    · simp [hna]
  · simp [hpa, insert_subset_iff]

theorem Balanced.moment_sum (h : Balanced d F w c) (μ : F → ℚ) (S : Finset α) :
    (c - ∑ i ∈ S, w i) * moment μ S =
      ∑ i ∈ univ \ S, w i * moment μ (insert i S) := by
  simpa [cell, moment] using h.cell_sum μ S ∅

theorem Dual.off (h : Dual d F T μ) (hb : Balanced d F w c)
    (hs : S.card ≤ d) (hn : ¬ S ⊆ T) : moment μ S = 0 := by
  generalize hk : d - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases hs.eq_or_lt with he | hl
    · rw [h.values S he, if_neg (fun hst => hn (le_of_eq hst))]
    by_cases ha : InHull F S
    · have hp := hb.gap ha hs
      have hz := hb.moment_sum μ S
      have h0 : (c - ∑ i ∈ S, w i) * moment μ S = 0 := by
        rw [hz]
        refine sum_eq_zero ?_
        intro i hi
        have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
        rw [ih (d - (insert i S).card) (by omega) (S := insert i S) (by omega)
          (fun hst => hn ((subset_insert _ _).trans hst)) rfl, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left hp.ne'
    · exact sum_eq_zero fun A _ => if_neg fun hsa => ha ⟨_, A.property, hsa⟩

theorem Dual.off_cell (h : Dual d F T μ) (hb : Balanced d F w c)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d + 1) (hn : ¬ P ⊆ T) :
    cell μ P N = (-1 : ℚ) ^ N.card * moment μ (P ∪ N) := by
  apply cell_formula_between μ P N hd
  intro U hpu _ hu
  exact h.off hb (by omega) (fun hut => hn (hpu.trans hut))

theorem Dual.off_cell_zero (h : Dual d F T μ) (hb : Balanced d F w c)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d) (hn : ¬ P ⊆ T) :
    cell μ P N = 0 := by
  rw [h.off_cell hb hd (by omega) hn, h.off hb hc
    (fun hpt => hn (subset_union_left.trans hpt)), mul_zero]

theorem Dual.restrict_cell (h : Dual d F T μ) (hb : Balanced d F w c)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d) :
    cell μ P N = cell μ P (N ∩ T) := by
  induction N using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i N hi ih =>
    obtain ⟨hip, hpn⟩ := disjoint_insert_right.mp hd
    have hdi : Disjoint (insert i P) N := disjoint_insert_left.mpr ⟨hi, hpn⟩
    have hle : (P ∪ N).card ≤ d :=
      (card_le_card (union_subset subset_union_left
        ((subset_insert _ _).trans subset_union_right))).trans hc
    have heq : (insert i P ∪ N).card ≤ d := by
      rw [insert_union, ← union_insert]
      exact hc
    by_cases hit : i ∈ T
    · rw [insert_inter_of_mem hit, cell_insert, cell_insert, ih hpn hle, ih hdi heq]
    · rw [insert_inter_of_notMem hit, cell_insert, h.off_cell_zero hb hdi heq
        (fun hsub => hit (hsub (mem_insert_self _ _))), sub_zero, ih hpn hle]


theorem Dual.cell_full (h : Dual d F T μ) (hb : Balanced d F w c)
    (hd : Disjoint P N) (he : P ∪ N = T) :
    (c - ∑ i ∈ P, w i) * cell μ P N =
      (-1 : ℚ) ^ N.card * (c - ∑ i ∈ T, w i) := by
  have hs := h.size
  have hm := hb.moment_sum μ T
  rw [h.one, mul_one] at hm
  rw [hb.cell_sum, he, hm, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hiT := (mem_sdiff.mp hi).2
  have hni : i ∉ N := fun hin => hiT (he ▸ mem_union_right P hin)
  have hn : ¬ insert i P ⊆ T := fun ht => hiT (ht (mem_insert_self _ _))
  have hc : (insert i P ∪ N).card ≤ d + 1 := by
    rw [insert_union, he, card_insert_of_notMem hiT, hs]
  rw [h.off_cell hb (disjoint_insert_left.mpr ⟨hni, hd⟩) hc hn, insert_union, he, mul_left_comm]

theorem Dual.cell_positive (h : Dual d F T μ) (hb : Balanced d F w c)
    (hd : Disjoint P N) (hs : P ∪ N ⊆ T) :
    0 < (-1 : ℚ) ^ N.card * cell μ P N := by
  obtain ⟨_, A, ha, hta⟩ := mem_shadow.mp h.face
  have hgap := hb.gap (S := T) ⟨A, ha, hta⟩ h.size.le
  have ht := h.size
  generalize hk : d - (P ∪ N).card = k
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    have hpt : P ⊆ T := subset_union_left.trans hs
    have hp := hb.gap (S := P) ⟨A, ha, hpt.trans hta⟩ ((card_le_card hpt).trans ht.le)
    apply (mul_pos_iff_of_pos_left hp).mp
    rw [mul_left_comm]
    by_cases he : P ∪ N = T
    · rw [h.cell_full hb hd he, ← mul_assoc]
      rcases neg_one_pow_eq_or ℚ N.card with eq | eq <;> rw [eq] <;> simpa using hgap
    · have hproper : P ∪ N ⊂ T :=
        ⟨hs, fun hrev => he (Subset.antisymm hs hrev)⟩
      have hl := card_lt_card hproper
      have step (i : α) (hi : i ∉ P ∪ N) :
          (i ∈ T → 0 < (-1 : ℚ) ^ N.card * (w i * cell μ (insert i P) N)) ∧
          (i ∉ T → cell μ (insert i P) N = 0) := by
        have hiN : i ∉ N := fun hin => hi (mem_union_right P hin)
        have hdis : Disjoint (insert i P) N := disjoint_insert_left.mpr ⟨hiN, hd⟩
        have hc : (insert i P ∪ N).card = (P ∪ N).card + 1 := by
          rw [insert_union, card_insert_of_notMem hi]
        constructor
        · intro hit
          have hsub : insert i P ∪ N ⊆ T := by
            rw [insert_union]; exact insert_subset_iff.mpr ⟨hit, hs⟩
          rw [mul_left_comm]
          exact mul_pos (hb.pos i) (ih (d - (insert i P ∪ N).card) (by omega)
            (P := insert i P) hdis hsub rfl)
        · intro hnt
          exact h.off_cell_zero hb hdis (by omega)
            (fun hsub => hnt (hsub (mem_insert_self _ _)))
      rw [hb.cell_sum, mul_sum]
      apply sum_pos'
      · intro i hi
        have hi' := (mem_sdiff.mp hi).2
        by_cases hit : i ∈ T
        · exact ((step i hi').1 hit).le
        · rw [(step i hi').2 hit, mul_zero, mul_zero]
      · obtain ⟨i, hit, hi⟩ := exists_of_ssubset hproper
        exact ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, (step i hi).1 hit⟩

theorem Dual.empty_sign (h : Dual d F T μ) (hb : Balanced d F w c)
    {L : Finset α} (hl : L.card ≤ d) :
    0 < (-1 : ℚ) ^ (L ∩ T).card * cell μ ∅ L := by
  rw [h.restrict_cell hb (by simp) (by simpa using hl)]
  exact h.cell_positive hb (by simp) (by rw [empty_union]; exact inter_subset_right)

end VCShadow
