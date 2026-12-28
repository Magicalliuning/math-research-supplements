import ShadowDescent

/-!
# Support forced by empty omissions

Use the union of all (d+1)-faces missing the empty trace. A point in
that union is never part of a missing pattern, even on a different face.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}
variable {T E B U : Finset α} {w : α → ℚ} {c : ℚ} {μ : F → ℚ} {p : α}

def core (d : ℕ) (F : Finset (Finset α)) : Finset α :=
  ((shadow (d+1) F).filter (fun E => ∀ A ∈ F, E ∩ A ≠ ∅)).biUnion id

theorem core_iff : p ∈ core d F ↔
    ∃ E ∈ shadow (d+1) F, Missing d F E ∅ ∧ p ∈ E := by
  constructor
  · intro h
    obtain ⟨E, he, hp⟩ := mem_biUnion.mp h
    obtain ⟨hf, hh⟩ := mem_filter.mp he
    exact ⟨E, hf, ⟨(mem_shadow.mp hf).1, empty_subset _, hh⟩, hp⟩
  · rintro ⟨E, he, hm, hp⟩
    exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨he, hm.absent⟩, hp⟩

theorem core_sub (he : E ∈ shadow (d+1) F) (hm : Missing d F E ∅) :
    E ⊆ core d F :=
  fun _ hp => core_iff.mpr ⟨E, he, hm, hp⟩

theorem dual_sum (h : Function.Injective (incidence d F))
    (b : shadow d F → F → ℚ) (hb : ∀ U, Dual d F U.val (b U)) (ν : F → ℚ) :
    ∑ U : shadow d F, moment ν U.val • b U = ν := by
  apply h
  rw [map_sum]
  funext T
  rw [sum_apply, sum_eq_single T]
  · rw [map_smul, Pi.smul_apply]
    change moment ν T.val * moment (b T) T.val = moment ν T.val
    rw [(hb T).one, mul_one]
  · intro U _ hne
    rw [map_smul, Pi.smul_apply]
    change moment ν U.val * moment (b U) T.val = 0
    have hne' : T.val ≠ U.val := fun he => hne (Subtype.ext he.symm)
    rw [(hb U).values _ (hb T).size, if_neg hne', mul_zero]
  · intro hnot
    exact (hnot (mem_univ _)).elim

theorem dual_empty_sum (h : Function.Injective (incidence d F))
    (b : shadow d F → F → ℚ) (hb : ∀ U, Dual d F U.val (b U)) (ν : F → ℚ)
    (T : Finset α) :
    ∑ U : shadow d F, moment ν U.val * cell (b U) ∅ T = cell ν ∅ T := by
  have he := dual_sum h b hb ν
  unfold cell
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A _
  by_cases hd : Disjoint T A.val
  · have hh := congrFun he A
    rw [sum_apply] at hh
    simpa [hd] using hh
  · simp [hd]

def restrictPoint (μ : F → ℚ) (p : α) (A : F) : ℚ := if p ∈ A.val then μ A else 0

theorem moment_restrictPoint (μ : F → ℚ) (p : α) (U : Finset α) :
    moment (restrictPoint μ p) U = moment μ (insert p U) := by
  unfold moment restrictPoint
  exact sum_congr rfl fun A _ => by
    by_cases hp : p ∈ A.val <;> simp [insert_subset_iff, hp]

variable [Fintype α]

theorem Dual.term_positive (h : Dual d F T μ) (hw : Balanced d F w c)
    (hpt : p ∉ T) {ν : F → ℚ} (hu : Dual d F U ν)
    (hm : Missing d F (insert p U) B) (hb : B ⊆ T) :
    0 < (-1 : ℚ)^d * (moment μ (insert p U) * cell ν ∅ T) := by
  have hm' := h.missing_pos hw hm hb
  rw [insert_inter_of_notMem hpt, inter_comm] at hm'
  have hn := hu.empty_sign hw h.size.le
  have hle := (card_le_card (show T ∩ U ⊆ T from inter_subset_left)).trans h.size.le
  have hs := mul_pos hm' hn
  rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hle] at hs
  exact hs

theorem Extremal.disjoint_witness (h : Extremal d F w c)
    (ht : T ∈ shadow d F) (hp : p ∈ core d F) (hpt : p ∉ T) :
    ∃ A ∈ F, p ∈ A ∧ Disjoint T A := by
  classical
  obtain ⟨μ, hμ⟩ := h.dual ht
  choose b hb using of_incidence_surjective h.bij.2
  have he := dual_empty_sum h.bij.1 b hb (restrictPoint μ p) T
  have hpos : 0 < (-1 : ℚ) ^ d * cell (restrictPoint μ p) ∅ T := by
    rw [← he, mul_sum]
    apply sum_pos'
    · intro U _
      rw [moment_restrictPoint]
      by_cases hpu : p ∈ U.val
      · rw [insert_eq_of_mem hpu, hμ.values _ (hb U).size,
          if_neg (show U.val ≠ T from fun heq => hpt (heq ▸ hpu)), zero_mul, mul_zero]
      · have hc : (insert p U.val).card = d + 1 := by
          rw [card_insert_of_notMem hpu, (hb U).size]
        obtain ⟨B, hm⟩ := exists_missing h.vc hc
        by_cases hbt : B ⊆ T
        · exact (hμ.term_positive h.toBalanced hpt (hb U) hm hbt).le
        · rw [hμ.missing_zero h.toBalanced hm hbt, zero_mul, mul_zero]
    · obtain ⟨E, he', hm, hpe⟩ := core_iff.mp hp
      let U : shadow d F := ⟨E.erase p, subface he' hpe⟩
      have hpe' : insert p U.val = E := insert_erase hpe
      have hm' : Missing d F (insert p U.val) ∅ := by rw [hpe']; exact hm
      refine ⟨U, mem_univ _, ?_⟩
      rw [moment_restrictPoint]
      exact hμ.term_positive h.toBalanced hpt (hb U) hm' (empty_subset T)
  by_contra hn
  have hzero : cell (restrictPoint μ p) ∅ T = 0 := by
    refine sum_eq_zero ?_
    intro A _
    by_cases hd : Disjoint T A.val
    · have hpa : p ∉ A.val := fun hpa => hn ⟨A.val, A.property, hpa, hd⟩
      simp [restrictPoint, hpa]
    · simp [hd]
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl _ hpos

theorem Extremal.core_avoids_missing (h : Extremal d F w c)
    (he : E ∈ shadow (d+1) F) (hm : Missing d F E B) :
    Disjoint (core d F) B := by
  refine disjoint_left.mpr ?_
  intro p hp hpb
  obtain ⟨Y, hy, hsing⟩ := h.reduce_missing he hm (singleton_subset_iff.mpr hpb)
  have hpy := hsing.sub (mem_singleton_self p)
  obtain ⟨A, ha, hpa, hd⟩ := h.disjoint_witness (subface hy hpy) hp (notMem_erase _ _)
  apply hsing.absent A ha
  ext i
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hiy, hia⟩
    by_contra hne
    exact disjoint_left.mp hd (mem_erase.mpr ⟨hne, hiy⟩) hia
  · rintro rfl
    exact ⟨hpy, hpa⟩

end VCShadow
