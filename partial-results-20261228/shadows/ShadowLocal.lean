import ShadowMoments

/-!
# Recovering the constant moment on an antichain

For a member A, the empty trace outside A singles out A. This lets one
omit the constant from the VC interpolation argument. Only nonempty
faces below the target rank will need local equations.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {F : Finset (Finset α)} {d : ℕ}

theorem cell_complement (μ : F → ℚ) (hac : IsAC F) (A : F) :
    cell μ ∅ (univ \ A.val) = μ A := by
  unfold cell
  rw [sum_eq_single A]
  · have hd : Disjoint (univ \ A.val) A.val :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj
    simp [hd]
  · intro B _ hne
    apply if_neg
    rintro ⟨_, hd⟩
    have hba : B.val ⊆ A.val := by
      intro i hi
      by_contra hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ i, hn⟩) hi
    exact hne (Subtype.ext (hac _ B.property _ A.property hba))
  · intro h
    exact (h (mem_univ _)).elim

omit [Fintype α] in
theorem moment_sub_point (μ : F → ℚ) (A : F) (c : ℚ) (S : Finset α) :
    moment (fun B : F => μ B - (if A = B then c else 0)) S =
    moment μ S - (if S ⊆ A.val then c else 0) := by
  unfold moment
  have hfn (B : F) :
      (if S ⊆ B.val then μ B - (if A = B then c else 0) else 0) =
      (if S ⊆ B.val then μ B else 0) -
        (if A = B then (if S ⊆ B.val then c else 0) else 0) := by
    by_cases hs : S ⊆ B.val <;> simp [hs]
  simp_rw [hfn, sum_sub_distrib]
  simp

theorem eq_empty_moment {μ : F → ℚ} (hac : IsAC F) (hvc : F.vcDim ≤ d) (A : F)
    (hzero : ∀ T : Finset α, T ⊆ univ \ A.val → T.Nonempty → T.card ≤ d →
      moment μ T = 0) :
    μ A = moment μ ∅ := by
  let R := univ \ A.val
  let ν : F → ℚ := fun B => μ B - (if A = B then moment μ ∅ else 0)
  have hν (T : Finset α) (ht : T ⊆ R) (hd : T.card ≤ d) : moment ν T = 0 := by
    unfold ν
    rw [moment_sub_point]
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨i, hi⟩ := h
      have hnot : ¬T ⊆ A.val := fun hta => (mem_sdiff.mp (ht hi)).2 (hta hi)
      rw [if_neg hnot, sub_zero]
      exact hzero T ht ⟨i, hi⟩ hd
  have hall (T : Finset α) (ht : T ⊆ R) : moment ν T = 0 :=
    moments_vanish_on hvc T (fun U hu => hν U (hu.trans ht))
  have hcell : cell ν ∅ R = 0 := by
    rw [cell_formula ν ∅ R (by simp) (by
      intro U hu _
      rw [empty_union] at hu
      exact hall U hu), empty_union, hall R Subset.rfl, mul_zero]
  rw [show cell ν ∅ R = ν A from cell_complement ν hac A] at hcell
  simpa [ν, sub_eq_zero] using hcell

/-- The order-zero moment is redundant even without uniformity. -/
theorem positive_moments_injective {μ : F → ℚ} (hd : 1 ≤ d)
    (hac : IsAC F) (hvc : F.vcDim ≤ d) (hsize : Large d F)
    (hzero : ∀ T : Finset α, T.Nonempty → T.card ≤ d → moment μ T = 0) : μ = 0 := by
  have heq (A : F) : μ A = moment μ ∅ :=
    eq_empty_moment hac hvc A (fun T _ => hzero T)
  funext A
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.val.card from
    lt_of_lt_of_le (Nat.zero_lt_succ _) (hsize _ A.property))
  have hz := hzero {i} (singleton_nonempty i) (by simpa using hd)
  have hne : (univ.filter (fun B : F => {i} ⊆ B.val)).Nonempty :=
    ⟨A, mem_filter.mpr ⟨mem_univ _, singleton_subset_iff.mpr hi⟩⟩
  unfold moment at hz
  rw [← sum_filter] at hz
  rw [sum_congr rfl (fun B _ => heq B), sum_const, nsmul_eq_mul] at hz
  have hcard : ((univ.filter (fun B : F => {i} ⊆ B.val)).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  exact (heq A).trans ((mul_eq_zero.mp hz).resolve_left hcard)

/-- Each nonempty proper lower face may use its own linear equation.
    No compatibility, sign or equation at the empty set is required. -/
def LinkEquations (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card < d → (∃ A ∈ F, S ⊆ A) →
    ∃ w : α → ℚ, ∀ A ∈ F, S ⊆ A → ∑ i ∈ A \ S, w i = 1

theorem moment_from_link (μ : F → ℚ) (S : Finset α) (w : α → ℚ)
    (h : ∀ A ∈ F, S ⊆ A → ∑ i ∈ A \ S, w i = 1) :
    moment μ S = ∑ i ∈ univ \ S, w i * moment μ (insert i S) := by
  unfold moment
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A _
  by_cases hsa : S ⊆ A.val
  · rw [if_pos hsa]
    calc
      μ A = ∑ i ∈ A.val \ S, w i * μ A := by
        rw [← sum_mul, h _ A.property hsa, one_mul]
      _ = _ := by
        have hh : A.val \ S ⊆ univ \ S := by
          intro i hi
          exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
        rw [← sum_subset hh (f := fun i => w i *
          (if insert i S ⊆ A.val then μ A else 0)) (by
            intro i hi hn
            have hni : i ∉ A.val := fun hia => hn (mem_sdiff.mpr ⟨hia, (mem_sdiff.mp hi).2⟩)
            simp [insert_subset_iff, hni])]
        exact sum_congr rfl fun i hi => by
          rw [if_pos (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, hsa⟩)]
  · simp [hsa, insert_subset_iff]

theorem link_incidence_injective (hd : 1 ≤ d) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F) (hl : LinkEquations d F) :
    Function.Injective (incidence d F) := by
  intro μ ν heq
  suffices hz : μ - ν = 0 from sub_eq_zero.mp hz
  have hz : incidence d F (μ - ν) = 0 := by rw [map_sub, heq, sub_self]
  apply positive_moments_injective hd hac hvc hsize
  intro T ht hle
  generalize hk : d - T.card = k
  induction k using Nat.strong_induction_on generalizing T with
  | h k ih =>
    rcases hle.eq_or_lt with he | hlt
    · exact exact_moments_zero hz T he
    by_cases hex : ∃ A ∈ F, T ⊆ A
    · obtain ⟨w, hw⟩ := hl T ht hlt hex
      rw [moment_from_link (μ - ν) T w hw]
      refine sum_eq_zero ?_
      intro i hi
      have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
      rw [ih (d - (insert i T).card) (by omega) (insert i T) (insert_nonempty _ _)
        (by omega) rfl, mul_zero]
    · exact sum_eq_zero fun A _ => if_neg fun hta => hex ⟨A.val, A.property, hta⟩

theorem card_le_shadow_of_link_equations (hd : 1 ≤ d) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (hl : LinkEquations d F) :
    F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (link_incidence_injective hd hac hvc hsize hl)

omit [Fintype α] in
theorem link_equations_of_weight (hsize : Large d F) (w : α → ℚ) (c : ℚ)
    (hw : ∀ i, 0 < w i) (heq : ∀ A ∈ F, ∑ i ∈ A, w i = c) :
    LinkEquations d F := by
  intro S _ hlt hex
  obtain ⟨A, ha, hsa⟩ := hex
  have hwA : (∑ i ∈ A \ S, w i) = c - ∑ i ∈ S, w i :=
    eq_sub_of_add_eq ((sum_sdiff hsa).trans (heq _ ha))
  have hp : 0 < c - ∑ i ∈ S, w i := by
    rw [← hwA]
    have hc := hsize _ ha
    exact sum_pos (fun i _ => hw i) (card_pos.mp (by rw [card_sdiff_of_subset hsa]; omega))
  refine ⟨fun i => w i / (c - ∑ j ∈ S, w j), ?_⟩
  intro B hb hsb
  have hwB : (∑ i ∈ B \ S, w i) = c - ∑ i ∈ S, w i :=
    eq_sub_of_add_eq ((sum_sdiff hsb).trans (heq _ hb))
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hwB, mul_inv_cancel₀ hp.ne']

theorem weighted_card_le_shadow (hd : 1 ≤ d) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F) (w : α → ℚ) (c : ℚ) (hw : ∀ i, 0 < w i)
    (heq : ∀ A ∈ F, ∑ i ∈ A, w i = c) :
    F.card ≤ (shadow d F).card :=
  card_le_shadow_of_link_equations hd hac hvc hsize
    (link_equations_of_weight hsize w c hw heq)

theorem vc_one_bound (hac : IsAC F) (hvc : F.vcDim ≤ 1) (hsize : Large 1 F) :
    F.card ≤ (shadow 1 F).card := by
  refine card_le_shadow_of_link_equations (by decide) hac hvc hsize ?_
  intro S hs hlt
  have := card_pos.mpr hs
  omega

end VCShadow
