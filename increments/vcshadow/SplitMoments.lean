import RankWindow

/-!
# A two-layer relation and its traces across a cut in the ground set
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {P S T Q : Finset α} {d a b : ℕ} {μ ν : F → ℚ}

def AtSize (a : ℕ) (μ : F → ℚ) : Prop := ∀ A : F, μ A ≠ 0 → A.val.card = a

theorem AtSize.sum_above [Fintype α] (h : AtSize a μ) (hs : S.card ≤ d) :
    (∑ T : (univ : Finset α).powersetCard d, if S ⊆ T.val then moment μ T.val else 0) =
      ((a-S.card).choose (d-S.card) : ℚ) * moment μ S := by
  let L := (univ : Finset α).powersetCard d
  have hrow (T : L) :
      (if S ⊆ T.val then moment μ T.val else 0) =
        ∑ A : F, if S ⊆ T.val ∧ T.val ⊆ A.val then μ A else 0 := by
    by_cases ht : S ⊆ T.val <;> simp [moment,ht]
  change (∑ T : L, if S ⊆ T.val then moment μ T.val else 0) = _
  simp_rw [hrow]
  rw [sum_comm,moment,mul_sum]
  refine sum_congr rfl ?_
  intro A _
  by_cases hz : μ A = 0
  · simp [hz]
  by_cases hsa : S ⊆ A.val
  · rw [if_pos hsa,← sum_filter,sum_const,nsmul_eq_mul]
    unfold L
    rw [layer_count (subset_univ A.val) hsa hs,h A hz]
  · rw [if_neg hsa,mul_zero]
    exact sum_eq_zero fun _ _ => if_neg fun hh => hsa (hh.1.trans hh.2)

theorem AtSize.transfer [Fintype α] (h : AtSize a μ) (g : AtSize b ν)
    (ha : d ≤ a) (hb : d ≤ b)
    (hz : ∀ T : Finset α, T.card = d → moment μ T + moment ν T = 0)
    (hs : S.card ≤ d) : moment μ S = 0 ↔ moment ν S = 0 := by
  have hsum : ((a-S.card).choose (d-S.card) : ℚ) * moment μ S +
      ((b-S.card).choose (d-S.card) : ℚ) * moment ν S = 0 := by
    rw [← h.sum_above hs,← g.sum_above hs,← sum_add_distrib]
    refine sum_eq_zero ?_
    intro T _
    by_cases ht : S ⊆ T.val
    · rw [if_pos ht,if_pos ht,hz T.val (mem_powersetCard.mp T.property).2]
    · simp [ht]
  have h1 : ((a-S.card).choose (d-S.card) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2 : ((b-S.card).choose (d-S.card) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  constructor
  · intro he
    rw [he,mul_zero,zero_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h2
  · intro he
    rw [he,mul_zero,add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h1

theorem cell_no_higher (μ : F → ℚ) (hdis : Disjoint S T)
    (hz : ∀ U : Finset α, S ⊂ U → U ⊆ S ∪ T → moment μ U = 0) :
    cell μ S T = moment μ S := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp [cell,moment]
  | @insert i T hi ih =>
    obtain ⟨hn,hst⟩ := disjoint_insert_right.mp hdis
    have hsub : S ∪ T ⊆ S ∪ insert i T := union_subset_union Subset.rfl (subset_insert _ _)
    have hsi : S ⊂ insert i S :=
      ⟨subset_insert _ _,fun hh => hn (hh (mem_insert_self _ _))⟩
    have hd : Disjoint (insert i S) T := by simp [disjoint_insert_left,hst,hi]
    have he : insert i S ∪ T = S ∪ insert i T := by rw [insert_union,union_insert]
    have hm : moment μ (insert i S) = 0 := hz _ hsi
      (by rw [← he];exact subset_union_left)
    rw [cell_insert, ih hst (fun U hu hut => hz _ hu (hut.trans hsub)),
      ih hd (fun U hu hut => hz _ (Finset.ssubset_of_ssubset_of_subset hsi hu.1)
        (he ▸ hut)),hm,sub_zero]

theorem moment_trace_on_support (hn : moment μ S ≠ 0)
    (hz : ∀ T : Finset α, T ⊆ S → T.card < S.card → moment μ T = 0)
    (hp : P ⊆ S) :
    ∃ A : F, μ A ≠ 0 ∧ S ∩ A.val = P := by
  have hne : cell μ P (S \ P) ≠ 0 := by
    rw [cell_formula μ _ _ disjoint_sdiff (by rw [union_sdiff_of_subset hp];exact hz),
      union_sdiff_of_subset hp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
  by_contra h
  apply hne
  refine sum_eq_zero ?_
  intro A _
  by_cases hh : μ A = 0
  · simp [hh]
  apply if_neg
  rintro ⟨hpa,hd⟩
  apply h
  refine ⟨A,hh,Subset.antisymm ?_ (subset_inter hp hpa)⟩
  intro i hi
  by_contra hn'
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn'⟩) (mem_inter.mp hi).2

end VCShadow
