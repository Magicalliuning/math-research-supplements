import FieldLinks

/-!
# The dual row through a missing trace in arbitrary characteristic

This adapts the rational incidence calculations of ShadowDual,
ShadowSigns and ShadowLinkRigidity. The weight at the trace is local.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {d : ℕ} {F : Finset (Finset α)} {w : α → K}
    {B S T P N E : Finset α}

structure Dual (d : ℕ) (F : Finset (Finset α)) (T : Finset α) (μ : F → K) : Prop where
  face : T ∈ shadow d F
  values : ∀ S : Finset α, S.card = d → moment μ S = if S = T then 1 else 0

variable {μ : F → K}

theorem Dual.size (h : Dual d F T μ) : T.card = d := (mem_shadow.mp h.face).1

theorem Dual.one (h : Dual d F T μ) : moment μ T = 1 := by
  simpa using h.values T h.size

theorem of_incidence_surjective (h : Function.Surjective (incidence K d F)) (T : shadow d F) :
    ∃ μ : F → K, Dual d F T.val μ := by
  obtain ⟨μ, hμ⟩ := h (fun S => if S.val = T.val then 1 else 0)
  refine ⟨μ, T.property, ?_⟩
  intro S hs
  by_cases hmem : S ∈ shadow d F
  · exact congrFun hμ ⟨S, hmem⟩
  · have hne : S ≠ T.val := fun he => hmem (he.symm ▸ T.property)
    rw [if_neg hne]
    exact sum_eq_zero fun A _ =>
      if_neg fun hsa => hmem (mem_shadow.mpr ⟨hs, A.val, A.property, hsa⟩)

theorem missing_cell_zero (h : Missing d F E B) (μ : F → K) :
    cell μ B (E \ B) = 0 := by
  refine sum_eq_zero ?_
  intro A _
  apply if_neg
  rintro ⟨hs, hd⟩
  apply h.absent A.val A.property
  refine Subset.antisymm ?_ (subset_inter h.sub hs)
  intro i hi
  by_contra hn
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hn⟩) (mem_inter.mp hi).2

variable [Fintype α]

theorem Dual.off (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hs : S.card ≤ d) (hn : ¬ S ⊆ T) : moment μ S = 0 := by
  apply hb.propagate hs
  intro U hu hc
  exact (h.values U hc).trans (if_neg (fun he => hn (hu.trans he.subset)))

theorem Dual.off_cell (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d + 1) (hn : ¬ P ⊆ T) :
    cell μ P N = (-1 : K) ^ N.card * moment μ (P ∪ N) := by
  apply cell_formula_between μ P N hd
  intro U hpu _ hu
  exact h.off hb (by omega) (fun hut => hn (hpu.trans hut))

theorem Dual.off_cell_zero (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d) (hn : ¬ P ⊆ T) :
    cell μ P N = 0 := by
  rw [h.off_cell hb hd (by omega) hn, h.off hb hc
    (fun hpt => hn (subset_union_left.trans hpt)), mul_zero]

theorem Dual.restrict_cell (h : Dual d F T μ) (hb : LinkSystem K d F)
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


theorem Dual.missing_zero (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hm : Missing d F E B) (hn : ¬ B ⊆ T) : moment μ E = 0 := by
  have hz := missing_cell_zero hm μ
  rw [h.off_cell hb disjoint_sdiff (by rw [union_sdiff_of_subset hm.sub, hm.size]) hn,
    union_sdiff_of_subset hm.sub] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Dual.missing_value (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hm : Missing d F E B) (hs : B ⊆ T) :
    cell μ B ((E \ B) ∩ T) = (-1 : K) ^ (d - B.card) * moment μ E := by
  have he := hm.size
  have ht := h.size
  have hbc := card_le_card hs
  have hn : ¬ E ⊆ T := fun het => by have := card_le_card het; omega
  obtain ⟨i, hi⟩ := sdiff_nonempty.mpr hn
  obtain ⟨hie, hit⟩ := mem_sdiff.mp hi
  have hib : i ∉ B := fun hiB => hit (hs hiB)
  let N := (E \ B).erase i
  have hin : i ∉ N := notMem_erase _ _
  have hh : insert i N = E \ B := insert_erase (mem_sdiff.mpr ⟨hie, hib⟩)
  have heq : insert i B ∪ N = E := by
    rw [insert_union, ← union_insert, hh, union_sdiff_of_subset hm.sub]
  have hdis : Disjoint B N :=
    disjoint_of_subset_right (erase_subset _ _) disjoint_sdiff
  have hcard : N.card = d - B.card := by
    have hcn := card_insert_of_notMem hin
    rw [hh, card_sdiff_of_subset hm.sub] at hcn
    omega
  have hlow : (B ∪ N).card ≤ d := by
    rw [card_union_of_disjoint hdis]
    omega
  have he' := missing_cell_zero hm μ
  rw [← hh, cell_insert, sub_eq_zero] at he'
  rw [← hh, insert_inter_of_notMem hit, ← h.restrict_cell hb hdis hlow, he',
    h.off_cell hb (disjoint_insert_left.mpr ⟨hin, hdis⟩)
      (by rw [heq, he]) (fun hsub => hit (hsub (mem_insert_self _ _))), heq, hcard]

theorem Dual.local_value (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hm : Missing d F E B) (hs : B ⊆ T) (ht : T ⊆ E) (hw : Normalized F B w) :
    moment μ E = 1 - ∑ i ∈ T \ B, w i := by
  have he : (E \ B) ∩ T = T \ B := by
    ext i
    have hh : i ∈ T → i ∈ E := fun hi => ht hi
    simp only [mem_inter,mem_sdiff]
    tauto
  have hcell := h.missing_value hb hm hs
  rw [he] at hcell
  have hsum := hw.cell_sum μ (Subset.rfl : B ⊆ B) (T \ B)
  rw [show B \ B = ∅ by simp,sum_empty,sub_zero,one_mul,union_sdiff_of_subset hs,hcell] at hsum
  have htop := hw.moment_sum μ hs
  rw [h.one,mul_one] at htop
  apply mul_left_cancel₀ (pow_ne_zero (d-B.card) (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
  rw [hsum,htop,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hiT := (mem_sdiff.mp hi).2
  have hin : i ∉ T \ B := fun h' => hiT (mem_sdiff.mp h').1
  have hn : ¬ insert i B ⊆ T := fun sub => hiT (sub (mem_insert_self _ _))
  have hc : (insert i B ∪ (T \ B)).card ≤ d+1 := by
    rw [insert_union,union_sdiff_of_subset hs,card_insert_of_notMem hiT,h.size]
  rw [h.off_cell hb (disjoint_insert_left.mpr ⟨hin,disjoint_sdiff⟩) hc hn,
    insert_union,union_sdiff_of_subset hs,card_sdiff_of_subset hs,h.size,mul_left_comm]

theorem Dual.on_star (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (A : F) (hta : T ⊆ A.val) : μ A = moment μ ∅ := by
  apply eq_empty_moment hac hvc
  intro S hs hne hc
  apply h.off hb hc
  intro hst
  obtain ⟨i, hi⟩ := hne
  exact (mem_sdiff.mp (hs hi)).2 (hta (hst hi))

theorem Dual.on_supersets (h : Dual d F T μ) (hb : LinkSystem K d F)
    (hac : IsAC F) (hvc : F.vcDim ≤ d) (hte : T ⊆ E) :
    moment μ E = ((univ.filter (fun A : F => E ⊆ A.val)).card : K) * moment μ ∅ := by
  unfold moment
  rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro A ha
  exact h.on_star hb hac hvc A (hte.trans (mem_filter.mp ha).2)

end VCShadow.FieldProof

#print axioms VCShadow.FieldProof.Dual.local_value
#print axioms VCShadow.FieldProof.Dual.on_supersets
