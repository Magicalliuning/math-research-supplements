import ShadowReduction

/-!
# Inclusion moments over an arbitrary field

Adapted from the rational ShadowMoments and ShadowLocal modules in
this repository. The incidence map has exactly the actual d-faces as
coordinates. No order or characteristic-zero instance is required.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {d : ℕ}

def moment (μ : F → K) (S : Finset α) : K :=
  ∑ A : F, if S ⊆ A.val then μ A else 0

def cell (μ : F → K) (P N : Finset α) : K :=
  ∑ A : F, if P ⊆ A.val ∧ Disjoint N A.val then μ A else 0

theorem cell_insert (μ : F → K) (P N : Finset α) (i : α) :
    cell μ P (insert i N) = cell μ P N - cell μ (insert i P) N := by
  unfold cell
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro A _
  by_cases hi : i ∈ A.val
  · simp [insert_subset_iff, hi, disjoint_insert_left]
  · simp [insert_subset_iff, hi, disjoint_insert_left]

theorem cell_formula (μ : F → K) (P N : Finset α) (hdis : Disjoint P N)
    (hzero : ∀ U : Finset α, U ⊆ P ∪ N → U.card < (P ∪ N).card → moment μ U = 0) :
    cell μ P N = (-1 : K) ^ N.card * moment μ (P ∪ N) := by
  induction N using Finset.induction_on generalizing P with
  | empty => simp [cell, moment]
  | @insert i N hi ih =>
    have hiP : i ∉ P := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
    have hnot : i ∉ P ∪ N := by simp [hiP, hi]
    have hd : Disjoint P N := disjoint_of_subset_right (subset_insert _ _) hdis
    have hdi : Disjoint (insert i P) N := by simp [disjoint_insert_left, hi, hd]
    have heq : insert i P ∪ N = P ∪ insert i N := by rw [union_insert, insert_union]
    have hlt : (P ∪ N).card < (P ∪ insert i N).card := by
      rw [union_insert, card_insert_of_notMem hnot]
      omega
    have hs : P ∪ N ⊆ P ∪ insert i N := by
      rw [union_insert]
      exact subset_insert _ _
    have hz := hzero _ hs hlt
    rw [cell_insert, ih P hd (fun U hu hh => hzero U (hu.trans hs) (hh.trans hlt)), hz, mul_zero,
      ih (insert i P) hdi (by rw [heq]; exact hzero), heq, card_insert_of_notMem hi, pow_succ]
    simp

theorem shatters_of_min_moment {μ : F → K} {S : Finset α}
    (hs : moment μ S ≠ 0)
    (hmin : ∀ U : Finset α, U ⊆ S → U.card < S.card → moment μ U = 0) : F.Shatters S := by
  intro T ht
  have hu : T ∪ (S \ T) = S := union_sdiff_of_subset ht
  have hd : Disjoint T (S \ T) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hne : cell μ T (S \ T) ≠ 0 := by
    rw [cell_formula μ _ _ hd (by rw [hu]; exact hmin), hu]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs
  by_contra h
  apply hne
  refine sum_eq_zero ?_
  intro A _
  apply if_neg
  rintro ⟨hta, hdis⟩
  apply h
  refine ⟨A.val, A.property, Subset.antisymm ?_ (subset_inter ht hta)⟩
  intro i hi
  by_contra hnot
  exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hnot⟩)
    (mem_inter.mp hi).2

theorem moments_vanish_on {μ : F → K} (hvc : F.vcDim ≤ d)
    (S : Finset α) (hzero : ∀ U : Finset α, U ⊆ S → U.card ≤ d → moment μ U = 0) :
    moment μ S = 0 := by
  generalize hc : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_contra hne
    have hsh := shatters_of_min_moment hne
      (fun U hus hu => ih U.card (by omega) U
        (fun T htu ht => hzero T (htu.trans hus) ht) rfl)
    exact hne (hzero S Subset.rfl (hsh.card_le_vcDim.trans hvc))

theorem moments_vanish {μ : F → K} (hvc : F.vcDim ≤ d)
    (hzero : ∀ U : Finset α, U.card ≤ d → moment μ U = 0) (S : Finset α) :
    moment μ S = 0 :=
  moments_vanish_on hvc S (fun U _ hu => hzero U hu)

theorem moment_member (μ : F → K) (hac : IsAC F) (A : F) : moment μ A.val = μ A := by
  unfold moment
  rw [sum_eq_single A]
  · simp
  · intro B _ hne
    exact if_neg (fun h => hne (Subtype.ext (hac A.val A.property B.val B.property h).symm))
  · intro h
    exact (h (mem_univ _)).elim

theorem low_moments_injective {μ : F → K} (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hzero : ∀ U : Finset α, U.card ≤ d → moment μ U = 0) : μ = 0 := by
  ext A
  exact (moment_member μ hac A).symm.trans (moments_vanish hvc hzero _)

def incidence (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α)) : (F → K) →ₗ[K] (shadow d F → K) where
  toFun μ T := moment μ T.val
  map_add' μ ν := by
    funext T
    simp only [moment, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun A _ => by split <;> simp)
  map_smul' c μ := by
    funext T
    simp only [moment, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun A _ => by split <;> simp)

theorem exact_moments_zero {μ : F → K} (h : incidence K d F μ = 0)
    (T : Finset α) (ht : T.card = d) : moment μ T = 0 := by
  by_cases ht' : T ∈ shadow d F
  · exact congrFun h ⟨T, ht'⟩
  · exact sum_eq_zero fun A _ =>
      if_neg fun hta => ht' (mem_shadow.mpr ⟨ht, A.val, A.property, hta⟩)

theorem card_le_shadow_of_injective (h : Function.Injective (incidence K d F)) :
    F.card ≤ (shadow d F).card := by
  have hr := LinearMap.finrank_le_finrank_of_injective h
  simpa only [Module.finrank_pi, Fintype.card_coe] using hr


variable [Fintype α]

theorem cell_complement (μ : F → K) (hac : IsAC F) (A : F) :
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
theorem moment_sub_point (μ : F → K) (A : F) (c : K) (S : Finset α) :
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

theorem eq_empty_moment {μ : F → K} (hac : IsAC F) (hvc : F.vcDim ≤ d) (A : F)
    (hzero : ∀ T : Finset α, T ⊆ univ \ A.val → T.Nonempty → T.card ≤ d →
      moment μ T = 0) :
    μ A = moment μ ∅ := by
  let R := univ \ A.val
  let ν : F → K := fun B => μ B - (if A = B then moment μ ∅ else 0)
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

end VCShadow.FieldProof

#print axioms VCShadow.FieldProof.low_moments_injective
#print axioms VCShadow.FieldProof.eq_empty_moment
