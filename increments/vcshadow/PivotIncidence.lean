import FieldRigidity

/-!
# Replacing one top coordinate by the constant

A normalized link equation on nonempty faces is enough in arbitrary
characteristic. The pivot can be any actual d-face. The proof uses
the empty trace outside a member to recover the lost coordinate.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d : ℕ} {U T S E : Finset α} {μ : F → K}

def PositiveSystem (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card < d → InHull F S → ∃ w : α → K, Normalized F S w

def pivot (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α)) (U : Finset α) :
    (F → K) →ₗ[K] (shadow d F → K) where
  toFun μ T := moment μ (if T.val = U then ∅ else T.val)
  map_add' μ ν := by
    funext T
    simp only [moment,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro A _
    by_cases h : (if T.val = U then ∅ else T.val) ⊆ A.val <;> simp only [h,if_true,if_false,add_zero]
  map_smul' c μ := by
    funext T
    simp only [moment,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl ?_
    intro A _
    by_cases h : (if T.val = U then ∅ else T.val) ⊆ A.val <;> simp only [h,if_true,if_false,mul_zero]

theorem absent_zero (μ : F → K) (hc : S.card = d) (hn : S ∉ shadow d F) :
    moment μ S = 0 :=
  sum_eq_zero fun A _ => if_neg (fun hs => hn (mem_shadow.mpr ⟨hc,A.val,A.property,hs⟩))

variable [Fintype α]

theorem PositiveSystem.propagate (h : PositiveSystem K d F) (hne : S.Nonempty)
    (hs : S.card ≤ d) (hz : ∀ T, S ⊆ T → T.card = d → moment μ T = 0) :
    moment μ S = 0 := by
  generalize hk : d - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases hs.eq_or_lt with he | hlt
    · exact hz S Subset.rfl he
    by_cases hh : InHull F S
    · obtain ⟨w,hw⟩ := h S hne hlt hh
      have he := hw.moment_sum μ (Subset.rfl : S ⊆ S)
      rw [show S \ S = ∅ by simp,sum_empty,sub_zero,one_mul] at he
      rw [he]
      refine sum_eq_zero ?_
      intro i hi
      have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
      rw [ih (d - (insert i S).card) (by omega) (S := insert i S) (insert_nonempty _ _)
        (by omega) (fun T hT => hz T ((subset_insert _ _).trans hT)) rfl,mul_zero]
    exact sum_eq_zero fun A _ => if_neg fun ha => hh ⟨A.val,A.property,ha⟩

theorem PositiveSystem.vanish_above (h : PositiveSystem K d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hz : moment μ ∅ = 0)
    (hsub : ∀ S : Finset α, S.card = d → ¬ S ⊆ E → moment μ S = 0) :
    moment μ E = 0 := by
  refine sum_eq_zero ?_
  intro A _
  by_cases he : E ⊆ A.val
  · rw [if_pos he,eq_empty_moment (μ := μ) hac hv A ?_,hz]
    intro P hp hne hc
    refine h.propagate hne hc ?_
    intro S hps hsc
    apply hsub S hsc
    intro hs
    obtain ⟨i,hi⟩ := hne
    exact (mem_sdiff.mp (hp hi)).2 (he (hs (hps hi)))
  rw [if_neg he]

theorem PositiveSystem.pivot_injective (h : PositiveSystem K d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hu : U ∈ shadow d F) :
    Function.Injective (pivot K d F U) := by
  intro κ ν he
  have hz : pivot K d F U (κ - ν) = 0 := by rw [map_sub,he,sub_self]
  have h0 : moment (κ - ν) ∅ = 0 := by
    have hx := congrFun hz ⟨U,hu⟩
    change moment (κ - ν) (if U = U then ∅ else U) = 0 at hx
    simpa only [if_true] using hx
  have hother (R : Finset α) (hc : R.card = d) (hn : R ≠ U) : moment (κ - ν) R = 0 := by
    by_cases hr : R ∈ shadow d F
    · have hx := congrFun hz ⟨R,hr⟩
      change moment (κ - ν) (if R = U then ∅ else R) = 0 at hx
      rwa [if_neg hn] at hx
    exact absent_zero _ hc hr
  have hU := h.vanish_above (E := U) hac hv h0 (fun R hc hn =>
    hother R hc (fun e => hn e.subset))
  refine sub_eq_zero.mp (low_moments_injective hac hv ?_)
  intro S hs
  rcases S.eq_empty_or_nonempty with rfl | hn
  · exact h0
  refine h.propagate hn hs ?_
  intro R _ hc
  by_cases hr : R = U
  · rwa [hr]
  exact hother R hc hr

theorem PositiveSystem.bound (h : PositiveSystem K d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A,ha⟩
  · simp
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (Nat.le_of_succ_le (hl A ha))
  have hr := LinearMap.finrank_le_finrank_of_injective
    (h.pivot_injective hac hv (mem_shadow.mpr ⟨hc,A,ha,ht⟩))
  simpa only [Module.finrank_pi,Fintype.card_coe] using hr

theorem PositiveSystem.difference_row (h : PositiveSystem K d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (he : F.card = (shadow d F).card)
    (hu : U ∈ shadow d F) (ht : T ∈ shadow d F) (hne : T ≠ U)
    (hue : U ⊆ E) (hte : T ⊆ E) :
    ∃ ν : F → K, moment ν T = 1 ∧ moment ν E = 0 ∧
      ∀ S : Finset α, S.card ≤ d → ¬ S ⊆ U → ¬ S ⊆ T → moment ν S = 0 := by
  have hsur : Function.Surjective (pivot K d F U) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := pivot K d F U) ?_).mp (h.pivot_injective hac hv hu)
    simpa only [Module.finrank_pi,Fintype.card_coe] using he
  obtain ⟨ν,hν⟩ := hsur (fun R => if R.val = T then 1 else 0)
  have h0 : moment ν ∅ = 0 := by
    have hh := congrFun hν ⟨U,hu⟩
    change moment ν (if U = U then ∅ else U) = if U = T then 1 else 0 at hh
    rwa [if_pos rfl,if_neg hne.symm] at hh
  have h1 : moment ν T = 1 := by
    have hh := congrFun hν ⟨T,ht⟩
    change moment ν (if T = U then ∅ else T) = if T = T then 1 else 0 at hh
    rwa [if_neg hne,if_pos rfl] at hh
  have htop (R : Finset α) (hc : R.card = d) (hru : R ≠ U) (hrt : R ≠ T) :
      moment ν R = 0 := by
    by_cases hr : R ∈ shadow d F
    · have hh := congrFun hν ⟨R,hr⟩
      change moment ν (if R = U then ∅ else R) = if R = T then 1 else 0 at hh
      rwa [if_neg hru,if_neg hrt] at hh
    exact absent_zero _ hc hr
  refine ⟨ν,h1,h.vanish_above hac hv h0 (fun R hc hn =>
    htop R hc (fun e => hn (e.subset.trans hue)) (fun e => hn (e.subset.trans hte))),?_⟩
  intro S hs hsu hst
  have hn : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hh
    · exact (hsu (empty_subset _)).elim
    exact hh
  exact h.propagate hn hs fun _ hR hcr =>
    htop _ hcr (fun e => hsu (hR.trans e.subset)) (fun e => hst (hR.trans e.subset))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PositiveSystem.pivot_injective
#print axioms VCShadow.FieldProof.PositiveSystem.bound
#print axioms VCShadow.FieldProof.PositiveSystem.difference_row
