import FieldMoments

/-!
# Local linear certificates for shadow incidence

One weight vector for each face below d, including the empty face.
All equations are only imposed on members containing that face.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {d : ℕ} {F : Finset (Finset α)} {w : α → K} {c : K}
    {B S T P N E : Finset α} {μ : F → K}

def Normalized (F : Finset (Finset α)) (S : Finset α) (w : α → K) : Prop :=
  ∀ A ∈ F, S ⊆ A → ∑ i ∈ A \ S, w i = 1

def LinkSystem (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, S.card < d → InHull F S → ∃ w : α → K, Normalized F S w

theorem cell_formula_between (μ : F → K) (P N : Finset α) (hdis : Disjoint P N)
    (hz : ∀ U : Finset α, P ⊆ U → U ⊆ P ∪ N → U.card < (P ∪ N).card → moment μ U = 0) :
    cell μ P N = (-1 : K) ^ N.card * moment μ (P ∪ N) := by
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

theorem Normalized.cell_sum (h : Normalized F B w)
    (μ : F → K) (hbp : B ⊆ P) (N : Finset α) :
    (1 - ∑ i ∈ P \ B, w i) * cell μ P N =
      ∑ i ∈ univ \ (P ∪ N), w i * cell μ (insert i P) N := by
  have rem (A : Finset α) (ha : A ∈ F) (hp : P ⊆ A) :
      (∑ i ∈ A \ P, w i) = 1 - ∑ i ∈ P \ B, w i := by
    have hs : P \ B ⊆ A \ B := sdiff_subset_sdiff hp Subset.rfl
    have he : (A \ B) \ (P \ B) = A \ P := by
      ext i
      have hi : i ∈ B → i ∈ P := fun hi => hbp hi
      simp only [mem_sdiff]
      tauto
    have hh := sum_sdiff (f := w) hs
    rw [he,h A ha (hbp.trans hp)] at hh
    exact eq_sub_of_add_eq hh
  unfold cell
  simp_rw [mul_sum]
  rw [sum_comm (s := univ \ (P ∪ N))]
  refine sum_congr rfl ?_
  intro A _
  by_cases hpa : P ⊆ A.val
  · by_cases hna : Disjoint N A.val
    · rw [if_pos ⟨hpa, hna⟩, ← rem A.val A.property hpa, sum_mul]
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

theorem Normalized.moment_sum (h : Normalized F B w) (μ : F → K) (hbp : B ⊆ P) :
    (1 - ∑ i ∈ P \ B, w i) * moment μ P =
      ∑ i ∈ univ \ P, w i * moment μ (insert i P) := by
  simpa [cell,moment] using h.cell_sum μ hbp ∅

theorem LinkSystem.propagate (h : LinkSystem K d F) (hs : S.card ≤ d)
    (hz : ∀ T, S ⊆ T → T.card = d → moment μ T = 0) : moment μ S = 0 := by
  generalize hk : d - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases hs.eq_or_lt with he | hlt
    · exact hz S Subset.rfl he
    by_cases hh : InHull F S
    · obtain ⟨w,hw⟩ := h S hlt hh
      have he := hw.moment_sum μ (Subset.rfl : S ⊆ S)
      rw [show S \ S = ∅ by simp,sum_empty,sub_zero,one_mul] at he
      rw [he]
      refine sum_eq_zero ?_
      intro i hi
      have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
      rw [ih (d - (insert i S).card) (by omega) (S := insert i S) (by omega)
        (fun T hT => hz T ((subset_insert _ _).trans hT)) rfl,mul_zero]
    exact sum_eq_zero fun A _ => if_neg fun ha => hh ⟨A.val,A.property,ha⟩

theorem LinkSystem.independent (h : LinkSystem K d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) : Function.Injective (incidence K d F) := by
  intro μ ν he
  have hz : incidence K d F (μ - ν) = 0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (low_moments_injective hac hv fun _ hs =>
    h.propagate hs (fun T _ hc => exact_moments_zero hz T hc))

theorem LinkSystem.bound (h : LinkSystem K d F) (hac : IsAC F) (hv : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (h.independent hac hv)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LinkSystem.independent
#print axioms VCShadow.FieldProof.LinkSystem.bound
