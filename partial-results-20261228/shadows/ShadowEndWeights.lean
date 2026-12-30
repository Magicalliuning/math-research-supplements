import ShadowDisjointLift

/-!
# Separating the two extreme interior ranks

The coefficient on an r-subset whose complement is a member of
size |Q|-r comes only from that member. Larger members pair to zero
against a measure with all low moments zero.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {Q B S : Finset α} {d : ℕ} {μ : F → ℚ}

def EndLevels (d : ℕ) (Q : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, d+1 < A.card → (Q \ A).card ≤ d+1

def NoOpposite (r : ℕ) (Q : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = r → Q \ A ∉ F

def boundaryLift (Q : Finset α) (d : ℕ) (μ : F → ℚ) (T : Q.powersetCard (d+1)) : ℚ :=
  if Q \ T.val ∈ F then upperLift Q d μ T else 0

theorem upper_off (hq : 2*(d+1) ≤ Q.card) (hlevels : EndLevels d Q F)
    (R : Q.powersetCard (d+1)) (hn : R.val ∉ F) :
    spread Q d μ R = avoid (upperLift Q d μ) R := by
  rw [upperLift_avoid hq hlevels]
  refine sum_congr rfl ?_
  intro A _
  by_cases h : R.val ⊆ A.val
  · have hlt : d+1 < A.val.card := by
      have hc := (mem_powersetCard.mp R.property).2
      by_contra! hh
      exact hn ((eq_of_subset_of_card_le h (by omega)).symm ▸ A.property)
    rw [if_pos h, if_pos ⟨hlt,h⟩]
  · simp [h]

theorem upper_original (hq : 2*(d+1) ≤ Q.card) (hlevels : EndLevels d Q F)
    (hac : IsAC F) (R : Q.powersetCard (d+1)) (hr : R.val ∈ F) :
    avoid (upperLift Q d μ) R = 0 := by
  rw [upperLift_avoid hq hlevels]
  refine sum_eq_zero ?_
  intro A _
  apply if_neg
  rintro ⟨hlt,hra⟩
  have he := hac _ hr _ A.property hra
  exact hlt.ne ((mem_powersetCard.mp R.property).2.symm.trans (congrArg card he))

theorem upper_on_active (hq : 2*(d+1) ≤ Q.card) (hlevels : EndLevels d Q F)
    (hac : IsAC F) (R : Q.powersetCard (d+1)) (hn : avoid (upperLift Q d μ) R ≠ 0) :
    spread Q d μ R = avoid (upperLift Q d μ) R :=
  upper_off hq hlevels R (fun hr => hn (upper_original hq hlevels hac R hr))

theorem boundary_on_active (hq : 2*(d+1) ≤ Q.card) (hlevels : EndLevels d Q F)
    (hno : NoOpposite (d+1) Q F) (R : Q.powersetCard (d+1)) (hn : boundaryLift Q d μ R ≠ 0) :
    spread Q d μ R = avoid (upperLift Q d μ) R := by
  refine upper_off hq hlevels R ?_
  intro hr
  exact hn (if_neg (hno _ hr (mem_powersetCard.mp R.property).2))

theorem boundary_pair (hs : ∀ A ∈ F, A ⊆ Q) (hac : IsAC F)
    (hlevels : EndLevels d Q F) (v : Q.powersetCard (d+1) → ℚ)
    (hz : ∀ S : Finset α, S.card ≤ d → moment v S = 0) :
    pairing (upperLift Q d μ) v = pairing (boundaryLift Q d μ) v := by
  let g := fun (A : F) (T : Q.powersetCard (d+1)) =>
    if d+1 < A.val.card then topPiece Q d A.val (portion d μ A) T else 0
  have hdiff (T : Q.powersetCard (d+1)) :
      upperLift Q d μ T - boundaryLift Q d μ T =
        ∑ A : F, if Q \ T.val ∈ F then 0 else g A T := by
    unfold boundaryLift
    by_cases h : Q \ T.val ∈ F <;> simp [h,upperLift,g]
  apply sub_eq_zero.mp
  unfold pairing
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul, hdiff,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro A _
  by_cases hhigh : d+1 < A.val.card
  · have hcod := hlevels _ A.property hhigh
    by_cases he : (Q \ A.val).card = d+1
    · refine sum_eq_zero ?_
      intro T _
      by_cases hn : Q \ T.val ∈ F
      · simp [hn]
      · have hnot : ¬ Q \ A.val ⊆ T.val := by
          intro ht
          have hEq := eq_of_subset_of_card_le ht (by
            rw [he, (mem_powersetCard.mp T.property).2])
          have hComp : Q \ T.val = A.val := by
            rw [← hEq]
            ext i
            have h1 : i ∈ A.val → i ∈ Q := fun hi => hs _ A.property hi
            simp only [mem_sdiff]
            tauto
          exact hn (hComp.symm ▸ A.property)
        simp only [g,if_pos hhigh,topPiece,if_neg hnot,ite_self,zero_mul]
    · let c := portion d μ A /
        (((Q.card-(d+1))-(Q \ A.val).card).choose ((d+1)-(Q \ A.val).card) : ℚ)
      have hlow : (Q \ A.val).card ≤ d := by omega
      calc
        _ = c * moment v (Q \ A.val) := by
          unfold moment
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro T _
          by_cases ht : Q \ A.val ⊆ T.val
          · have hnot : Q \ T.val ∉ F := by
              intro hmem
              have hsub : Q \ T.val ⊆ A.val := by
                intro i hi
                by_contra hn
                exact (mem_sdiff.mp hi).2 (ht (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hn⟩))
              have heq := hac _ hmem _ A.property hsub
              have hh := congrArg card heq
              rw [card_sdiff_of_subset (mem_powersetCard.mp T.property).1,
                (mem_powersetCard.mp T.property).2] at hh
              rw [card_sdiff_of_subset (hs _ A.property)] at hlow
              have h1 := card_le_card (mem_powersetCard.mp T.property).1
              rw [(mem_powersetCard.mp T.property).2] at h1
              omega
            simp only [if_neg hnot,g,if_pos hhigh,topPiece,if_pos ht,c]
          · simp only [g,if_pos hhigh,topPiece,if_neg ht,ite_self,zero_mul,mul_zero]
        _ = 0 := by rw [hz _ hlow, mul_zero]
  · simp [g,hhigh]

theorem boundary_eq (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hlevels : EndLevels d Q F) (hno : NoOpposite (d+1) Q F)
    (hz : ∀ S : Finset α, S.card ≤ d → moment (spread Q d μ) S = 0) :
    upperLift Q d μ = boundaryLift Q d μ ∧
    ∀ S : Finset α, S.card = d → moment (upperLift Q d μ) S = 0 := by
  apply avoid_energy_rigidity hq (upperLift Q d μ) (boundaryLift Q d μ)
    (spread Q d μ) hz (upper_on_active hq.le hlevels hac)
    (boundary_on_active hq.le hlevels hno) _ (boundary_pair hs hac hlevels _ hz)
  intro T ht
  by_cases h : Q \ T.val ∈ F
  · exact (if_pos h).symm
  · exact (ht (if_neg h)).elim

end VCShadow
