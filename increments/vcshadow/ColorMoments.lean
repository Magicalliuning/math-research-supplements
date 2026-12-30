import SeparatedLevels

/-!
# Inclusion moments when each exterior point sees only one color

A color specifies an entire system of nonzero multipliers for the low
tests. Every row contained in Q has the same color. Each individual
point outside Q occurs in rows of only one color, which can depend
on the point. Rows on distinct sides may overlap arbitrarily in Q.
-/
namespace VCShadow.FieldProof
open Finset
variable {α γ K : Type*} [DecidableEq α] [Field K]
    {F : Finset (Finset α)} {d : ℕ} {Q S N : Finset α}
    {r : F → γ} {μ : F → K} {c : γ → Finset α → K}

structure Coloring (F : Finset (Finset α)) (Q : Finset α) (r : F → γ) : Prop where
  inside : ∀ A B : F, A.val ⊆ Q → B.val ⊆ Q → r A = r B
  outside : ∀ i ∉ Q, ∀ A B : F, i ∈ A.val → i ∈ B.val → r A = r B

def reweight (μ : F → K) (r : F → γ) (g : γ → K) (A : F) := μ A * g (r A)

theorem cell_reweight (μ : F → K) (r : F → γ) (f g : γ → K)
    (hz : cell (reweight μ r f) S N = 0) (hn : ∀ A : F, f (r A) ≠ 0)
    (hs : ∀ A B : F, S ⊆ A.val → S ⊆ B.val → Disjoint N A.val → Disjoint N B.val →
      r A = r B) :
    cell (reweight μ r g) S N = 0 := by
  by_cases hh : ∃ A : F, S ⊆ A.val ∧ Disjoint N A.val
  · obtain ⟨A,ha,hd⟩ := hh
    apply mul_right_cancel₀ (hn A)
    rw [zero_mul]
    have he : cell (reweight μ r g) S N * f (r A) =
        cell (reweight μ r f) S N * g (r A) := by
      unfold cell reweight
      rw [sum_mul,sum_mul]
      refine sum_congr rfl ?_
      intro B _
      by_cases hb : S ⊆ B.val ∧ Disjoint N B.val
      · rw [if_pos hb,if_pos hb,hs B A hb.1 ha hb.2 hd,mul_right_comm]
      rw [if_neg hb,if_neg hb,zero_mul,zero_mul]
    rw [he,hz,zero_mul]
  exact sum_eq_zero fun A _ => if_neg (fun ha => hh ⟨A,ha⟩)

theorem moment_reweight (h : Coloring F Q r)
    (hn : ∀ A : F, ∀ T : Finset α, T.card ≤ d → c (r A) T ≠ 0)
    (hz : ∀ T : Finset α, T.card ≤ d → moment (reweight μ r (fun j => c j T)) T = 0)
    (hs : S.card ≤ d) (hout : ¬ S ⊆ Q) (g : γ → K) :
    moment (reweight μ r g) S = 0 := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hout
  have hc := cell_reweight (S := S) (N := ∅) μ r (fun j => c j S) g
    (by simpa [cell,moment] using hz S hs) (fun A => hn A S hs) (by
      intro A B ha hb _ _
      exact h.outside i (mem_sdiff.mp hi).2 A B (ha (mem_sdiff.mp hi).1) (hb (mem_sdiff.mp hi).1))
  simpa [cell,moment] using hc

theorem exterior_cell (h : Coloring F Q r) (f g : γ → K)
    (hn : ∀ A : F, f (r A) ≠ 0) (hs : S ⊆ Q) (hx : Disjoint N Q)
    (hz : ∀ U ⊆ S ∪ N, moment (reweight μ r f) U = 0) :
    cell (reweight μ r g) S N = moment (reweight μ r g) S := by
  induction N using Finset.induction_on with
  | empty => simp [cell,moment]
  | @insert i N hi ih =>
    obtain ⟨hiq,hd⟩ := disjoint_insert_left.mp hx
    have hs' : Disjoint S N := disjoint_of_subset_left hs hd.symm
    have hsub : S ∪ N ⊆ S ∪ insert i N := union_subset_union Subset.rfl (subset_insert _ _)
    have he : insert i S ∪ N = S ∪ insert i N := by rw [insert_union,union_insert]
    have ht : cell (reweight μ r f) (insert i S) N = 0 := by
      rw [cell_formula _ _ _ (disjoint_insert_left.mpr ⟨hi,hs'⟩) (by
        rw [he];exact fun U hu _ => hz U hu),he,hz _ Subset.rfl,mul_zero]
    have hc := cell_reweight μ r f g ht hn (fun A B ha hb _ _ =>
      h.outside i hiq A B (ha (mem_insert_self _ _)) (hb (mem_insert_self _ _)))
    rw [cell_insert,hc,sub_zero,ih hd (fun U hu => hz U (hu.trans hsub))]

variable [Fintype α]

theorem color_zero (h : Coloring F Q r) (hv : F.vcDim ≤ d)
    (hn : ∀ A : F, ∀ T : Finset α, T.card ≤ d → c (r A) T ≠ 0)
    (hz : ∀ T : Finset α, T.card ≤ d → moment (reweight μ r (fun j => c j T)) T = 0)
    (hs : S.card ≤ d) (g : γ → K) : moment (reweight μ r g) S = 0 := by
  generalize hc : S.card = n
  induction n using Nat.strong_induction_on generalizing S g with
  | h n ih =>
    by_cases hsq : S ⊆ Q
    · let f := fun j => c j S
      let X := S ∪ (univ \ Q)
      have hlow (U : Finset α) (hu : U ⊆ X) (ht : U.card ≤ d) :
          moment (reweight μ r f) U = 0 := by
        by_cases huq : U ⊆ Q
        · have hus : U ⊆ S := fun _ hi => (mem_union.mp (hu hi)).resolve_right
            (fun hh => (mem_sdiff.mp hh).2 (huq hi))
          by_cases he : U = S
          · subst U;exact hz _ hs
          have hlt := card_lt_card (show U ⊂ S from ⟨hus,fun hh => he (Subset.antisymm hus hh)⟩)
          exact ih U.card (by omega) ht f rfl
        exact moment_reweight h hn hz ht huq f
      have hall (U : Finset α) (hu : U ⊆ X) :=
        moments_vanish_on hv U (fun T hT => hlow T (hT.trans hu))
      have hd : Disjoint S (univ \ Q) := disjoint_of_subset_left hsq disjoint_sdiff
      have hcell : cell (reweight μ r f) S (univ \ Q) = 0 := by
        rw [cell_formula _ _ _ hd (fun U hu _ => hall U hu),hall X Subset.rfl,mul_zero]
      have hne (A : F) : f (r A) ≠ 0 := hn A S hs
      have hsub (A : F) (ha : Disjoint (univ \ Q) A.val) : A.val ⊆ Q := by
        intro i hi
        by_contra hn'
        exact disjoint_left.mp ha (mem_sdiff.mpr ⟨mem_univ _,hn'⟩) hi
      have hg := cell_reweight μ r f g hcell hne (fun A B _ _ ha hb =>
        h.inside A B (hsub A ha) (hsub B hb))
      rw [← exterior_cell h f g hne hsq
        (show Disjoint (univ \ Q) Q from disjoint_sdiff.symm) hall]
      exact hg
    exact moment_reweight h hn hz hs hsq g

theorem color_injective (h : Coloring F Q r) (hv : F.vcDim ≤ d)
    (hn : ∀ A : F, ∀ T : Finset α, T.card ≤ d → c (r A) T ≠ 0)
    (hz : ∀ T : Finset α, T.card ≤ d → moment (reweight μ r (fun j => c j T)) T = 0) :
    μ = 0 := by
  apply low_zero_any hv
  intro S hs
  simpa [moment,reweight] using color_zero h hv hn hz hs (fun _ => 1)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.color_zero
#print axioms VCShadow.FieldProof.color_injective
