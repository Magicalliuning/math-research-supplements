import PeelTransfer

/-!
# The actual shadow theorem by iterative removal of one-rank stars

A rank-specific point in each nonuniform subfamily suffices. The
point can change as the family shrinks. The bound uses the ordinary
rational inclusion matrix, and the classification uses connected
projections on a terminal member.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q S : Finset α} {d : ℕ} {x y : α}

theorem rank_tests_nz (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, d ≤ A.card) :
    TestNZ F card (rankCoeff d) := by
  intro A ha S hs
  have := hl _ ha
  have := hs.card_le_vcDim.trans hv
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

theorem rank_tests_row (hv : F.vcDim ≤ d) (A : F) (S : Finset α) (hs : F.Shatters S) :
    moment (row d F A.val) S = if S ⊆ A.val then rankCoeff d A.val.card S else 0 := by
  have hS := hs.card_le_vcDim.trans hv
  have hh (U : shadow d F) :
      (if S ⊆ U.val then row d F A.val U else 0) =
      (if S ⊆ U.val ∧ U.val ⊆ A.val then (1:ℚ) else 0) := by
    by_cases ht : S ⊆ U.val <;> simp [ht,row]
  unfold moment
  simp_rw [hh]
  by_cases hsa : S ⊆ A.val
  · have hhA : InHull F A.val := ⟨_,A.property,Subset.rfl⟩
    rw [if_pos hsa,← sum_filter,sum_const,nsmul_eq_mul,mul_one,fibre_card hhA hsa d hS]
    rfl
  rw [if_neg hsa]
  exact sum_eq_zero fun _ _ => if_neg fun hh' => hsa (hh'.1.trans hh'.2)

variable [Fintype α]

theorem Peel.rank (h : Peel F Q card) (hv : F.vcDim ≤ d)
    (hl : ∀ A ∈ F, d ≤ A.card) : Function.Injective (VCShadow.incidence d F) := by
  intro μ ν he
  have hz : VCShadow.incidence d F (μ-ν) = 0 := by rw [map_sub,he,sub_self]
  have hs := (incidence_as_sum d (μ-ν)).symm.trans hz
  have hi := h.independent (v := fun A : F => row d F A.val)
    (rank_tests_nz hv hl) (rank_tests_row hv)
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hi (μ-ν) hs))

theorem Peel.good (h : Peel F Q card) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hx : x ∈ Q) (hy : y ∈ Q) : GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact h.traces_le (v := fun A : F => row d F A.val)
    (rank_tests_nz hv (fun A ha => Nat.le_of_succ_le (hl A ha))) (rank_tests_row hv)
    (fun _ hn => mem_erase.mpr ⟨fun he => hn (he.symm ▸ hy),
      mem_erase.mpr ⟨fun he => hn (he.symm ▸ hx),mem_univ _⟩⟩)

theorem peel_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (h : Peel F ∅ card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  induction d, hd using Nat.le_induction generalizing F with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    obtain ⟨B,hB,hb⟩ := h.terminal hne
    have hc : ConnectedOn B (ExactSwap k F) := by
      intro C hC hn
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hC.2
      have hxB := hC.1 hx
      have hyB := (mem_sdiff.mp hy).1
      have hyx : y ∈ nbr x F := mem_nbr.mpr
        ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hx),B,hB,hxB,hyB⟩
      exact ⟨x,hx,y,hy,exact_of_local hk hac hl (le_of_not_gt hlt) hyx
        (hb.good hv hl hxB hyB) (fun hD => ih hD (twins_ac hac x y)
          (double_vc (project_vc hv x) y) (twins_rank hac hl x y)
          (hb.exchanges hac hxB y).forget)⟩
    exact connected_shadow hc hk hac hv hl hB

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Peel.rank
#print axioms VCShadow.FieldProof.peel_shadow
