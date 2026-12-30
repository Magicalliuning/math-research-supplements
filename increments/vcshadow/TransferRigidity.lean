import FaceTransfer
import SwapRigidity

/-!
# From all trace bounds to equality on a single support

A transfer to the actual d-shadow restricts to each exchange family.
The trace bound gives the reverse exchange inequality at equality.
The exchange families can therefore be classified by induction on d.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {c : Finset α → K} {d k : ℕ}

theorem cut_as_trace (F : Finset (Finset α)) (x y : α) :
    cut x y F = traces ((univ.erase x).erase y) F := by
  unfold cut project traces
  rw [image_image]
  refine image_congr ?_
  intro A _
  ext i
  simp only [Function.comp_apply,mem_erase,mem_inter,mem_univ]
  tauto

theorem Coherent.swaps (h : Coherent (k+1) F c) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (he : F.card = (shadow (k+1) F).card) (x y : α) :
    (twins x y F).card = (shadow k (twins x y F)).card ∧
    shadow k (twins x y F) = twins x y (shadow (k+1) F) := by
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have h3 : (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card := by
    rw [cut_as_trace,cut_as_trace]
    exact h.transfer.traces_le hv _
  have h4 := (h.exchange hac x y).transfer.bound (double_vc (project_vc hv x) y)
  have hsub := shadow_twins (k := k) hac x y
  have h5 := card_le_card hsub
  exact ⟨by omega,eq_of_subset_of_card_le hsub (by omega)⟩

theorem Coherent.rigidity (h : Coherent d F c) (hd : 1 ≤ d)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (he : F.card = (shadow d F).card) : Layer d F := by
  induction d, hd using Nat.le_induction generalizing F c with
  | base =>
    refine (noGap_shadow (by decide : 1 ≤ 1) hne hac hv hl ?_).2.mp he
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    have hall : ExactAll k F := by
      intro x y hy
      obtain ⟨heq,he'⟩ := h.swaps hac hv he x y
      obtain ⟨hxy,A,ha,hxa,hya⟩ := mem_nbr.mp hy
      obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
        have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
        omega)
      obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
      simp only [mem_insert,mem_singleton,not_or] at hzn
      have hs := shadow_twins_support hk hl hxy.symm ha hxa hya hza hzn.1 hzn.2
      rw [← he'] at hs
      obtain ⟨T,ht,_⟩ := mem_used.mp hs
      obtain ⟨_,B,hb,_⟩ := mem_shadow.mp ht
      exact ⟨hy,ih (h.exchange hac x y) ⟨B,hb⟩ (twins_ac hac x y)
        (double_vc (project_vc hv x) y) (twins_rank hac hl x y) heq,he'⟩
    exact hall.layer hk hne hac hv hl

theorem Coherent.classify (h : Coherent d F c) (hd : 1 ≤ d)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  ⟨h.transfer.bound hv,h.rigidity hd hne hac hv hl,layer_eq_card⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Coherent.swaps
#print axioms VCShadow.FieldProof.Coherent.classify
