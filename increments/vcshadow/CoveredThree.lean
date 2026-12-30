import CoveredStar

/-!
# A pair cover in dimension three, and a descent in all dimensions

When an upper swap exists the only lower-dimensional instance
required is its exchange family. This too has two adjacent ranks.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m k : ℕ} {x y : α}

theorem PairCover.exclude_high (h : PairCover m F x y) (hk : 1 ≤ k) (hm : k+2 ≤ m)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hbad : (shadow (k+1) F).card ≤ F.card)
    (hlower : (twins x y F).card ≤ (shadow k (twins x y F)).card ∧
      ((twins x y F).card = (shadow k (twins x y F)).card ↔ Layer k (twins x y F))) :
    ∀ T ∈ twins x y F, T.card ≠ m := by
  intro T ht htc
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have h3 := h.primary (by omega : k+1 ≤ m) hv
  have h4 := card_le_card (shadow_twins (k := k) hac x y)
  obtain ⟨hle,hiff⟩ := hlower
  have he : (cut x y F).card = (cut x y (shadow (k+1) F)).card := by omega
  obtain ⟨s,Q,_,hq,hD⟩ := hiff.mp (by omega)
  have hs : s = m := by
    rw [hD] at ht
    exact (mem_powersetCard.mp ht).2.symm.trans htc
  subst s
  have hmax : ∀ A ∈ F, (restOf x y ∩ A).card ≤ m := h.fit
    (fun hh => notMem_erase _ _ (mem_erase.mp hh).2) (notMem_erase _ _)
  exact (show TopExchange k m F x y Q from
    ⟨hk,hm,hac,hv,h.minimum,hmax,he,hq,hD.symm.subset⟩).impossible

theorem PairCover.descend (h : PairCover m F x y) (hk : 1 ≤ k) (hm : k+2 ≤ m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hs : ∀ G : Finset (Finset α), G.Nonempty → IsAC G → G.vcDim ≤ k → Large k G →
      (∀ A ∈ G, A.card = m-1 ∨ A.card = m) →
      G.card ≤ (shadow k G).card ∧ (G.card = (shadow k G).card ↔ Layer k G)) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  by_cases hlt : F.card < (shadow (k+1) F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hl : Large (k+1) F := fun A ha => hm.trans (h.minimum A ha)
  refine h.no_upper_swap hk (by omega) hne hac hv hl ?_
  intro T ht
  have hr (A : Finset α) (ha : A ∈ twins x y F) :
      A.card = m-1 ∨ A.card = m := by
    obtain ⟨hx,_,hA,_⟩ := twins_lift hac ha
    have := card_insert_of_notMem hx
    have := h _ hA
    omega
  exact h.exclude_high hk hm hac hv (le_of_not_gt hlt)
    (hs _ ⟨T,ht⟩ (twins_ac hac x y) (double_vc (project_vc hv x) y)
      (twins_rank hac hl x y) hr) T ht

theorem pair_cover_three (hm : 4 ≤ m) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (h : ∀ A ∈ F, A.card = m ∨
      (A.card = m+1 ∧ (x ∈ A ∨ y ∈ A))) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) :=
  PairCover.descend (k := 2) h (by decide) hm hne hac hv
    (fun _ hG ha hvc hl _ => dimension_two_shadow hG ha hvc hl)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairCover.descend
#print axioms VCShadow.FieldProof.pair_cover_three
