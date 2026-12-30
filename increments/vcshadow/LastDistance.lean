import ClosePartners

/-!
# Two criteria when the smaller-side distance between ranks is at least d-1
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m k : ℕ}

theorem few_close_lower (hm : k+1 < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → k ≤ (A \ B).card)
    (hc : (closeLower (k+1) F).card + k ≤ m) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  refine NoPattern.classify ?_ (by omega) hne hac hv (fun A ha => hm.trans_le (hl A ha))
  intro Q I h
  have hle := h.min_distance hr
  have := h.small
  have := h.many_lower hv (by omega) hl
  omega

theorem partner_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → k ≤ (A \ B).card)
    (hp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A.card ≤ B.card → (A \ B).card ≤ k+1 →
      (partners k F A B).card < 2^k) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  refine NoPattern.classify ?_ (by omega) hne hac hv hl
  intro Q I h
  obtain ⟨A,ha,B,hb,hn,hle,hc,hh⟩ := h.partners hv hl rfl hr
  exact (hp A ha B hb hn hle hc).not_ge hh

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.few_close_lower
#print axioms VCShadow.FieldProof.partner_shadow
