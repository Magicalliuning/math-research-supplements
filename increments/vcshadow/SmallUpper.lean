import UniqueLabels

/-!
# At most m+2 rows above an arbitrary minimum m > d

The full classification follows on unrestricted supports and with any
number of ranks. No lower-dimensional conjecture is assumed.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d k m : ℕ}

theorem SparseOverflow.impossible (h : SparseOverflow k m F) (hne : (upper m F).Nonempty)
    (hfew : (upper m F).card ≤ m+2) : False := by
  obtain ⟨B,hb⟩ := hne
  have hcb := (upper_iff.mp hb).2
  have hm := h.room
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < B.card by omega)
  obtain ⟨Q,_,_,hq,he⟩ := h.core hb hu hv huv
  obtain ⟨hc,A,ha⟩ := hq.labels h.ac hfew
  have hmax : (A \ Q).card < k+1 := by
    by_contra! hge
    exact (show (traces Q (shadow (k+1) F)).card < (traces Q F).card from he).not_ge
      (full_traces_shadow h.vc (upper_iff.mp ha.center).1 ha.inside hge)
  obtain ⟨x,hx,y,hy,hxy,hh⟩ := ha.unavoidable (by omega)
  obtain ⟨R,hxr,hyr,hR,_⟩ := h.core ha.center (ha.inside hx) (ha.inside hy) hxy
  obtain ⟨_,C,hc'⟩ := hR.labels h.ac hfew
  exact (hh R C hc').elim hxr hyr

theorem few_above_two (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hk : (upper m F).card ≤ m+2) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hl : Large d F := fun A ha => hdm.trans_le (hm A ha)
  rcases (upper m F).eq_empty_or_nonempty with hem | hU
  · refine uniform_shadow hd hne hac hv hl (r := m) ?_
    intro A ha
    exact le_antisymm (le_of_not_gt fun h =>
      notMem_empty A (hem ▸ upper_iff.mpr ⟨ha,h⟩)) (hm A ha)
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  cases d with
  | zero => omega
  | succ k =>
    by_cases hk0 : k = 0
    · subst k
      refine noGap_shadow (by decide) hne hac hv hl ?_
      intro S μ hgap
      have := card_pos.mpr hgap.1
      have := hgap.2.1
      omega
    have ho : SparseOverflow k m F := ⟨by omega,hdm,hac,hv,hm,by omega,le_of_not_gt hlt⟩
    exact (ho.impossible hU hk).elim

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.SparseOverflow.impossible
#print axioms VCShadow.FieldProof.few_above_two
