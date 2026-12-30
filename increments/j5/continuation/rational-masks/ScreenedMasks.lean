import QStrict
import RationalFace
import ShortMasks
import AmplifiedWedge

/-! The strict price, rational spectra and five-gap return use one
common frame. The frame still ranges over complex unitaries. -/
noncomputable section
namespace Qutrit.FixedPrice
open Qutrit.CommonList Qutrit.Ranges

def HardRates (V : Frame) (q : Rates) : Prop :=
  Regular V q ∧
    ∀ c : ℝ, 0 ≤ c → c ≤ 1/96 → (32*c)^2*realRates q 8 ≤ 81*(1-realRates q 8) →
      realRates q 8 + (1-realRates q 8)^2/8 + c*realRates q 8*(1-realRates q 8)
        < squareSum (realRates q)

theorem hardness {V : Frame} {q : Rates} (h : Regular V q)
    (hf : ¬ Valid (prefixFee (realRates q))) : HardRates V q := by
  refine ⟨h,?_⟩
  intro c hc hc' hr
  exact lt_of_not_ge fun he => hf (amplified_valid h.1.2.2.1 hc hc' hr he)

theorem failure_prices :
    (¬ Problem) ↔ ∃ V q, HardRates V q ∧ ¬ Valid (prefixFee (realRates q)) := by
  constructor
  · intro hn
    unfold Problem at hn
    push Not at hn
    obtain ⟨x,hx,ht,hbad⟩ := hn
    obtain ⟨V,q,hq,hneg⟩ := (fixed_regular_iff hx ht).mp hbad
    have he := prefix_price x hq.1.2.2.1
    have hf : ¬ Valid (prefixFee (realRates q)) := by
      intro h
      exact hneg.not_ge ((sub_nonneg.mpr (h x hx)).trans_eq he.symm)
    exact ⟨V,q,hardness hq hf,hf⟩
  · rintro ⟨V,q,h,hf⟩ hp
    exact hf ((orbit_list.mp hp) V _ h.1.1)

theorem rational_tests :
    Problem ↔ ∀ V q, HardRates V q → ∀ T ∈ selected (prefixFee (realRates q)),
      ShortTest T (prefixFee (realRates q)) 11 := by
  constructor
  · intro h V q ha
    exact orbit_short_masks.mp h V _ ha.1.1
  · intro h
    by_contra hn
    obtain ⟨V,q,hq,hf⟩ := failure_prices.mp hn
    exact hf ((selected_iff _).mpr fun T ht =>
      (mask_short _ _ ht).mpr (h V q hq T ht))

theorem rational_face_return {V : Frame} {q : Rates} (hq : HardRates V q)
    {T : FaceSet} (ht : T ∈ selected (prefixFee (realRates q)))
    (hf : ¬ ShortTest T (prefixFee (realRates q)) 11) :
    T.card = 5 ∧ 5 ∈ T ∧ ∃ y : Rates,
      StrictAt (↑T) (realRates y) ∧ price (realRates y) (realRates q) < 0 ∧
      ¬ Sep (orbit V (realRates y)) := by
  have ha := hq.1.1
  have hh := box_shape _ _ T ht
  have hn := mt (mask_short _ _ ht).mp hf
  rw [exact_dual] at hn
  obtain ⟨y,hy,hb⟩ := (strict_rational_iff _ _).mp hn
  have hp : price (realRates y) (realRates q) < 0 :=
    (prefix_price (realRates y) ha.2.2.1).trans_lt (sub_neg.mpr hb)
  exact ⟨hh.1,hh.2,y,hy,hp,returns_bad ha.1 ha.2.2.2 hp⟩

theorem rational_obstruction :
    (¬ Problem) ↔ ∃ V q T y, HardRates V q ∧ T ∈ selected (prefixFee (realRates q)) ∧
      T.card = 5 ∧ 5 ∈ T ∧ StrictAt (↑T) (realRates y) ∧
      price (realRates y) (realRates q) < 0 ∧ ¬ Sep (orbit V (realRates y)) := by
  constructor
  · intro hn
    rw [rational_tests] at hn
    push Not at hn
    obtain ⟨V,q,hq,T,ht,hf⟩ := hn
    obtain ⟨h₁,h₂,y,hy,hp,hs⟩ := rational_face_return hq ht hf
    exact ⟨V,q,T,y,hq,ht,h₁,h₂,hy,hp,hs⟩
  · rintro ⟨V,q,T,y,hq,_,_,_,hy,_,hs⟩ h
    exact hs (homogeneous.mp h _ hy.1 V hq.1.1.1)

#check Qutrit.Problem
#check Qutrit.FixedPrice.rational_obstruction
#print axioms failure_prices
#print axioms rational_tests
#print axioms rational_face_return
#print axioms rational_obstruction
end Qutrit.FixedPrice
