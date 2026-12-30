import WedgeScreen

/-! A normalized rational obstruction with strict pencils, the exact
gap set and the full original quantifiers on the complex witness. -/
noncomputable section
namespace Qutrit.FixedPrice
open Qutrit.CommonList

def unitRates (q : Rates) : Rates := fun i => q i / ∑ j, q j

theorem unit_cast (q : Rates) :
    realRates (unitRates q) = (total (realRates q))⁻¹ • realRates q := by
  funext i
  simp [unitRates,realRates,total,div_eq_inv_mul]

theorem scale_strict {S : Mask} {x : Spec} (hx : StrictAt S x)
    {c : ℝ} (hc : 0 < c) : StrictAt S (c • x) := by
  refine ⟨hx.1.scale hc.le,mul_pos hc hx.2.1,?_,?_,?_⟩
  · rw [H_scale]
    exact hx.2.2.1.smul hc
  · rw [H_scale]
    exact hx.2.2.2.1.smul hc
  · intro i
    change 0 < c*x i.castSucc - c*x i.succ ↔ _
    rw [← mul_sub,mul_pos_iff_of_pos_left hc]
    exact hx.2.2.2.2 i

theorem normalize_bad {T : FaceSet} {x q : Rates}
    (hx : StrictAt (↑T) (realRates x)) (hp : price (realRates x) (realRates q) < 0) :
    StrictAt (↑T) (realRates (unitRates x)) ∧ total (realRates (unitRates x)) = 1 ∧
    price (realRates (unitRates x)) (realRates q) < 0 := by
  have ht := negative_total hx.1 hp
  rw [unit_cast,total_scale,price_scale,inv_mul_cancel₀ ht.ne']
  exact ⟨scale_strict hx (inv_pos.mpr ht),rfl,mul_neg_of_pos_of_neg (inv_pos.mpr ht) hp⟩

theorem unit_obstruction :
    (¬ Problem) ↔ ∃ V q T x, Regular V q ∧ expensive q ∧
      T ∈ selected (prefixFee (realRates q)) ∧ T.card = 5 ∧ 5 ∈ T ∧
      StrictAt (↑T) (realRates x) ∧ total (realRates x) = 1 ∧
      price (realRates x) (realRates q) < 0 := by
  constructor
  · intro h
    obtain ⟨V,q,T,x,hq,ht,hc,h₆,hx,hp,_⟩ := rational_obstruction.mp h
    exact ⟨V,q,T,unitRates x,hq.1,(expensive_iff hq.1).mpr hq,ht,hc,h₆,
      normalize_bad hx hp⟩
  · rintro ⟨V,q,T,x,hq,_,_,_,_,hx,ht,hp⟩ h
    exact returns_bad hq.1.1 hq.1.2.2.2 hp (h _ hx.1 ht V hq.1.1)

theorem rational_prices {V : Frame} {q : Rates} (h : Regular V q) :
    (∑ i, q i) = 1 ∧ StrictMono q ∧ (∑ i, q i^2) < 1 := by
  have ht : (∑ i, realRates q i) = 1 := h.1.2.2.1
  have hs := h.2.1
  have hp := h.2.2.2
  unfold realRates at ht hs
  unfold squareSum realRates at hp
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast ht
  · intro i j hij
    have h' : (q i : ℝ) < (q j : ℝ) := hs hij
    exact_mod_cast h'
  · exact_mod_cast hp

#print axioms unit_cast
#print axioms scale_strict
#print axioms normalize_bad
#print axioms unit_obstruction
#print axioms rational_prices
end Qutrit.FixedPrice
