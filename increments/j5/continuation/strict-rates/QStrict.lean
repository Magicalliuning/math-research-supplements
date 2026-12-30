import FixedPrice
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.BigOperators

/-! Rational strictly ordered separating prices in the very same
complex frame. The state spectrum does not move in this argument. -/
noncomputable section
namespace Qutrit.FixedPrice
open Qutrit.CommonList

abbrev Rates := Fin 9 → ℚ
def realRates (q : Rates) : Spec := fun i => q i

theorem rising {w : Spec} (hw : Monotone w) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Rates, StrictMono (realRates q) ∧
      ∀ i, w i < realRates q i ∧ realRates q i < w i + 9*δ := by
  have hr (i : Fin 9) : ∃ a : ℚ,
      w i+i.val*δ < a ∧ (a : ℝ) < w i+(i.val+1:ℝ)*δ := by
    apply exists_rat_btwn
    linarith only [hd]
  choose q hq using hr
  refine ⟨q,?_,?_⟩
  · intro i j hij
    have hn : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    exact (hq i).2.trans_le ((add_le_add (hw hij.le)
      (mul_le_mul_of_nonneg_right hn hd.le)).trans (hq j).1.le)
  · intro i
    have hi : (i.val:ℝ)+1 ≤ 9 := by
      exact_mod_cast (show i.val+1 ≤ 9 from i.isLt)
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)).trans_lt (hq i).1,
      (hq i).2.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi hd.le))⟩

theorem increasing_block {V : Frame} {w u : Spec} (h : Block V w) (hu : w ≤ u) :
    Block V u := by
  intro a b
  exact (h a b).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hu i) (Complex.normSq_nonneg _))

theorem normalize_rates {V : Frame} {q : Rates} {x : Spec} (hv : Unitary V)
    (ht : 0 < total (realRates q)) (hb : Block V (realRates q))
    (hs : StrictMono (realRates q)) (hn : price x (realRates q) < 0) :
    ∃ p : Rates, Actual V (realRates p) ∧ StrictMono (realRates p) ∧
      price x (realRates p) < 0 := by
  let p := fun i => q i / ∑ j, q j
  have he : realRates p = fun i => realRates q i / total (realRates q) := by
    funext i
    simp [realRates,p,total]
  have hm : StrictMono (realRates p) := by
    rw [he]
    exact fun _ _ h => div_lt_div_of_pos_right (hs h) ht
  refine ⟨p,⟨hv,hm.monotone,?_,?_⟩,hm,?_⟩
  · rw [he,← Finset.sum_div]
    exact div_self ht.ne'
  · intro a b
    rw [he]
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact div_nonneg (hb a b) ht.le
  · rw [he]
    simp only [price,← mul_div_assoc,← Finset.sum_div]
    exact div_neg_of_neg_of_pos hn ht

theorem rational_rate {V : Frame} {w x : Spec} (ha : Actual V w)
    (hx : Feasible x) (ht : total x = 1) (hn : price x w < 0) :
    ∃ p : Rates, Actual V (realRates p) ∧ StrictMono (realRates p) ∧
      price x (realRates p) < 0 := by
  let δ := -price x w/10
  have hd : 0 < δ := div_pos (neg_pos.mpr hn) (by norm_num)
  obtain ⟨q,hq,h⟩ := rising ha.2.1 hd
  have he : w ≤ realRates q := fun i => (h i).1.le
  have hnq : 0 < total (realRates q) := by
    have hu : total w ≤ total (realRates q) := Finset.sum_le_sum fun i _ => he i
    have heq : total w = 1 := ha.2.2.1
    linarith only [hu,heq]
  refine normalize_rates ha.1 hnq (increasing_block ha.2.2.2 he) hq ?_
  have hh : price x (realRates q) ≤ ∑ i, x i*(w i+9*δ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2.le (hx.2.1 i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at hh
  change price x (realRates q) ≤ price x w + total x * (9*δ) at hh
  rw [ht] at hh
  unfold δ at hh
  linarith only [hn,hh]

def Regular (V : Frame) (q : Rates) : Prop :=
  Actual V (realRates q) ∧ StrictMono (realRates q) ∧
    StrictBlock V (realRates q) ∧ squareSum (realRates q) < 1

theorem rational_strict {V : Frame} {w x : Spec} (ha : Actual V w)
    (hx : Feasible x) (ht : total x = 1) (hn : price x w < 0) :
    ∃ p : Rates, Regular V p ∧ price x (realRates p) < 0 := by
  obtain ⟨q,hq,hs,hneg⟩ := rational_rate ha hx ht hn
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (neg_pos.mpr hneg)
  let p := fun i => (q i+r)/(1+9*r)
  have he : realRates p = fill (realRates q) r := by
    funext i
    simp [realRates,p,fill]
  obtain ⟨hh,hb,hc⟩ := filled hq hr
  refine ⟨p,?_⟩
  unfold Regular
  rw [he]
  have hden : 0 < 1+9*(r:ℝ) := by positivity
  refine ⟨⟨hh,?_,hb,hc⟩,?_⟩
  · intro i j h
    exact div_lt_div_of_pos_right (add_lt_add_left (hs h) _) hden
  · rw [fill_price,ht]
    exact div_neg_of_neg_of_pos (by linarith only [hr']) hden

theorem fixed_regular_iff {x : Spec} (hx : Feasible x) (ht : total x = 1) :
    (¬ ASep x) ↔ ∃ V q, Regular V q ∧ price x (realRates q) < 0 := by
  constructor
  · intro h
    obtain ⟨V,w,hv,hm,hs,hb,hn⟩ := spectral_bad hx h
    exact ⟨V,rational_strict ⟨hv,hm,hs,hb⟩ hx ht hn⟩
  · rintro ⟨V,q,h,hn⟩ hs
    exact returns_bad h.1.1 h.1.2.2.2 hn (hs V h.1.1)

#print axioms rising
#print axioms normalize_rates
#print axioms rational_strict
#print axioms fixed_regular_iff
end Qutrit.FixedPrice
