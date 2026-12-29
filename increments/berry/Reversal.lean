import Shift

-- Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap equal_actions)
noncomputable section

abbrev gap (n : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst n a b c d - pullSecond n a b c d

abbrev fresh (n : ℕ) (p r c d : ℝ) : ℝ :=
  gap n (p*r) ((1-p)*r) c d

def Contract (n : ℕ) (p : ℝ) : Prop :=
  ∀ s t c d : ℝ, 0 < s → s ≤ t → t ≤ c+d → 0 < c → 0 < d →
    max (-fresh n p s c d) 0 ≤ max (-fresh n p t c d) 0

def Holds (n : ℕ) (p : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → s ≤ t → 0 ≤ fresh n p s (p*t) ((1-p)*t)

def Safe (n : ℕ) (p : ℝ) : Prop :=
  ∀ r c d : ℝ, 0 < r → 0 < c → 0 < d → r+1 < c+d → p < c/(c+d) →
    fresh (n+1) p r c d = 0 → gap n (p*r) ((1-p)*r+1) c d ≤ 0

lemma to_holds {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Contract n p) : Holds n p := by
  intro s t hs hst
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  have hi := h s t (p*t) ((1-p)*t) hs hst (mass p t).ge (by positivity) (by positivity)
  have hz : fresh n p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  rw [hz, neg_zero, max_self] at hi
  exact neg_nonpos.mp ((le_max_left _ _).trans hi)

lemma weak_other (n : ℕ) (p s c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (h : c/(c+d) ≤ p) (he : 0 ≤ fresh n p s (p*(c+d)) ((1-p)*(c+d))) :
    0 ≤ fresh n p s c d := by
  have hf := sub_pos.mpr hp1
  have hm := (div_le_iff₀ (by positivity : 0 < c+d)).mp h
  have hh := monotone_gap n c d (p*(c+d)) ((1-p)*(c+d)) (p*s) ((1-p)*s)
    hc (by positivity) (by positivity) (by positivity) hm (by linarith)
  rw [swap_gap n c d _ _, swap_gap n (p*(c+d)) ((1-p)*(c+d)) _ _] at hh
  exact he.trans (neg_le_neg_iff.mp hh)

lemma same_gain (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((k : ℝ)+1)*p ≤ 1) (ih : Contract k p) :
    ∀ s t : ℝ, 0 < s → s ≤ t →
    (1-p) * max (gap k (p*s) ((1-p)*s+1) (p*t) ((1-p)*t)) 0 ≤
      fresh (k+1) p s (p*t) ((1-p)*t) := by
  intro s t hs hst
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  have hc : 0 < p*t := by positivity
  have hd : 0 < (1-p)*t := by positivity
  have hz : fresh (k+1) p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  have hf0 := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t)
    (p*t) ((1-p)*t) hc hd hc hd le_rfl (by linarith)
  rw [equal_actions k (p*t) ((1-p)*t), sub_self] at hf0
  have hh := compare_with_gain k p s t (p*t) ((1-p)*t) hp hp1 hs hst hc hd h
    (ih s t _ _ hs hst (by linarith [mass p t]) (by positivity) hd)
    (ih s t _ _ hs hst (by linarith [mass p t]) hc (by positivity)) (sub_nonpos.mp hf0)
  unfold fresh gap at hz
  rw [hz, zero_add] at hh
  exact hh

lemma same_step (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((k : ℝ)+1)*p ≤ 1) (ih : Contract k p) : Holds (k+1) p := by
  intro s t hs hst
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  have hc : 0 < p*t := by positivity
  have hd : 0 < (1-p)*t := by positivity
  have hz : fresh (k+1) p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  have hf0 := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t)
    (p*t) ((1-p)*t) hc hd hc hd le_rfl (by linarith)
  rw [equal_actions k (p*t) ((1-p)*t), sub_self] at hf0
  exact hz.ge.trans (compare_negative k p s t _ _ hp hp1 hs hst hc hd h
    (ih s t _ _ hs hst (by linarith [mass p t]) (by positivity) hd)
    (ih s t _ _ hs hst (by linarith [mass p t]) hc (by positivity)) (sub_nonpos.mp hf0))

lemma ordered_failure (k : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hq : p ≤ c/(c+d))
    (hm : c+d ≤ r+1) (ih : Contract k p) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  have hf := sub_pos.mpr hp1
  have he := to_holds hp hp1 ih _ _ (add_pos hc hd) hm
  have hw := weak_other k p (c+d) (p*r) ((1-p)*r+1) hp hp1
    (by positivity) (by positivity) (by positivity)
    (by rw [show p*r+((1-p)*r+1)=r+1 by ring,div_le_iff₀ (by positivity)]; linarith)
    (by rw [show p*r+((1-p)*r+1)=r+1 by ring]; exact he)
  have hq' := (le_div_iff₀ (by positivity : 0 < c+d)).mp hq
  have hmono := monotone_gap k (p*(c+d)) ((1-p)*(c+d)) c d (p*r) ((1-p)*r+1)
    (by positivity) hd (by positivity) (by positivity) hq' (by linarith)
  unfold gap
  rw [swap_gap]
  exact neg_nonpos.mpr (hw.trans hmono)

-- Continuity proved along line segments by the exchange recurrence.
lemma gap_continuous (n : ℕ) (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hab : ∀ x, 0 < a x + b x)
    (hcd : ∀ x, 0 < c x + d x) :
    Continuous (fun x => gap n (a x) (b x) (c x) (d x)) := by
  induction n generalizing a b c d with
  | zero =>
    simp only [gap, pullFirst, pullSecond, value, mul_zero, add_zero, mul_one]
    exact (ha.div₀ (ha.add hb) (fun x => (hab x).ne')).sub
      (hc.div₀ (hc.add hd) (fun x => (hcd x).ne'))
  | succ n ih =>
    simp only [gap]
    simp_rw [fun x => exchange n (a x) (b x) (c x) (d x) (hab x) (hcd x)]
    have u := ih (fun x => a x+1) b c d (ha.add continuous_const) hb hc hd
      (fun x => by linarith [hab x]) hcd
    have v := ih a (fun x => b x+1) c d ha (hb.add continuous_const) hc hd
      (fun x => by linarith [hab x]) hcd
    have w := ih a b (fun x => c x+1) d ha hb (hc.add continuous_const) hd hab
      (fun x => by linarith [hcd x])
    have z := ih a b c (fun x => d x+1) ha hb hc (hd.add continuous_const) hab
      (fun x => by linarith [hcd x])
    exact (((ha.div₀ (ha.add hb) (fun x => (hab x).ne')).mul (u.max continuous_const)).add
      ((hb.div₀ (ha.add hb) (fun x => (hab x).ne')).mul (v.max continuous_const))).sub
      (((hc.div₀ (hc.add hd) (fun x => (hcd x).ne')).mul (w.neg.max continuous_const)).add
      ((hd.div₀ (hc.add hd) (fun x => (hcd x).ne')).mul (z.neg.max continuous_const)))

end
end BerryShift
#print axioms BerryShift.same_step
#print axioms BerryShift.ordered_failure
#print axioms BerryShift.gap_continuous
