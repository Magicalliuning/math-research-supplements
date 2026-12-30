import Seven

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap equal_actions)
noncomputable section

/-- Restrict the shortfall comparison by the *opponent's* concentration. -/
def Slice (n : ℕ) (p T : ℝ) : Prop :=
  ∀ s t c d : ℝ, 0 < s → s ≤ t → t ≤ c+d → 0 < c → 0 < d → T ≤ c+d →
    max (-fresh n p s c d) 0 ≤ max (-fresh n p t c d) 0

lemma forbid (k : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (ht : r+1 < c+d) (hq : p < c/(c+d))
    (h : ((k:ℝ)+2)*p ≤ 1)
    (large : (k:ℝ)+p ≤ 3+(p+min p (1/7))*(c+d))
    (tie : fresh (k+1) p r c d = 0) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  by_contra! g
  have hf := sub_pos.mpr hp1
  have hx : c+d+2+extra c d < (1-p)*r+k := by
    by_contra! he
    have bound := plus_two k (p*r) ((1-p)*r) c d (by positivity) (by positivity) hc hd
      he (by rw [mass,mul_div_cancel_right₀ _ hr.ne']; exact hq.le)
    unfold fresh at tie
    rw [tie,max_self,max_eq_left g.le] at bound
    exact g.not_ge bound
  have hj : (3:ℝ) < k := by
    nlinarith only [ht,hx,mul_pos hp hr,show 0 ≤ extra c d from le_min hc.le (le_max_right _ _)]
  have j : 3 < k := by exact_mod_cast hj
  have cy := seven k p r c d hp hp1 hr hc hd j ht h g
  have hpq := (lt_div_iff₀ (by positivity : 0 < c+d)).mp hq
  have hu : min p (1/7) * (c+d) ≤ extra c d := by
    apply le_min
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hpq.le
    · apply le_trans _ (le_max_left _ _)
      refine (mul_le_mul_of_nonneg_right (min_le_right p (1/7)) (add_pos hc hd).le).trans ?_
      linarith
  linarith only [hu,hx,large,mul_lt_mul_of_pos_left ht hf]

lemma slice_equal (k : ℕ) (p T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((k : ℝ)+1)*p ≤ 1) (ih : Slice k p T) :
    ∀ s t : ℝ, 0 < s → s ≤ t → T ≤ t+1 →
    (1-p) * max (gap k (p*s) ((1-p)*s+1) (p*t) ((1-p)*t)) 0 ≤
      fresh (k+1) p s (p*t) ((1-p)*t) := by
  intro s t hs hst hT
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  have hc : 0 < p*t := by positivity
  have hd : 0 < (1-p)*t := by positivity
  have hz : fresh (k+1) p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  have hf0 := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t)
    (p*t) ((1-p)*t) hc hd hc hd le_rfl (by linarith)
  rw [equal_actions k (p*t) ((1-p)*t), sub_self] at hf0
  have hh := compare_with_gain k p s t (p*t) ((1-p)*t) hp hp1 hs hst hc hd h
    (ih s t _ _ hs hst (by linarith [mass p t]) (by positivity) hd (by linarith [mass p t]))
    (ih s t _ _ hs hst (by linarith [mass p t]) hc (by positivity) (by linarith [mass p t])) (sub_nonpos.mp hf0)
  unfold fresh gap at hz
  rw [hz, zero_add] at hh
  exact hh

lemma slice_ordered (k : ℕ) (p r c d T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hq : p ≤ c/(c+d))
    (hm : c+d ≤ r+1) (ih : Slice k p T) (hT : T ≤ c+d) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  have hf := sub_pos.mpr hp1
  have hg := ih (c+d) (r+1) (p*(r+1)) ((1-p)*(r+1)) (by positivity) hm
    (mass p (r+1)).ge (by positivity) (by positivity) (by rw [mass]; linarith)
  have hz : fresh k p (r+1) (p*(r+1)) ((1-p)*(r+1)) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  rw [hz,neg_zero,max_self] at hg
  have he := neg_nonpos.mp ((le_max_left _ _).trans hg)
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

lemma slice_failure (k : ℕ) (p r c d T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hm : r ≤ c+d) (hq : p < c/(c+d))
    (ih : Slice k p T) (h : ((k:ℝ)+2)*p ≤ 1) (hT : T ≤ c+d)
    (large : (k:ℝ)+p ≤ 3+(p+min p (1/7))*(c+d))
    (neg : fresh (k+1) p r c d ≤ 0) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  rcases le_or_gt (c+d) (r+1) with ho | ho
  · exact slice_ordered _ _ _ _ _ T hp hp1 hr hc hd hq.le ho ih hT
  have gain := slice_equal k p T hp hp1 (by linarith) ih r (c+d) hr hm (by linarith)
  have same : 0 ≤ fresh (k+1) p r (p*(c+d)) ((1-p)*(c+d)) :=
    (mul_nonneg (sub_nonneg.mpr hp1.le) (le_max_right _ _)).trans gain
  obtain ⟨q,hq',e⟩ := tie_mean (k+1) p r c d hr hc hd hq same neg
  have hpos : 0 < q := hp.trans_le hq'.1
  have hlt : q < 1 := hq'.2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hbound : gap k (p*r) ((1-p)*r+1) (q*(c+d)) ((1-q)*(c+d)) ≤ 0 := by
    rcases hq'.1.eq_or_lt with eq | lt
    · subst q
      have hb := gain
      rw [e] at hb
      exact le_trans (le_max_left _ _) (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hp1))
    exact forbid k p r (q*(c+d)) ((1-q)*(c+d)) hp hp1 hr (by positivity)
      (mul_pos (by linarith) (by positivity)) (by rw [mass]; exact ho)
      (by rw [mass,mul_div_cancel_right₀ _ (by positivity)]; exact lt) h (by rw [mass]; exact large) e
  have hf := sub_pos.mpr hp1
  have hqc := (le_div_iff₀ (by positivity : 0 < c+d)).mp hq'.2
  have m := monotone_gap k (q*(c+d)) ((1-q)*(c+d)) c d (p*r) ((1-p)*r+1)
    (by positivity) hd (by positivity) (by positivity) hqc (by linarith)
  rw [swap_gap k (q*(c+d)) _ _ _,swap_gap k c d _ _] at m
  exact (neg_le_neg_iff.mp m).trans hbound

lemma slice_step (k : ℕ) (p T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((k : ℝ)+2)*p ≤ 1) (ih : Slice k p T)
    (large : (k:ℝ)+p ≤ 3+(p+min p (1/7))*T) : Slice (k+1) p T := by
  intro s t c d hs hst ht hc hd hT
  have gain := slice_equal k p T hp hp1 (by linarith) ih s (c+d) hs (hst.trans ht) (by linarith)
  have same : 0 ≤ fresh (k+1) p s (p*(c+d)) ((1-p)*(c+d)) :=
    (mul_nonneg (sub_nonneg.mpr hp1.le) (le_max_right _ _)).trans gain
  rcases le_or_gt (c/(c+d)) p with lo | hi
  · have hu := weak_other (k+1) p s c d hp hp1 hs hc hd lo same
    rw [max_eq_right (neg_nonpos.mpr hu)]
    exact le_max_right _ _
  rcases le_or_gt 0 (fresh (k+1) p s c d) with ge | lt
  · rw [max_eq_right (neg_nonpos.mpr ge)]
    exact le_max_right _ _
  have cmp : ∀ r ∈ Set.Icc s t, fresh (k+1) p r c d ≤ 0 →
      fresh (k+1) p r c d ≤ fresh (k+1) p s c d := by
    intro r hr neg
    have hrT := hr.2.trans ht
    exact compare_negative k p s r c d hp hp1 hs hr.1 hc hd (by linarith)
      (ih s r _ _ hs hr.1 (by linarith) (by positivity) hd (by linarith))
      (ih s r _ _ hs hr.1 (by linarith) hc (by positivity) (by linarith))
      (sub_nonpos.mp (slice_failure k p r c d T hp hp1 (hs.trans_le hr.1) hc hd hrT hi
        ih h hT (large.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT
          (add_nonneg hp.le (le_min hp.le (by norm_num)))))) neg))
  rcases le_or_gt (fresh (k+1) p t c d) 0 with nonpos | pos
  · exact max_le_max_right _ (neg_le_neg (cmp t ⟨hst,le_rfl⟩ nonpos))
  obtain ⟨r,hr,e⟩ := tie_mass _ _ _ _ _ _ hs hst hc hd lt.le pos.le
  exact (lt.not_ge (e.ge.trans (cmp r hr e.le))).elim

theorem slice (n : ℕ) (p T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((n:ℝ)+1)*p ≤ 1)
    (large : (n:ℝ)+p ≤ 4+(p+min p (1/7))*T) : Slice n p T := by
  induction n with
  | zero =>
    intro s t c d hs hst ht hc hd _
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ (hs.trans_le hst).ne',le_refl]
  | succ n ih =>
    rw [Nat.cast_succ] at large h
    exact slice_step n p T hp hp1 (by linarith) (ih (by linarith) (by linarith)) (by linarith)

theorem low_mass (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (h : (n:ℝ)*p ≤ 1)
    (large : (n:ℝ) ≤ 5+p*t+min p (1/7)*(t+1)) :
    0 ≤ fresh n p s (p*t) ((1-p)*t) := by
  cases n with
  | zero =>
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ (hs.trans_le hst).ne',sub_self,le_refl]
  | succ n =>
    rw [Nat.cast_succ] at large h
    have ih := slice n p (t+1) hp hp1 h (by linarith)
    exact (mul_nonneg (sub_nonneg.mpr hp1.le) (le_max_right _ _)).trans
      (slice_equal n p (t+1) hp hp1 h ih s t hs hst le_rfl)

end
end BerryShift
#print axioms BerryShift.slice
#print axioms BerryShift.low_mass
