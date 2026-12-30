import Reversal

-- Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap equal_actions)
noncomputable section

lemma tie_mass (n : ℕ) (p s t c d : ℝ) (hs : 0 < s) (hst : s ≤ t)
    (hc : 0 < c) (hd : 0 < d)
    (hl : fresh n p s c d ≤ 0) (hr : 0 ≤ fresh n p t c d) :
    ∃ r ∈ Set.Icc s t, fresh n p r c d = 0 := by
  let f := fun x : ℝ => fresh n p (max x s) c d
  have cont : Continuous f := gap_continuous n
    (fun x => p*max x s) (fun x => (1-p)*max x s) (fun _ => c) (fun _ => d)
    (continuous_const.mul (continuous_id.max continuous_const))
    (continuous_const.mul (continuous_id.max continuous_const)) continuous_const continuous_const
    (fun x => by rw [mass]; exact hs.trans_le (le_max_right _ _)) (fun _ => add_pos hc hd)
  have hz : (0:ℝ) ∈ Set.Icc (f s) (f t) := by
    simpa [f,max_eq_left hst] using And.intro hl hr
  obtain ⟨r,hr',e⟩ := intermediate_value_Icc hst cont.continuousOn hz
  exact ⟨r,hr',by simpa [f,max_eq_left hr'.1] using e⟩

lemma tie_mean (n : ℕ) (p s c d : ℝ) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (h : p < c/(c+d)) (hl : 0 ≤ fresh n p s (p*(c+d)) ((1-p)*(c+d)))
    (hr : fresh n p s c d ≤ 0) :
    ∃ q ∈ Set.Icc p (c/(c+d)), fresh n p s (q*(c+d)) ((1-q)*(c+d)) = 0 := by
  let f := fun x : ℝ => fresh n p s (x*(c+d)) ((1-x)*(c+d))
  have cont : Continuous f := gap_continuous n
    (fun _ => p*s) (fun _ => (1-p)*s) (fun x => x*(c+d)) (fun x => (1-x)*(c+d))
    continuous_const continuous_const (continuous_id.mul continuous_const)
    ((continuous_const.sub continuous_id).mul continuous_const)
    (fun _ => by rw [mass]; exact hs) (fun _ => by rw [mass]; positivity)
  have hz : (0:ℝ) ∈ Set.Icc (f (c/(c+d))) (f p) := by
    refine ⟨?_,hl⟩
    dsimp only [f]
    rw [div_mul_cancel₀ _ (by positivity), sub_mul, one_mul,
      div_mul_cancel₀ _ (by positivity), add_sub_cancel_left]
    exact hr
  exact intermediate_value_Icc' h.le cont.continuousOn hz

lemma transfer_failure (k : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hm : r ≤ c+d) (hq : p < c/(c+d))
    (ih : Contract k p) (h : ((k:ℝ)+1)*p ≤ 1) (safe : Safe k p)
    (neg : fresh (k+1) p r c d ≤ 0) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  rcases le_or_gt (c+d) (r+1) with ho | ho
  · exact ordered_failure _ _ _ _ _ hp hp1 hr hc hd hq.le ho ih
  have same := same_step k p hp hp1 h ih
  obtain ⟨q,hq',e⟩ := tie_mean (k+1) p r c d hr hc hd hq (same r (c+d) hr hm) neg
  have hpos : 0 < q := hp.trans_le hq'.1
  have hlt : q < 1 := hq'.2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hbound : gap k (p*r) ((1-p)*r+1) (q*(c+d)) ((1-q)*(c+d)) ≤ 0 := by
    rcases hq'.1.eq_or_lt with eq | lt
    · subst q
      have hb := same_gain k p hp hp1 h ih r (c+d) hr hm
      rw [e] at hb
      exact le_trans (le_max_left _ _) (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hp1))
    exact safe r (q*(c+d)) ((1-q)*(c+d)) hr (by positivity)
      (mul_pos (by linarith) (by positivity)) (by rw [mass]; exact ho)
      (by rw [mass,mul_div_cancel_right₀ _ (by positivity)]; exact lt) e
  have hf := sub_pos.mpr hp1
  have hqc := (le_div_iff₀ (by positivity : 0 < c+d)).mp hq'.2
  have m := monotone_gap k (q*(c+d)) ((1-q)*(c+d)) c d (p*r) ((1-p)*r+1)
    (by positivity) hd (by positivity) (by positivity) hqc (by linarith)
  rw [swap_gap k (q*(c+d)) _ _ _,swap_gap k c d _ _] at m
  exact (neg_le_neg_iff.mp m).trans hbound

lemma contract_step (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ((k : ℝ)+1)*p ≤ 1) (ih : Contract k p) (safe : Safe k p) :
    Contract (k+1) p := by
  have same := same_step k p hp hp1 h ih
  intro s t c d hs hst ht hc hd
  rcases le_or_gt (c/(c+d)) p with lo | hi
  · have hu := weak_other (k+1) p s c d hp hp1 hs hc hd lo (same s _ hs (hst.trans ht))
    rw [max_eq_right (neg_nonpos.mpr hu)]
    exact le_max_right _ _
  rcases le_or_gt 0 (fresh (k+1) p s c d) with ge | lt
  · rw [max_eq_right (neg_nonpos.mpr ge)]
    exact le_max_right _ _
  have cmp : ∀ r ∈ Set.Icc s t, fresh (k+1) p r c d ≤ 0 →
      fresh (k+1) p r c d ≤ fresh (k+1) p s c d := by
    intro r hr neg
    have hrT := hr.2.trans ht
    exact compare_negative k p s r c d hp hp1 hs hr.1 hc hd h
      (ih s r _ _ hs hr.1 (by linarith) (by positivity) hd)
      (ih s r _ _ hs hr.1 (by linarith) hc (by positivity))
      (sub_nonpos.mp (transfer_failure k p r c d hp hp1 (hs.trans_le hr.1) hc hd hrT hi
        ih h safe neg))
  rcases le_or_gt (fresh (k+1) p t c d) 0 with nonpos | pos
  · exact max_le_max_right _ (neg_le_neg (cmp t ⟨hst,le_rfl⟩ nonpos))
  obtain ⟨r,hr,e⟩ := tie_mass _ _ _ _ _ _ hs hst hc hd lt.le pos.le
  exact (lt.not_ge (e.ge.trans (cmp r hr e.le))).elim

theorem transfer (n : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (h : (n:ℝ)*p ≤ 1)
    (safe : ∀ j < n, Safe j p) : Contract n p := by
  induction n with
  | zero =>
    intro s t c d hs hst ht hc hd
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ (hs.trans_le hst).ne',le_refl]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    exact contract_step n p hp hp1 h (ih (by linarith)
      (fun j hj => safe j (by omega))) (safe n (by omega))

theorem low (n : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (h : ((n:ℝ)+1)*p ≤ 1)
    (safe : ∀ j < n, Safe j p) : Holds (n+1) p :=
  same_step n p hp hp1 h (transfer n p hp hp1 (by linarith) safe)

end
end BerryShift
#print axioms BerryShift.transfer
#print axioms BerryShift.low
