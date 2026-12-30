import LinearBarrier
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions)

/-- A sufficient test on the diagonal of two posteriors of the same prior.
Only one concentration remains. The rival has at least one observed success. -/
def CannotRecover (n : ℕ) (p t : ℝ) : Prop :=
  ∀ (m j : ℕ) (c d : ℝ), 0 < c → 0 < d → 3 ≤ j → c+d=t+j →
    p*t+1 ≤ c → m+1+j ≤ n →
    c+d+2+min p (1/7)*(c+d) < (1-p)*t+m →
    gap m (p*t) ((1-p)*t+1) c d ≤ 0

/-- The opponent is the mass-t prior after j observations with at least
one success. Prior parameters remain arbitrary positive reals. -/
theorem after_rival (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (hl : (n:ℝ)*p ≤ 1)
    (size : CannotRecover n p t)
    (h j : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hj : 1 ≤ j)
    (he : c+d=t+j) (hw : p*t+1 ≤ c) (hn : h+j ≤ n) :
    max (-fresh h p s c d) 0 ≤ max (-fresh h p t c d) 0 := by
  have ht := hs.trans_le hst
  have hu := sub_pos.mpr hp1
  induction h generalizing j c d with
  | zero =>
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne',le_refl]
  | succ m ih =>
    have hlim : (m:ℝ)+1+j ≤ n := by exact_mod_cast hn
    have time : ((m:ℝ)+1+1)*p ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]) hp.le).trans hl
    rcases le_or_gt (gap m (p*t) ((1-p)*t+1) c d) 0 with no | win
    · apply max_le_max_right
      apply neg_le_neg
      exact compare_negative m p s t c d hp hp1 hs hst hc hd (by linarith)
        (ih (j+1) (c+1) d (by positivity) hd (by omega) (by push_cast; linarith)
          (by linarith) (by omega))
        (ih (j+1) c (d+1) hc (by positivity) (by omega) (by push_cast; linarith)
          hw (by omega)) (sub_nonpos.mp no)
    have j3 := (reach_count m j n p t c d hp hp1 ht hc hd hj he hw hn hl win).1
    have large : (1-p)*t+m ≤ c+d+2+min p (1/7)*(c+d) := by
      by_contra! hh
      exact win.not_ge (size m j c d hc hd j3 he hw hn hh)
    apply restricted (m+1) p s t c d hp hp1 hs hst hc hd
    · linarith [show (3:ℝ) ≤ j by exact_mod_cast j3]
    · rw [he,Nat.cast_succ]
      linarith only [hw,hl,mul_le_mul_of_nonneg_right hlim hp.le]
    · rwa [Nat.cast_succ]
    · rw [Nat.cast_succ]; linarith only [large]

theorem sampled_on_diagonal (N : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (h : (N:ℝ)*p ≤ 1)
    (size : CannotRecover N p t) :
    ∀ n ≤ N, 0 ≤ fresh n p s (p*t) ((1-p)*t) := by
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  intro n
  induction n with
  | zero =>
    intro _
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne',sub_self,le_refl]
  | succ k ih =>
    intro hk
    have hc : 0 < p*t := by positivity
    have hd : 0 < (1-p)*t := by positivity
    have z : fresh (k+1) p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
    have hlim : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
    have hw := after_rival N p s t hp hp1 hs hst h size k 1 (p*t+1) ((1-p)*t)
      (by positivity) hd le_rfl (by norm_num; ring) le_rfl hk
    have lf := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t) (p*s) ((1-p)*s)
      hc hd (by positivity) (by positivity) le_rfl (by linarith)
    rw [swap_gap k (p*t) ((1-p)*t+1) _ _,swap_gap k (p*t) ((1-p)*t) _ _] at lf
    have hit : 0 ≤ fresh k p s (p*t) ((1-p)*t+1) :=
      (ih (by omega)).trans (neg_le_neg_iff.mp lf)
    have self := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t) (p*t) ((1-p)*t)
      hc hd hc hd le_rfl (by linarith)
    rw [equal_actions k (p*t) ((1-p)*t),sub_self] at self
    exact z.ge.trans (compare_negative k p s t _ _ hp hp1 hs hst hc hd
      ((mul_le_mul_of_nonneg_right hlim hp.le).trans h) hw
      (max_le (le_trans (neg_nonpos.mpr hit) (le_max_right _ _)) (le_max_right _ _))
      (sub_nonpos.mp self))

theorem recovery_test (n : ℕ) (p t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hl : (n:ℝ)*p ≤ 1)
    (large : (p*t+1)*(3*n-16) ≤ 4*(t+2)) : CannotRecover n p t := by
  intro m j c d hc hd hj he hw hn hbad
  by_contra! g
  have small := (BerryInformation.short_after_win m n j p t c d hp hp1 ht hc hd
    (by omega) he hw hn hl large g).2
  have sm : (m:ℝ) ≤ j+2 := by exact_mod_cast small
  have hq : 0 ≤ min p (1/7)*(c+d) := mul_nonneg (le_min hp.le (by norm_num)) (by positivity)
  linarith only [sm,hbad,hq,he,mul_pos hp ht]

theorem diagonal (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (hl : (n:ℝ)*c ≤ c+d) (test : CannotRecover n (c/(c+d)) (c+d)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let p := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hf := sub_pos.mpr hp1
  have hnp : (n:ℝ)*p ≤ 1 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h0 := sampled_on_diagonal n p (a+b) (c+d) hp hp1 (by positivity) hm hnp test n le_rfl
  have u := (le_div_iff₀ (by positivity : 0 < a+b)).mp he
  have v : p*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  unfold fresh gap at h0
  rw [v,show (1-p)*(c+d)=d by linarith] at h0
  exact sub_nonneg.mp (h0.trans (monotone_gap n (p*(a+b)) ((1-p)*(a+b)) a b c d
    (by positivity) hb hc hd u (by unfold p; linarith)))

theorem linear_boundary (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (hl : (n:ℝ)*c ≤ c+d)
    (size : (c+1)*(3*n-16) ≤ 4*(c+d+2)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply diagonal n a b c d ha hb hc hd hm he hl
  apply recovery_test n (c/(c+d)) (c+d) (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  rwa [div_mul_cancel₀ _ (by positivity)]

theorem linear (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (hl : (n:ℝ)*c ≤ c+d) (size : 3*(n:ℝ) ≤ c+d+24) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply linear_boundary n a b c d ha hb hc hd hm he hl
  linarith only [hl,hc,size]

theorem linear_example :
    let a : ℝ := 279/100
    let b : ℝ := 99*279/100
    let c : ℝ := 280/100
    let d : ℝ := 99*280/100
    c+d-(a+b) = 1 ∧ a/(a+b) = c/(c+d) ∧
      100*(a/(a+b)) = 1 ∧ 32*(c+d+100-1)<(3*100-7)^2 ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,linear 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end BerryShift
#print axioms BerryShift.diagonal
#print axioms BerryShift.linear_boundary
#print axioms BerryShift.linear
#print axioms BerryShift.linear_example
