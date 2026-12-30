import Rival

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions)

lemma reach_count (m j n : ℕ) (p t c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hc : 0 < c) (hd : 0 < d)
    (hj : 1 ≤ j) (he : c+d=t+j) (hw : p*t+1 ≤ c)
    (hn : m+1+j ≤ n) (hl : (n:ℝ)*p ≤ 1)
    (win : 0 < gap m (p*t) ((1-p)*t+1) c d) :
    3 ≤ j ∧ t+1 < (j-1 : ℝ)*(p*t) + (m:ℝ)*(j-2 : ℝ) := by
  have hf := sub_pos.mpr hp1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have upper := reach m (p*t) ((1-p)*t+1) c d (by positivity) (by positivity) hc hd
    (by linarith) win
  rw [he, show p*t+((1-p)*t+1)=t+1 by ring] at upper
  have u : t+1 < (j-1 : ℝ)*(p*t) + (m:ℝ)*(j-2 : ℝ) := by
    have hbd : d ≤ (1-p)*t+j-1 := by linarith
    linarith only [upper,mul_le_mul_of_nonneg_right hbd (show 0 ≤ t+1+(m:ℝ) by positivity)]
  have hjn := (show (j:ℝ) ≤ n by exact_mod_cast (show j ≤ n by omega))
  have v : (j-1 : ℝ)*p ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (j-1:ℝ) ≤ n) hp.le).trans hl
  have m0 : 0 < (m:ℝ)*(j-2:ℝ) := by
    linarith only [u,mul_le_mul_of_nonneg_right v ht.le]
  have h2 : (2:ℝ) < j := sub_pos.mp
    (pos_of_mul_pos_right m0 (Nat.cast_nonneg _))
  have h3 : 2 < j := by exact_mod_cast h2
  exact ⟨h3,u⟩

lemma no_squeeze (n m j : ℕ) (p t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (hj : 3 ≤ j) (hn : m+1+j ≤ n) (hl : (n:ℝ)*p ≤ 1)
    (ub : t+1 < (j-1 : ℝ)*(p*t) + (m:ℝ)*(j-2 : ℝ))
    (size : n ≤ 9 ∨ (3*(n:ℝ)-7)^2 ≤ 32*(t+n-1)) :
    (1-p)*t + ((m:ℝ)+1) ≤ (t+j) + 3 + min p (1/7)*(t+j) := by
  have j3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  have mn : (m:ℝ)+1+j ≤ n := by exact_mod_cast hn
  by_contra! bad
  have n9 : (9:ℝ) < n := by
    have e : 0 ≤ min p (1/7)*(t+j) :=
      mul_nonneg (le_min hp.le (by norm_num)) (by positivity)
    linarith only [mn,j3,bad,e,mul_pos hp ht]
  have n9' : 9 < n := by exact_mod_cast n9
  have hb := size.resolve_left (by omega)
  have h7 : p ≤ 1/7 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hl,mul_le_mul_of_nonneg_right (by linarith : (7:ℝ) ≤ n) hp.le]
  rw [min_eq_left h7] at bad
  have h2 : 2*p*t+2*j+3 < n := by
    linarith only [bad,mn,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) j)]
  have hm : (m:ℝ) ≤ n-j-1 := by linarith only [mn]
  have q : 2*t < 3*(n:ℝ)*j-5*n-4*(j:ℝ)^2+j+5 := by
    linarith only [ub,mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ (j:ℝ)-2),
      mul_le_mul_of_nonneg_right h2.le (by linarith : 0 ≤ (j:ℝ)-1)]
  linarith only [q,hb,sq_nonneg (8*(j:ℝ)-3*n-1)]

/-- The opponent is the mass-t prior after j observations with at least
one success. Prior parameters remain arbitrary positive reals. -/
theorem after_win (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (hl : (n:ℝ)*p ≤ 1)
    (size : n ≤ 9 ∨ (3*(n:ℝ)-7)^2 ≤ 32*(t+n-1))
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
    obtain ⟨j3,ub⟩ := reach_count m j n p t c d hp hp1 ht hc hd hj he hw hn hl win
    have large := no_squeeze n m j p t hp ht j3 hn hl ub size
    apply restricted (m+1) p s t c d hp hp1 hs hst hc hd
    · linarith [show (3:ℝ) ≤ j by exact_mod_cast j3]
    · rw [he,Nat.cast_succ]
      linarith only [hw,hl,mul_le_mul_of_nonneg_right hlim hp.le]
    · rwa [Nat.cast_succ]
    · rwa [he,Nat.cast_succ]

theorem sampled (N : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (h : (N:ℝ)*p ≤ 1)
    (size : N ≤ 9 ∨ (3*(N:ℝ)-7)^2 ≤ 32*(t+N-1)) :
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
    have hw := after_win N p s t hp hp1 hs hst h size k 1 (p*t+1) ((1-p)*t)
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

end BerryShift
#print axioms BerryShift.reach_count
#print axioms BerryShift.no_squeeze
#print axioms BerryShift.after_win
#print axioms BerryShift.sampled
