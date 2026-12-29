import Offset
import Barrier

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap avg_le lost_one)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1)

lemma clipped_passage (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x : max (gap n (a+1) (b+1) c d) 0 ≤ max (gap (n+1) (a+1) b c d) 0)
    (y : max (gap n a (b+1+1) c d) 0 ≤ max (gap (n+1) a (b+1) c d) 0)
    (u : gap n a (b+1) (c+1) d ≤ gap (n+1) a b (c+1) d)
    (v : gap n a (b+1) c (d+1) ≤ gap (n+1) a b c (d+1)) :
    gap (n+1) a (b+1) c d ≤ gap (n+2) a b c d := by
  unfold gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity),
      exchange (n+1) a b c d (by positivity) (by positivity)]
  dsimp only
  apply sub_le_sub
  · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
        show (b+1)/(a+(b+1)) = 1-a/(a+(b+1)) by field_simp; ring]
    exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      x y (max_le_max_right _
        (monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg u)) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg v)) (by positivity))

lemma extra_one (c d : ℝ) : extra c d ≤ extra (c+1) d + 1 := by
  unfold extra
  rw [← min_add_add_right]
  exact le_min (by linarith [min_le_left c (max (d-c) 0)])
    ((min_le_right _ _).trans (max_le
      (by linarith [le_max_left (d-(c+1)) (0:ℝ)])
      (by linarith [le_max_right (d-(c+1)) (0:ℝ)])))

lemma extra_two (c d : ℝ) : extra c d ≤ extra c (d+1) :=
  min_le_min le_rfl (max_le_max_right _ (by linarith))

theorem wide (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+extra c d) : gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  induction n generalizing a b c d with
  | zero => exact point a b c d ha hb hc hd (by simpa using h)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact passage n a b c d ha hb hc hd
      (ih (a+1) b c d (by positivity) hb hc hd (by linarith))
      (max_le_max_right _ (ih a (b+1) c d ha (by positivity) hc hd (by linarith)))
      (ih a b (c+1) d ha hb (by positivity) hd (by linarith))
      (ih a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+1+extra c d) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing a b with
  | zero => exact positive_point a b c d ha hb hc hd (by norm_num at h; linarith [show extra c d ≤ c from min_le_left _ _])
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact max_le_max_right _ (clipped_passage n a b c d ha hb hc hd
      (ih (a+1) b (by positivity) hb (by linarith))
      (ih a (b+1) ha (by positivity) (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith)))

theorem strong (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hne : n ≠ 0) (h : b+n ≤ c+d+1+extra c d) :
    gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (plus n a (b+1) c d ha (by positivity) hc hd (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus_two (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+2+extra c d) (hm : a/(a+b) ≤ c/(c+d)) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing b with
  | zero =>
    have hl : gap 0 a (b+1) c d ≤ 0 := by
      have m := monotone_gap 0 a (b+1) a b c d ha hb hc hd le_rfl (by linarith)
      exact m.trans (by simpa [pullFirst,pullSecond,value] using hm)
    rw [max_eq_right hl]
    exact le_max_right _ _
  | succ n ih =>
    rw [Nat.cast_succ] at h
    by_cases hn : n = 0
    · subst n
      have hz : gap 1 a (b+1) c d ≤ 0 := lost_one a b c d ha hb hc hd hm
      exact max_le (hz.trans (le_max_right _ _)) (le_max_right _ _)
    apply max_le_max_right
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (ih (b+1) (by positivity) (by linarith)
        ((div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans hm))
      (strong n a b (c+1) d ha hb (by positivity) hd hn (by linarith))
      (strong n a b c (d+1) ha hb hc (by positivity) hn (by linarith))

theorem tighter (h : ¬ H1) :
    ∃ (j : ℕ) (p r c d : ℝ), 4 ≤ j ∧ 0 < p ∧ p < 1 ∧ ((j:ℝ)+2)*p ≤ 1 ∧
      0 < r ∧ 0 < c ∧ 0 < d ∧ r+1 < c+d ∧ c+d+2+extra c d < (1-p)*r+j ∧ p < c/(c+d) ∧
      fresh (j+1) p r c d = 0 ∧ 0 < gap j (p*r) ((1-p)*r+1) c d := by
  obtain ⟨j,p,r,c,d,_,hp,hp1,hb,hr,hc,hd,hm,hq,e,g⟩ := necessary h
  have hf := sub_pos.mpr hp1
  have hc' : c+d+2+extra c d < (1-p)*r+j := by
    by_contra! ht
    have bound := plus_two j (p*r) ((1-p)*r) c d (by positivity) (by positivity) hc hd
      ht (by rw [mass,mul_div_cancel_right₀ _ hr.ne']; exact hq.le)
    unfold fresh at e
    rw [e,max_self,max_eq_left g.le] at bound
    exact g.not_ge bound
  have hj : (3:ℝ) < j := by nlinarith only [hm,hc',mul_pos hp hr,show 0 ≤ extra c d from le_min hc.le (le_max_right _ _)]
  have z : 3 < j := by exact_mod_cast hj
  exact ⟨j,p,r,c,d,z,hp,hp1,hb,hr,hc,hd,hm,hc',hq,e,g⟩

end BerryShift
#print axioms BerryShift.wide
#print axioms BerryShift.plus
#print axioms BerryShift.plus_two
#print axioms BerryShift.tighter
#print axioms BerryShift.strong
