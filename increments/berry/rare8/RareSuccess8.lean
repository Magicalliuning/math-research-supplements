import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
-- Proof of the uniform 8*N*y ≤ 1 theorem extending the 16*N*y ≤ 1 manuscript by
-- @PythonProgrammer77 (lefttosolve desk note 3329362,
-- https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4),
-- building on @JasonZhu314 (R3, desk note 3251380), @TommyMaHaoKun (R1.H1.R1),
-- and the low-mean shortfall method of @Magicalliuning (desk note 3320010).
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R2_H1_R1

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3
  (symmetric_exchange monotone_gap swap_gap equal_actions swap_value avg_le)
open MeasureTheory intervalIntegral Set

private lemma ae_Ioo_uIoc {p q : ℝ} (hpq : p ≤ q) :
    ∀ᵐ t ∂(volume.restrict (uIoc p q)), t ∈ Ioo p q := by
  rw [uIoc_of_le hpq]
  have hne : ∀ᵐ t : ℝ, t ≠ q := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht h
  exact ⟨ht.1, lt_of_le_of_ne ht.2 h⟩

-- ============================================================
-- Section 1: Basic inequalities, free information, matched histories
-- ============================================================

private lemma compl_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp
  ring

private lemma mean_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / (a + b) * ((a + 1) / (a + 1 + b)) +
      (1 - a / (a + b)) * (a / (a + (b + 1))) = a / (a + b) := by
  rw [compl_mean a b ha hb, show a + 1 + b = a + (b + 1) by ring]
  field_simp
  ring

private lemma value_mono_first (j : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d) (hau : a ≤ u) (hvb : v ≤ b) :
    value j a b c d ≤ value j u v c d := by
  induction j generalizing a b u v c d with
  | zero => simp [value]
  | succ j ih =>
    have hb : 0 < b := hv.trans_le hvb
    have hu : 0 < u := ha.trans_le hau
    have hs : 0 < a + b := add_pos ha hb
    have hr : 0 < u + v := add_pos hu hv
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    change max (pullFirst j a b c d) (pullSecond j a b c d) ≤
      max (pullFirst j u v c d) (pullSecond j u v c d)
    apply max_le_max
    · unfold pullFirst
      have h1 := ih (a + 1) b (u + 1) v c d (by positivity) hv hc hd (by linarith) hvb
      have h2 := ih a (b + 1) u (v + 1) c d ha (by positivity) hc hd hau (by linarith)
      have hm := ih u (v + 1) (u + 1) v c d hu hv hc hd (by linarith) (by linarith)
      rw [show b / (a + b) = 1 - a / (a + b) from (compl_mean a b ha hb).symm,
          show v / (u + v) = 1 - u / (u + v) from (compl_mean u v hu hv).symm]
      exact avg_le (by positivity) ((div_le_one hs).mpr (by linarith)) hab
        (by linarith) h2 (by linarith)
    · unfold pullSecond
      have h1 := ih a b u v (c + 1) d ha hv (by positivity) hd hau hvb
      have h2 := ih a b u v c (d + 1) ha hv hc (by positivity) hau hvb
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma value_le_free_obs (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    value j a b c d ≤
      c / (c + d) * value j a b (c + 1) d + d / (c + d) * value j a b c (d + 1) := by
  induction j generalizing a b c d with
  | zero => simp [value]
  | succ j ih =>
    change max (pullFirst j a b c d) (pullSecond j a b c d) ≤ _
    apply max_le
    · unfold pullFirst
      have h1 := ih (a + 1) b c d (by positivity) hb hc hd
      have h2 := ih a (b + 1) c d ha (by positivity) hc hd
      calc a / (a + b) * (1 + value j (a + 1) b c d) + b / (a + b) * value j a (b + 1) c d
        _ ≤ a / (a + b) * (1 + (c / (c + d) * value j (a + 1) b (c + 1) d +
              d / (c + d) * value j (a + 1) b c (d + 1))) +
            b / (a + b) * (c / (c + d) * value j a (b + 1) (c + 1) d +
              d / (c + d) * value j a (b + 1) c (d + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = c / (c + d) * pullFirst j a b (c + 1) d + d / (c + d) * pullFirst j a b c (d + 1) := by
              unfold pullFirst; field_simp; ring
        _ ≤ c / (c + d) * value (j + 1) a b (c + 1) d + d / (c + d) * value (j + 1) a b c (d + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · unfold pullSecond
      have h1 := ih a b (c + 1) d ha hb (by positivity) hd
      have h2 := ih a b c (d + 1) ha hb hc (by positivity)
      calc c / (c + d) * (1 + value j a b (c + 1) d) + d / (c + d) * value j a b c (d + 1)
        _ ≤ c / (c + d) * (1 + ((c + 1) / (c + 1 + d) * value j a b (c + 1 + 1) d +
              d / (c + 1 + d) * value j a b (c + 1) (d + 1))) +
            d / (c + d) * (c / (c + (d + 1)) * value j a b (c + 1) (d + 1) +
              (d + 1) / (c + (d + 1)) * value j a b c (d + 1 + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = c / (c + d) * pullSecond j a b (c + 1) d + d / (c + d) * pullSecond j a b c (d + 1) := by
              unfold pullSecond
              rw [show c + 1 + d = c + (d + 1) by ring]
              field_simp; ring
        _ ≤ c / (c + d) * value (j + 1) a b (c + 1) d + d / (c + d) * value (j + 1) a b c (d + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

private lemma value_le_free_sum_sub (j : ℕ) (a b c d l : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hl1 : l ≤ a / (a + b + j)) (hl2 : l ≤ c / (c + d + j)) :
    value j a b c d ≤ (j : ℝ) * (a / (a + b) + c / (c + d) - l) := by
  induction j generalizing a b c d with
  | zero => simp [value]
  | succ j ih =>
    rw [Nat.cast_succ] at hl1 hl2 ⊢
    change max (pullFirst j a b c d) (pullSecond j a b c d) ≤ _
    have h1a := ih (a + 1) b c d (by positivity) hb hc hd
      (hl1.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)))
      (hl2.trans (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)))
    have h1b := ih a (b + 1) c d ha (by positivity) hc hd
      (by rwa [show a + (b + 1) + (j : ℝ) = a + b + ((j : ℝ) + 1) by ring])
      (hl2.trans (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)))
    have h2a := ih a b (c + 1) d ha hb (by positivity) hd
      (hl1.trans (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)))
      (hl2.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)))
    have h2b := ih a b c (d + 1) ha hb hc (by positivity)
      (hl1.trans (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)))
      (by rwa [show c + (d + 1) + (j : ℝ) = c + d + ((j : ℝ) + 1) by ring])
    have ma := mean_avg a b ha hb
    have mb := mean_avg c d hc hd
    rw [compl_mean a b ha hb] at ma
    rw [compl_mean c d hc hd] at mb
    have s1 : a / (a + b) + b / (a + b) = 1 := by field_simp
    have s2 : c / (c + d) + d / (c + d) = 1 := by field_simp
    have lc : l ≤ c / (c + d) :=
      hl2.trans (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith))
    have la : l ≤ a / (a + b) :=
      hl1.trans (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
    apply max_le
    · unfold pullFirst
      have h1a' : 1 + value j (a + 1) b c d ≤
          1 + (j : ℝ) * ((a + 1) / (a + 1 + b) + c / (c + d) - l) := by linarith [h1a]
      have havg := add_le_add
        (mul_le_mul_of_nonneg_left h1a' (show 0 ≤ a / (a + b) by positivity))
        (mul_le_mul_of_nonneg_left h1b (show 0 ≤ b / (a + b) by positivity))
      have mj := congrArg (fun x => (j : ℝ) * x) ma
      have ha1 : a / (a + b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hjc_mul : a / (a + b) * ((j : ℝ) * (c / (c + d) - l)) + b / (a + b) * ((j : ℝ) * (c / (c + d) - l)) =
          (j : ℝ) * (c / (c + d) - l) := by
        have := congrArg (fun x => x * ((j : ℝ) * (c / (c + d) - l))) s1; linarith only [this]
      linarith only [havg, mj, hjc_mul, ha1, lc]
    · unfold pullSecond
      have h2a' : 1 + value j a b (c + 1) d ≤
          1 + (j : ℝ) * (a / (a + b) + (c + 1) / (c + 1 + d) - l) := by linarith [h2a]
      have havg := add_le_add
        (mul_le_mul_of_nonneg_left h2a' (show 0 ≤ c / (c + d) by positivity))
        (mul_le_mul_of_nonneg_left h2b (show 0 ≤ d / (c + d) by positivity))
      have mj := congrArg (fun x => (j : ℝ) * x) mb
      have hc1 : c / (c + d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hja_mul : c / (c + d) * ((j : ℝ) * (a / (a + b) - l)) + d / (c + d) * ((j : ℝ) * (a / (a + b) - l)) =
          (j : ℝ) * (a / (a + b) - l) := by
        have := congrArg (fun x => x * ((j : ℝ) * (a / (a + b) - l))) s2; linarith only [this]
      linarith only [havg, mj, hja_mul, hc1, la]

private lemma free_info_floor (j : ℕ) (a b c d l : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hl1 : l ≤ (a + 1) / (a + 1 + b + j)) (hl2 : l ≤ c / (c + d + j)) :
    pullFirst j a b c d - pullSecond j a b c d ≤
      a / (a + b) - c / (c + d) + (j : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b) - l) := by
  have hfree := value_le_free_obs j a b c d ha hb hc hd
  have hdown : value j a (b + 1) c d ≤ value j a b c d :=
    value_mono_first j a (b + 1) a b c d ha hb hc hd le_rfl (by linarith)
  have hup := value_le_free_sum_sub j (a + 1) b c d l (by positivity) hb hc hd hl1 hl2
  have s1 : a / (a + b) + b / (a + b) = 1 := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hup (show 0 ≤ a / (a + b) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hdown (show 0 ≤ b / (a + b) by positivity)
  have hcomb : a / (a + b) * value j (a + 1) b c d + b / (a + b) * value j a (b + 1) c d ≤
      a / (a + b) * ((j : ℝ) * ((a + 1) / (a + 1 + b) + c / (c + d) - l)) +
      b / (a + b) * value j a b c d := add_le_add h1 h2
  have hV_ge : (j : ℝ) * (c / (c + d)) ≤ value j a b c d := by
    have hv : ∀ (m : ℕ) (x y z w : ℝ), 0 < x → 0 < y → 0 < z → 0 < w →
        (m : ℝ) * (z / (z + w)) ≤ value m x y z w := by
      intro m; induction m with
      | zero => intros; simp [value]
      | succ m ihm =>
        intro x y z w hx hy hz hw
        refine le_trans ?_ (le_max_right (pullFirst m x y z w) (pullSecond m x y z w))
        unfold pullSecond
        have p1 := ihm x y (z + 1) w hx hy (by positivity) hw
        have p2 := ihm x y z (w + 1) hx hy hz (by positivity)
        have mm := mean_avg z w hz hw
        rw [compl_mean z w hz hw] at mm
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left p1 (show 0 ≤ z / (z + w) by positivity),
          mul_le_mul_of_nonneg_left p2 (show 0 ≤ w / (z + w) by positivity), mm]
    exact hv j a b c d ha hb hc hd
  have hjc := mul_le_mul_of_nonneg_left hV_ge (show 0 ≤ a / (a + b) by positivity)
  have hsV := congrArg (fun x => x * value j a b c d) s1
  unfold pullFirst pullSecond
  linarith only [hfree, hcomb, hjc, hsV, s1]

private lemma free_info (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pullFirst j a b c d - pullSecond j a b c d ≤
      a / (a + b) - c / (c + d) + (j : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
  simpa using free_info_floor j a b c d 0 ha hb hc hd (by positivity) (by positivity)

private lemma one_sided_pos_bound (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (pullFirst j a b c d - pullSecond j a b c d) 0 ≤ a / (a + b) := by
  induction j generalizing a b c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    exact max_le (sub_le_self _ (by positivity)) (by positivity)
  | succ j ih =>
    refine max_le ?_ (by positivity)
    rw [symmetric_exchange j a b c d (by positivity) (by positivity)]
    dsimp only
    have h1 := ih (a + 1) b c d (by positivity) hb hc hd
    have h2 := ih a (b + 1) c d ha (by positivity) hc hd
    have ha0 : 0 ≤ a / (a + b) := by positivity
    have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
    have hc0 : 0 ≤ c / (c + d) := by positivity
    have hc1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
    have ma := mean_avg a b ha hb
    linarith [mul_le_mul_of_nonneg_left h1 ha0, mul_le_mul_of_nonneg_left h2 ha1,
      mul_nonneg hc0 (le_max_right (pullFirst j (c + 1) d a b - pullSecond j (c + 1) d a b) 0),
      mul_nonneg hc1 (le_max_right (pullFirst j c (d + 1) a b - pullSecond j c (d + 1) a b) 0), ma]

private lemma gap_upper_trivial (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pullFirst j a b c d - pullSecond j a b c d ≤
      a / (a + b) + (j : ℝ) - ((j : ℝ) + 1) * (c / (c + d)) := by
  have v_le : ∀ (m : ℕ) (x y z w : ℝ), 0 < x → 0 < y → 0 < z → 0 < w → value m x y z w ≤ m := by
    intro m
    induction m with
    | zero => intros; simp [value]
    | succ m ih =>
      intro x y z w hx hy hz hw
      change max (pullFirst m x y z w) (pullSecond m x y z w) ≤ (m + 1 : ℕ)
      push_cast
      apply max_le
      · unfold pullFirst
        have h1 := ih (x + 1) y z w (by positivity) hy hz hw
        have h2 := ih x (y + 1) z w hx (by positivity) hz hw
        have s : x / (x + y) + y / (x + y) = 1 := by field_simp
        nlinarith [show 0 ≤ x / (x + y) by positivity, show 0 ≤ y / (x + y) by positivity,
          show x / (x + y) ≤ 1 by rw [div_le_one (by positivity)]; linarith]
      · unfold pullSecond
        have h1 := ih x y (z + 1) w hx hy (by positivity) hw
        have h2 := ih x y z (w + 1) hx hy hz (by positivity)
        have s : z / (z + w) + w / (z + w) = 1 := by field_simp
        nlinarith [show 0 ≤ z / (z + w) by positivity, show 0 ≤ w / (z + w) by positivity,
          show z / (z + w) ≤ 1 by rw [div_le_one (by positivity)]; linarith]
  have v_ge : ∀ (m : ℕ) (x y z w : ℝ), 0 < x → 0 < y → 0 < z → 0 < w →
      (m : ℝ) * (z / (z + w)) ≤ value m x y z w := by
    intro m
    induction m with
    | zero => intros; simp [value]
    | succ m ih =>
      intro x y z w hx hy hz hw
      refine le_trans ?_ (le_max_right (pullFirst m x y z w) (pullSecond m x y z w))
      unfold pullSecond
      have h1 := ih x y (z + 1) w hx hy (by positivity) hw
      have h2 := ih x y z (w + 1) hx hy hz (by positivity)
      have m_id := mean_avg z w hz hw
      rw [compl_mean z w hz hw] at m_id
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ z / (z + w) by positivity),
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ w / (z + w) by positivity), m_id]
  have s1 : a / (a + b) + b / (a + b) = 1 := by field_simp
  have m_id := mean_avg c d hc hd
  rw [compl_mean c d hc hd] at m_id
  have p1 : pullFirst j a b c d ≤ a / (a + b) + j := by
    unfold pullFirst
    nlinarith [v_le j (a + 1) b c d (by positivity) hb hc hd,
      v_le j a (b + 1) c d ha (by positivity) hc hd, s1,
      show 0 ≤ a / (a + b) by positivity, show 0 ≤ b / (a + b) by positivity]
  have p2 : ((j : ℝ) + 1) * (c / (c + d)) ≤ pullSecond j a b c d := by
    unfold pullSecond
    nlinarith [v_ge j a b (c + 1) d ha hb (by positivity) hd,
      v_ge j a b c (d + 1) ha hb hc (by positivity), m_id,
      show 0 ≤ c / (c + d) by positivity, show 0 ≤ d / (c + d) by positivity]
  linarith

private lemma value_continuousOn {S : Set ℝ} (m : ℕ) (f1 f2 f3 f4 : ℝ → ℝ)
    (c1 : ContinuousOn f1 S) (c2 : ContinuousOn f2 S)
    (c3 : ContinuousOn f3 S) (c4 : ContinuousOn f4 S)
    (p1 : ∀ t ∈ S, 0 < f1 t) (p2 : ∀ t ∈ S, 0 < f2 t)
    (p3 : ∀ t ∈ S, 0 < f3 t) (p4 : ∀ t ∈ S, 0 < f4 t) :
    ContinuousOn (fun t => value m (f1 t) (f2 t) (f3 t) (f4 t)) S := by
  induction m generalizing f1 f2 f3 f4 with
  | zero => exact continuousOn_const
  | succ m ih =>
    change ContinuousOn (fun t => max (pullFirst m (f1 t) (f2 t) (f3 t) (f4 t))
      (pullSecond m (f1 t) (f2 t) (f3 t) (f4 t))) S
    unfold pullFirst pullSecond
    refine ContinuousOn.sup ?_ ?_
    · exact ((c1.div (c1.add c2) fun t ht => (add_pos (p1 t ht) (p2 t ht)).ne').mul
        (continuousOn_const.add (ih (fun t => f1 t + 1) f2 f3 f4 (c1.add continuousOn_const) c2 c3 c4
          (fun t ht => by linarith [p1 t ht]) p2 p3 p4))).add
        ((c2.div (c1.add c2) fun t ht => (add_pos (p1 t ht) (p2 t ht)).ne').mul
          (ih f1 (fun t => f2 t + 1) f3 f4 c1 (c2.add continuousOn_const) c3 c4
            p1 (fun t ht => by linarith [p2 t ht]) p3 p4))
    · exact ((c3.div (c3.add c4) fun t ht => (add_pos (p3 t ht) (p4 t ht)).ne').mul
        (continuousOn_const.add (ih f1 f2 (fun t => f3 t + 1) f4 c1 c2 (c3.add continuousOn_const) c4
          p1 p2 (fun t ht => by linarith [p3 t ht]) p4))).add
        ((c4.div (c3.add c4) fun t ht => (add_pos (p3 t ht) (p4 t ht)).ne').mul
          (ih f1 f2 f3 (fun t => f4 t + 1) c1 c2 c3 (c4.add continuousOn_const)
            p1 p2 p3 (fun t ht => by linarith [p4 t ht])))

private lemma gap_continuous_c (j : ℕ) (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun c => pullFirst j a b c (v - c) - pullSecond j a b c (v - c)) (Ioo 0 v) := by
  have id_c : ContinuousOn (fun c : ℝ => c) (Ioo 0 v) := continuousOn_id
  have id_d : ContinuousOn (fun c : ℝ => v - c) (Ioo 0 v) := continuousOn_const.sub continuousOn_id
  have hc_p : ∀ c ∈ Ioo 0 v, 0 < c := fun _ h => h.1
  have hd_p : ∀ c ∈ Ioo 0 v, 0 < v - c := fun _ h => sub_pos.mpr h.2
  unfold pullFirst pullSecond
  refine ContinuousOn.sub ?_ ?_
  · exact (continuousOn_const.mul (continuousOn_const.add
      (value_continuousOn j (fun _ => a + 1) (fun _ => b) id (fun c => v - c)
        continuousOn_const continuousOn_const id_c id_d
        (fun _ _ => by positivity) (fun _ _ => hb) hc_p hd_p))).add
      (continuousOn_const.mul (value_continuousOn j (fun _ => a) (fun _ => b + 1) id (fun c => v - c)
        continuousOn_const continuousOn_const id_c id_d
        (fun _ _ => ha) (fun _ _ => by positivity) hc_p hd_p))
  · exact ((id_c.div (id_c.add id_d) fun c hc => (add_pos (hc_p c hc) (hd_p c hc)).ne').mul
      (continuousOn_const.add (value_continuousOn j (fun _ => a) (fun _ => b) (fun c => c + 1) (fun c => v - c)
        continuousOn_const continuousOn_const (id_c.add continuousOn_const) id_d
        (fun _ _ => ha) (fun _ _ => hb) (fun c hc => by linarith [hc_p c hc]) hd_p))).add
      ((id_d.div (id_c.add id_d) fun c hc => (add_pos (hc_p c hc) (hd_p c hc)).ne').mul
        (value_continuousOn j (fun _ => a) (fun _ => b) id (fun c => v - c + 1)
          continuousOn_const continuousOn_const id_c (id_d.add continuousOn_const)
          (fun _ _ => ha) (fun _ _ => hb) hc_p (fun c hc => by linarith [hd_p c hc])))

private lemma gap_continuous_u (j : ℕ) (p c d : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hd : 0 < d) :
    ContinuousOn (fun u => pullFirst j (p * u) ((1 - p) * u) c d - pullSecond j (p * u) ((1 - p) * u) c d) (Ioi 0) := by
  have hf := sub_pos.mpr hp1
  have ca : ContinuousOn (fun u => p * u) (Ioi 0) := continuousOn_const.mul continuousOn_id
  have cb : ContinuousOn (fun u => (1 - p) * u) (Ioi 0) := continuousOn_const.mul continuousOn_id
  have pa : ∀ u ∈ Ioi 0, 0 < p * u := fun u hu => mul_pos hp hu
  have pb : ∀ u ∈ Ioi 0, 0 < (1 - p) * u := fun u hu => mul_pos hf hu
  unfold pullFirst pullSecond
  refine ContinuousOn.sub ?_ ?_
  · exact ((ca.div (ca.add cb) fun u hu => (add_pos (pa u hu) (pb u hu)).ne').mul
      (continuousOn_const.add (value_continuousOn j (fun u => p * u + 1) (fun u => (1 - p) * u)
        (fun _ => c) (fun _ => d) (ca.add continuousOn_const) cb continuousOn_const continuousOn_const
        (fun u hu => by linarith [pa u hu]) pb (fun _ _ => hc) (fun _ _ => hd)))).add
      ((cb.div (ca.add cb) fun u hu => (add_pos (pa u hu) (pb u hu)).ne').mul
        (value_continuousOn j (fun u => p * u) (fun u => (1 - p) * u + 1)
          (fun _ => c) (fun _ => d) ca (cb.add continuousOn_const) continuousOn_const continuousOn_const
          pa (fun u hu => by linarith [pb u hu]) (fun _ _ => hc) (fun _ _ => hd)))
  · exact (continuousOn_const.mul (continuousOn_const.add
      (value_continuousOn j (fun u => p * u) (fun u => (1 - p) * u) (fun _ => c + 1) (fun _ => d)
        ca cb continuousOn_const continuousOn_const pa pb (fun _ _ => by positivity) (fun _ _ => hd)))).add
      (continuousOn_const.mul (value_continuousOn j (fun u => p * u) (fun u => (1 - p) * u)
        (fun _ => c) (fun _ => d + 1) ca cb continuousOn_const continuousOn_const
        pa pb (fun _ _ => hc) (fun _ _ => by positivity)))

private lemma matched_gap (j : ℕ) (a1 b1 a2 b2 c d : ℝ)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (ha2 : 0 < a2) (hb2 : 0 < b2) (hc : 0 < c) (hd : 0 < d)
    (hm : ∀ s f : ℕ, s + f ≤ j →
      (a2 + s) / (a2 + s + (b2 + f)) ≤ (a1 + s) / (a1 + s + (b1 + f))) :
    pullFirst j a2 b2 c d - pullSecond j a2 b2 c d ≤
    pullFirst j a1 b1 c d - pullSecond j a1 b1 c d := by
  induction j generalizing a1 b1 a2 b2 c d with
  | zero =>
    have h0 := hm 0 0 (Nat.zero_le 0)
    simp only [Nat.cast_zero, add_zero] at h0
    simpa [pullFirst, pullSecond, value] using sub_le_sub_right h0 (c / (c + d))
  | succ j ih =>
    have h0 := hm 0 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, add_zero] at h0
    have hwin := ih (a1 + 1) b1 (a2 + 1) b2 c d (by positivity) hb1 (by positivity) hb2 hc hd
      (fun s f hsf => by
        have := hm (s + 1) f (by omega)
        push_cast at this
        simpa only [add_assoc, add_comm (1 : ℝ) (s : ℝ)] using this)
    have hfail := ih a1 (b1 + 1) a2 (b2 + 1) c d ha1 (by positivity) ha2 (by positivity) hc hd
      (fun s f hsf => by
        have := hm s (f + 1) (by omega)
        push_cast at this
        simpa only [add_assoc, add_comm (1 : ℝ) (f : ℝ)] using this)
    have hbw := ih a1 b1 a2 b2 (c + 1) d ha1 hb1 ha2 hb2 (by positivity) hd
      (fun s f hsf => hm s f (by omega))
    have hbf := ih a1 b1 a2 b2 c (d + 1) ha1 hb1 ha2 hb2 hc (by positivity)
      (fun s f hsf => hm s f (by omega))
    rw [symmetric_exchange j a2 b2 c d (by positivity) (by positivity),
        symmetric_exchange j a1 b1 c d (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) h0
        (max_le_max_right 0 hwin) (max_le_max_right 0 hfail)
        (max_le_max_right 0 (monotone_gap j a1 (b1 + 1) (a1 + 1) b1 c d ha1 hb1 hc hd
          (by linarith) (by linarith)))
    · have hc1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
      rw [swap_gap j (c + 1) d a2 b2, swap_gap j (c + 1) d a1 b1,
          swap_gap j c (d + 1) a2 b2, swap_gap j c (d + 1) a1 b1]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right 0 (neg_le_neg hbw)) (by positivity))
        (mul_le_mul_of_nonneg_left (max_le_max_right 0 (neg_le_neg hbf)) hc1)

-- Clean matched_after_success from matched_gap (dropping the unused `hord` line when editing).
private lemma matched_after_success (j : ℕ) (p u1 u2 c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hu1 : 0 < u1) (hu12 : u1 ≤ u2) (hc : 0 < c) (hd : 0 < d)
    (hnp : ((j : ℝ) + 1) * p ≤ 1) :
    pullFirst j (p * u2 + 1) ((1 - p) * u2) c d - pullSecond j (p * u2 + 1) ((1 - p) * u2) c d ≤
    pullFirst j (p * u1 + 1) ((1 - p) * u1) c d - pullSecond j (p * u1 + 1) ((1 - p) * u1) c d := by
  have hu2 := hu1.trans_le hu12
  have hf := sub_pos.mpr hp1
  apply matched_gap j (p * u1 + 1) ((1 - p) * u1) (p * u2 + 1) ((1 - p) * u2) c d
    (by positivity) (by positivity) (by positivity) (by positivity) hc hd
  intro s f hsf
  have h1 : (p * u2 + 1 + (s : ℝ)) / (p * u2 + 1 + s + ((1 - p) * u2 + f)) =
      p + (1 + s - (1 + s + f) * p) / (u2 + 1 + s + f) := by
    have hd2 : u2 + 1 + s + f ≠ 0 := by positivity
    rw [show p * u2 + 1 + s + ((1 - p) * u2 + f) = u2 + 1 + s + f by ring]
    field_simp; ring
  have h2 : (p * u1 + 1 + (s : ℝ)) / (p * u1 + 1 + s + ((1 - p) * u1 + f)) =
      p + (1 + s - (1 + s + f) * p) / (u1 + 1 + s + f) := by
    have hd1 : u1 + 1 + s + f ≠ 0 := by positivity
    rw [show p * u1 + 1 + s + ((1 - p) * u1 + f) = u1 + 1 + s + f by ring]
    field_simp; ring
  rw [h1, h2]
  have hnum : 0 ≤ 1 + (s : ℝ) - (1 + s + f) * p := by
    have hsf' : (s : ℝ) + f ≤ j := by exact_mod_cast hsf
    have := mul_le_mul_of_nonneg_right (show 1 + (s : ℝ) + f ≤ (j : ℝ) + 1 by linarith) hp.le
    linarith [Nat.cast_nonneg (α := ℝ) s]
  linarith [div_le_div_of_nonneg_left hnum (show 0 < u1 + 1 + s + f by positivity)
    (show u1 + 1 + s + f ≤ u2 + 1 + s + f by linarith)]

-- ============================================================
-- Section 2: Beta integrals, weighted tails D_i, and block test
-- ============================================================

private lemma beta_int_integrable {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => t ^ (c - 1) * (1 - t) ^ (d - 1)) volume 0 1 := by
  have hleft : IntervalIntegrable (fun t : ℝ => t ^ (c - 1) * (1 - t) ^ (d - 1)) volume 0 (1 / 2) := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (c - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ (d - 1)) (uIcc (0 : ℝ) (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (show (1 : ℝ) - t ≠ 0 by linarith [ht.2]))).continuousWithinAt
    exact hi.mul_continuousOn hcont
  have hright : IntervalIntegrable (fun t : ℝ => t ^ (c - 1) * (1 - t) ^ (d - 1)) volume (1 / 2) 1 := by
    have hi0 : IntervalIntegrable (fun t : ℝ => t ^ (d - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (d - 1)) volume (1 / 2) 1 := by
      have := (hi0.comp_sub_left 1).symm
      convert this using 1 <;> norm_num
    have hcont : ContinuousOn (fun t : ℝ => t ^ (c - 1)) (uIcc (1 / 2 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact (continuousAt_id.rpow_const (Or.inl (show t ≠ 0 by linarith [ht.1]))).continuousWithinAt
    exact hi.continuousOn_mul hcont
  exact hleft.trans hright

private lemma beta_int_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) := by
  have hint := beta_int_integrable hc hd
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t ^ (c - 1) * (1 - t) ^ (d - 1) := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  have hmid : 0 < ∫ t in (1 / 4 : ℝ)..(3 / 4), t ^ (c - 1) * (1 - t) ^ (d - 1) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · intro t ht
      exact ((continuousAt_id.rpow_const (Or.inl (show t ≠ 0 by linarith [ht.1]))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (show (1 : ℝ) - t ≠ 0 by linarith [ht.2])))).continuousWithinAt
    · intro t ht; exact hnn t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨1 / 2, by norm_num, ?_⟩
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), t ^ (c - 1) * (1 - t) ^ (d - 1) :=
    integral_nonneg (by norm_num) (fun t ht => hnn t ⟨ht.1, by linarith [ht.2]⟩)
  have h3 : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) :=
    integral_nonneg (by norm_num) (fun t ht => hnn t ⟨by linarith [ht.1], ht.2⟩)
  have s1 := integral_add_adjacent_intervals
    (hint.mono_set (show uIcc (0 : ℝ) (1 / 4) ⊆ uIcc 0 1 by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
    (hint.mono_set (show uIcc (1 / 4 : ℝ) (3 / 4) ⊆ uIcc 0 1 by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have s2 := integral_add_adjacent_intervals
    (hint.mono_set (show uIcc (0 : ℝ) (3 / 4) ⊆ uIcc 0 1 by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
    (hint.mono_set (show uIcc (3 / 4 : ℝ) 1 ⊆ uIcc 0 1 by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
  linarith

private lemma beta_int_shift {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1) =
      c / (c + d) * ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) ∧
    ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1) =
      d / (c + d) * ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) := by
  have hi1 := beta_int_integrable (show 0 < c + 1 by linarith) hd
  have hi2 := beta_int_integrable hc (show 0 < d + 1 by linarith)
  have hsum :
      (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)) +
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1)) =
      ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) := by
    have hadd := intervalIntegral.integral_add hi1 hi2
    calc (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)) +
         (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))
      _ = ∫ t in (0 : ℝ)..1, (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1) +
          t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1)) := hadd.symm
      _ = ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) := by
          refine integral_congr_ae ?_
          have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
          rw [ae_restrict_iff' measurableSet_uIoc] at h1
          filter_upwards [h1] with t ht htmem
          have hto := ht htmem
          have ht1 : 0 < 1 - t := sub_pos.mpr hto.2
          have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
            rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add hto.1, Real.rpow_one]
          have hpow2 : (1 - t) ^ ((d + 1) - 1) = (1 - t) * (1 - t) ^ (d - 1) := by
            rw [show (d + 1) - 1 = 1 + (d - 1) by ring, Real.rpow_add ht1, Real.rpow_one]
          rw [hpow1, hpow2]; ring
  have hrel :
      c * ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1) =
      d * ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1) := by
    have hsub : ∫ t in (0 : ℝ)..1,
        (c * (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1)) -
         d * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) = 0 := by
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ c * (1 - t) ^ d)
            (c * (x ^ (c - 1) * (1 - x) ^ ((d + 1) - 1)) -
             d * (x ^ ((c + 1) - 1) * (1 - x) ^ (d - 1))) x := by
        intro x hx
        have h1 : HasDerivAt (fun t : ℝ => t ^ c) (c * x ^ (c - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
        have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
          (hasDerivAt_id x).const_sub 1
        have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ d) (d * (1 - x) ^ (d - 1) * (-1)) x :=
          (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hx.2).ne')).comp x hsub1
        exact (h1.mul h2).congr_deriv (by
          rw [show c + 1 - 1 = c by ring, show d + 1 - 1 = d by ring]
          ring)
      have hcont : ContinuousOn (fun t : ℝ => t ^ c * (1 - t) ^ d) (Icc 0 1) := by
        intro t _
        exact ((ContinuousAt.rpow_const continuousAt_id (Or.inr hc.le)).mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hd.le))).continuousWithinAt
      rw [integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
        hcont hderiv ((hi2.const_mul c).sub (hi1.const_mul d))]
      rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - 0 = 1 by ring,
          Real.zero_rpow hc.ne', Real.zero_rpow hd.ne']
      ring
    rw [intervalIntegral.integral_sub (hi2.const_mul c) (hi1.const_mul d),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
    linarith
  have hpos : c + d ≠ 0 := (add_pos hc hd).ne'
  let I0 := ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)
  let I1 := ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)
  let I2 := ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1)
  change I1 = c / (c + d) * I0 ∧ I2 = d / (c + d) * I0
  change I1 + I2 = I0 at hsum
  change c * I2 = d * I1 at hrel
  constructor
  · have hmul : (c + d) * I1 = c * I0 := by linarith only [hrel, congrArg (c * ·) hsum]
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linarith only [hmul]
  · have hmul : (c + d) * I2 = d * I0 := by linarith only [hrel, congrArg (d * ·) hsum]
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linarith only [hmul]

private lemma beta_tail_integrable (i : ℕ) {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => t ^ i * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) volume 0 1 := by
  refine (beta_int_integrable hc hd).continuousOn_mul ?_
  intro t _
  exact ((continuousAt_id.pow i).mul
    ((continuousAt_id.sub continuousAt_const).max continuousAt_const)).continuousWithinAt

private lemma tail_martingale (i : ℕ) {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let D := fun (x y : ℝ) =>
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ (x - 1) * (1 - t) ^ (y - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1))
    c / (c + d) * D (c + 1) d + d / (c + d) * D c (d + 1) = D c d := by
  dsimp only
  obtain ⟨hs1, hs2⟩ := beta_int_shift hc hd
  have hBp := (beta_int_pos hc hd).ne'
  have hc1 : c / (c + d) ≠ 0 := by positivity
  have hd1 : d / (c + d) ≠ 0 := by positivity
  have t1 : c / (c + d) *
      ((∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) =
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
    rw [hs1]; field_simp
  have t2 : d / (c + d) *
      ((∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) =
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
    rw [hs2]; field_simp
  rw [t1, t2, ← add_div]
  congr 1
  rw [← intervalIntegral.integral_add (beta_tail_integrable i (by linarith) hd) (beta_tail_integrable i hc (by linarith))]
  refine integral_congr_ae ?_
  have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
  rw [ae_restrict_iff' measurableSet_uIoc] at h1
  filter_upwards [h1] with t ht htmem
  have hto := ht htmem
  have ht1 : 0 < 1 - t := sub_pos.mpr hto.2
  have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
    rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add hto.1, Real.rpow_one]
  have hpow2 : (1 - t) ^ ((d + 1) - 1) = (1 - t) * (1 - t) ^ (d - 1) := by
    rw [show (d + 1) - 1 = 1 + (d - 1) by ring, Real.rpow_add ht1, Real.rpow_one]
  rw [hpow1, hpow2]; ring

private lemma tail_succ_eq (i : ℕ) {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let D := fun (k : ℕ) (x y : ℝ) =>
      (∫ t in (0 : ℝ)..1, t ^ k * max (t - L) 0 * (t ^ (x - 1) * (1 - t) ^ (y - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1))
    c / (c + d) * D i (c + 1) d = D (i + 1) c d := by
  dsimp only
  obtain ⟨hs1, _⟩ := beta_int_shift hc hd
  have hBp := (beta_int_pos hc hd).ne'
  have hc1 : c / (c + d) ≠ 0 := by positivity
  have t1 : c / (c + d) *
      ((∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) =
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
    rw [hs1]; field_simp
  rw [t1]
  congr 1
  refine integral_congr_ae ?_
  have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
  rw [ae_restrict_iff' measurableSet_uIoc] at h1
  filter_upwards [h1] with t ht htmem
  have hto := ht htmem
  have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
    rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add hto.1, Real.rpow_one]
  rw [hpow1, pow_succ]; ring

private lemma tail_nonneg (i : ℕ) {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 ≤ (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
  refine div_nonneg (integral_nonneg (by norm_num) fun t ht => ?_) (beta_int_pos hc hd).le
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.1 i) (le_max_right _ _))
    (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))

private lemma tail_anti_L (i : ℕ) {c d L1 L2 : ℝ} (hc : 0 < c) (hd : 0 < d) (hL : L1 ≤ L2) :
    (∫ t in (0 : ℝ)..1, t ^ i * max (t - L2) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) ≤
    (∫ t in (0 : ℝ)..1, t ^ i * max (t - L1) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
  refine div_le_div_of_nonneg_right ?_ (beta_int_pos hc hd).le
  refine integral_mono_on (by norm_num) (beta_tail_integrable i hc hd) (beta_tail_integrable i hc hd) ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (pow_nonneg ht.1 i))
    (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))

private lemma tail_zero_le_mean {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) (hL : 0 ≤ L) :
    (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) ≤ c / (c + d) := by
  obtain ⟨hs1, _⟩ := beta_int_shift hc hd
  have hBp := beta_int_pos hc hd
  rw [show c / (c + d) = (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) by rw [hs1, mul_div_cancel_right₀ _ hBp.ne']]
  refine div_le_div_of_nonneg_right ?_ hBp.le
  refine integral_mono_on (by norm_num) (beta_tail_integrable 0 hc hd)
    (beta_int_integrable (by linarith) hd) fun t ht => ?_
  by_cases h0 : t = 0
  · subst h0
    simp only [pow_zero, one_mul, zero_sub, max_eq_right (neg_nonpos.mpr hL), zero_mul]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (by norm_num) _)
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
      rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [pow_zero, one_mul, hpow1]
    have hm : max (t - L) 0 ≤ t := max_le (by linarith) ht.1
    nlinarith [mul_nonneg (Real.rpow_nonneg ht.1 (c - 1)) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) (d - 1))]

private lemma tail_fail_le (i : ℕ) {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let D := fun (x y : ℝ) =>
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - L) 0 * (t ^ (x - 1) * (1 - t) ^ (y - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1))
    D c (d + 1) ≤ D c d := by
  dsimp only
  let f := fun t : ℝ => t ^ i * max (t - L) 0
  let m := c / (c + d)
  let B := ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)
  have hBp : 0 < B := beta_int_pos hc hd
  obtain ⟨hs1, hs2⟩ := beta_int_shift hc hd
  have hcov : 0 ≤ ∫ t in (0 : ℝ)..1,
      (f t - f m) * (t - m) * (t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
    refine integral_nonneg (by norm_num) fun t ht => ?_
    have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → f u ≤ f v := fun u v hu huv =>
      mul_le_mul (pow_le_pow_left₀ hu huv i) (max_le_max_right 0 (by linarith))
        (le_max_right _ _) (pow_nonneg (hu.trans huv) i)
    have hprod : 0 ≤ (f t - f m) * (t - m) := by
      rcases le_total m t with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hmono m t (by positivity) h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono t m ht.1 h)) (sub_nonpos.mpr h)
    exact mul_nonneg hprod (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
  have hf_int := beta_tail_integrable i (L := L) hc hd
  have hft_int : IntervalIntegrable (fun t => f t * t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) volume 0 1 := by
    have := beta_tail_integrable i (L := L) (show 0 < c + 1 by linarith) hd
    refine this.congr_ae ?_
    filter_upwards [ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)] with t ht
    have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
      rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]
    rw [hpow1]; ring
  have hw_int := beta_int_integrable hc hd
  have hwt_int : IntervalIntegrable (fun t => t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) volume 0 1 := by
    have := beta_int_integrable (show 0 < c + 1 by linarith) hd
    refine this.congr_ae ?_
    filter_upwards [ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)] with t ht
    have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
      rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]
    rw [hpow1]; ring
  have hwt_eq : ∫ t in (0 : ℝ)..1, t * (t ^ (c - 1) * (1 - t) ^ (d - 1)) = m * B := by
    calc _ = ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1) := by
          refine integral_congr_ae ?_
          have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
          rw [ae_restrict_iff' measurableSet_uIoc] at h1
          filter_upwards [h1] with t ht htmem
          rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add (ht htmem).1, Real.rpow_one]; ring
      _ = m * B := hs1
  have hft_eq : ∫ t in (0 : ℝ)..1, f t * t * (t ^ (c - 1) * (1 - t) ^ (d - 1)) =
      ∫ t in (0 : ℝ)..1, f t * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)) := by
    refine integral_congr_ae ?_
    have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
    rw [ae_restrict_iff' measurableSet_uIoc] at h1
    filter_upwards [h1] with t ht htmem
    rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add (ht htmem).1, Real.rpow_one]; ring
  have hexp :
      ∫ t in (0 : ℝ)..1, (f t - f m) * (t - m) * (t ^ (c - 1) * (1 - t) ^ (d - 1)) =
      (∫ t in (0 : ℝ)..1, f t * t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) -
      m * (∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) -
      f m * ((∫ t in (0 : ℝ)..1, t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) - m * B) := by
    calc _ = ∫ t in (0 : ℝ)..1,
          ((f t * t * (t ^ (c - 1) * (1 - t) ^ (d - 1)) - m * (f t * (t ^ (c - 1) * (1 - t) ^ (d - 1)))) -
           f m * (t * (t ^ (c - 1) * (1 - t) ^ (d - 1)) - m * (t ^ (c - 1) * (1 - t) ^ (d - 1)))) := by
          congr 1; ext t; ring
      _ = _ := by
          rw [intervalIntegral.integral_sub (hft_int.sub (hf_int.const_mul m)) ((hwt_int.sub (hw_int.const_mul m)).const_mul (f m)),
              intervalIntegral.integral_sub hft_int (hf_int.const_mul m),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub hwt_int (hw_int.const_mul m), intervalIntegral.integral_const_mul]
  rw [hexp, hwt_eq, sub_self, mul_zero, sub_zero, hft_eq] at hcov
  have hmart := tail_martingale i (L := L) hc hd
  dsimp only at hmart
  have hsucc : m * ((∫ t in (0 : ℝ)..1, f t * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1)) =
      (∫ t in (0 : ℝ)..1, f t * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) / B := by
    rw [hs1]
    have hBne : B ≠ 0 := hBp.ne'
    have hcdne : c + d ≠ 0 := (add_pos hc hd).ne'
    have hcne : c ≠ 0 := hc.ne'
    show c / (c + d) * (_ / (c / (c + d) * B)) = _ / B
    field_simp
  have hge : (∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) / B ≤
      (∫ t in (0 : ℝ)..1, f t * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
      ∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1) := by
    have hm_pos : 0 < m := by unfold m; positivity
    have hdiv : m * ((∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) / B) ≤
        (∫ t in (0 : ℝ)..1, f t * (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) / B := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hBp.le
    rw [← hsucc] at hdiv
    exact le_of_mul_le_mul_left hdiv hm_pos
  have hd_pos : 0 < d / (c + d) := by positivity
  have hm_sum : m + d / (c + d) = 1 := by unfold m; field_simp
  have h1 := mul_le_mul_of_nonneg_left hge (show 0 ≤ m by unfold m; positivity)
  have h2 := congrArg (fun x => x * ((∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) / B)) hm_sum
  have h3 : d / (c + d) * ((∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) /
      ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1)) ≤
      d / (c + d) * ((∫ t in (0 : ℝ)..1, f t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) / B) := by
    linarith only [hmart, h1, h2]
  exact le_of_mul_le_mul_left h3 hd_pos

-- One-sided shortfall bound: F_j(A, B) ≤ D_0(B, x)
private lemma shortfall_le_tail (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (-(pullFirst j a b c d - pullSecond j a b c d)) 0 ≤
      (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - a / (a + b)) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
  induction j generalizing a b c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero, neg_sub]
    let x := a / (a + b)
    let B := ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)
    have hBp : 0 < B := beta_int_pos hc hd
    obtain ⟨hs1, _⟩ := beta_int_shift hc hd
    refine max_le ?_ (tail_nonneg 0 hc hd)
    have hsub : ∫ t in (0 : ℝ)..1, (t - x) * (t ^ (c - 1) * (1 - t) ^ (d - 1)) =
        (c / (c + d) - x) * B := by
      have hi1 : IntervalIntegrable (fun t : ℝ => t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) volume 0 1 := by
        refine (beta_int_integrable (show 0 < c + 1 by linarith) hd).congr_ae ?_
        filter_upwards [ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)] with t ht
        rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]; ring
      have hi2 := (beta_int_integrable hc hd).const_mul x
      calc _ = ∫ t in (0 : ℝ)..1, (t * (t ^ (c - 1) * (1 - t) ^ (d - 1)) -
            x * (t ^ (c - 1) * (1 - t) ^ (d - 1))) := by congr 1; ext t; ring
        _ = (∫ t in (0 : ℝ)..1, t * (t ^ (c - 1) * (1 - t) ^ (d - 1))) - x * B := by
            rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
        _ = c / (c + d) * B - x * B := by
            congr 1
            rw [← hs1]
            refine integral_congr_ae ?_
            have h1 := ae_Ioo_uIoc (by norm_num : (0 : ℝ) ≤ 1)
            rw [ae_restrict_iff' measurableSet_uIoc] at h1
            filter_upwards [h1] with t ht htmem
            rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add (ht htmem).1, Real.rpow_one]; ring
        _ = _ := by ring
    have hle : (c / (c + d) - x) * B ≤
        ∫ t in (0 : ℝ)..1, t ^ 0 * max (t - x) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
      rw [← hsub]
      refine integral_mono_on (by norm_num) ?_ (beta_tail_integrable 0 hc hd) ?_
      · exact (beta_int_integrable hc hd).continuousOn_mul (by intro t _; exact (continuousAt_id.sub continuousAt_const).continuousWithinAt)
      · intro t ht
        rw [pow_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
    exact (le_div_iff₀ hBp).mpr hle
  | succ j ih =>
    refine max_le ?_ (tail_nonneg 0 hc hd)
    rw [symmetric_exchange j a b c d (by positivity) (by positivity)]
    dsimp only
    rw [swap_gap j (c + 1) d a b, swap_gap j c (d + 1) a b]
    have h1 := ih a b (c + 1) d ha hb (by positivity) hd
    have h2 := ih a b c (d + 1) ha hb hc (by positivity)
    have hmart := tail_martingale 0 (L := a / (a + b)) hc hd
    dsimp only at hmart
    have ha0 : 0 ≤ a / (a + b) := by positivity
    have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
    have hc0 : 0 ≤ c / (c + d) := by positivity
    have hc1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
    rw [compl_mean c d hc hd] at hc1 ⊢
    have e1 := mul_le_mul_of_nonneg_left h1 hc0
    have e2 := mul_le_mul_of_nonneg_left h2 hc1
    have hpos : 0 ≤ a / (a + b) * max (pullFirst j (a + 1) b c d - pullSecond j (a + 1) b c d) 0 +
        (1 - a / (a + b)) * max (pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d) 0 := by
      positivity
    linarith [hmart, e1, e2, hpos]

private lemma weighted_shortfall_le (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    c / (c + d) * max (-(pullFirst j a b (c + 1) d - pullSecond j a b (c + 1) d)) 0 ≤
      (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - a / (a + b)) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
  have h := shortfall_le_tail j a b (c + 1) d ha hb (by positivity) hd
  have hs := tail_succ_eq 0 (L := a / (a + b)) hc hd
  dsimp only at hs
  rw [← hs]
  exact mul_le_mul_of_nonneg_left h (by positivity)

-- Direct recursive E[(Y_k - l)_+] (inlined via Nat.rec so no extra def is declared).
private lemma blockExp_ge_tail (k : ℕ) (c d l : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (∫ t in (0 : ℝ)..1,
      max ((c + (k : ℝ) * t) / (c + d + k) - l) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) ≤
    Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun x y => max (x / (x + y) - l) 0)
      (fun _ f x y => x / (x + y) * f (x + 1) y + y / (x + y) * f x (y + 1)) k c d := by
  induction k generalizing c d with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [intervalIntegral.integral_const_mul, mul_div_cancel_right₀ _ (beta_int_pos hc hd).ne']
    exact le_rfl
  | succ k ih =>
    dsimp only
    have h1 := ih (c + 1) d (by positivity) hd
    have h2 := ih c (d + 1) hc (by positivity)
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (c + d) by positivity))
      (mul_le_mul_of_nonneg_left h2 (show 0 ≤ d / (c + d) by positivity))
    refine le_trans ?_ hsum
    obtain ⟨hs1, hs2⟩ := beta_int_shift hc hd
    have hBp := (beta_int_pos hc hd).ne'
    have hc1 : c / (c + d) ≠ 0 := by positivity
    have hd1 : d / (c + d) ≠ 0 := by positivity
    have e1 : c / (c + d) *
        ((∫ t in (0 : ℝ)..1, max (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) 0 *
          (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) =
        (∫ t in (0 : ℝ)..1, max (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) 0 *
          (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by rw [hs1]; field_simp
    have e2 : d / (c + d) *
        ((∫ t in (0 : ℝ)..1, max ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) 0 *
          (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) =
        (∫ t in (0 : ℝ)..1, max ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) 0 *
          (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by rw [hs2]; field_simp
    rw [e1, e2, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (beta_int_pos hc hd).le
    have hi0 : IntervalIntegrable (fun t : ℝ =>
        max ((c + ((k + 1 : ℕ) : ℝ) * t) / (c + d + (k + 1 : ℕ)) - l) 0 *
          (t ^ (c - 1) * (1 - t) ^ (d - 1))) volume 0 1 :=
      (beta_int_integrable hc hd).continuousOn_mul (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ =>
        max ((c + ((k + 1 : ℕ) : ℝ) * t) / (c + d + (k + 1 : ℕ)) - l) 0))
    have hi1 : IntervalIntegrable (fun t : ℝ =>
        max (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) 0 *
          (t ^ ((c + 1) - 1) * (1 - t) ^ (d - 1))) volume 0 1 :=
      (beta_int_integrable (by linarith) hd).continuousOn_mul (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ =>
        max (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) 0))
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        max ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) 0 *
          (t ^ (c - 1) * (1 - t) ^ ((d + 1) - 1))) volume 0 1 :=
      (beta_int_integrable hc (by linarith)).continuousOn_mul (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ =>
        max ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) 0))
    have hadd := intervalIntegral.integral_add hi1 hi2
    rw [← hadd]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hi0 (hi1.add hi2) ?_
    have hIoo : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [h0, h1] with t ht0 ht1 hmem
      exact ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 ht1⟩
    filter_upwards [hIoo] with t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow1 : t ^ ((c + 1) - 1) = t * t ^ (c - 1) := by
      rw [show (c + 1) - 1 = 1 + (c - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]
    have hpow2 : (1 - t) ^ ((d + 1) - 1) = (1 - t) * (1 - t) ^ (d - 1) := by
      rw [show (d + 1) - 1 = 1 + (d - 1) by ring, Real.rpow_add ht1, Real.rpow_one]
    rw [hpow1, hpow2]
    have hconv : max ((c + ((k + 1 : ℕ) : ℝ) * t) / (c + d + (k + 1 : ℕ)) - l) 0 ≤
        t * max (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) 0 +
        (1 - t) * max ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) 0 := by
      have hid : (c + ((k + 1 : ℕ) : ℝ) * t) / (c + d + (k + 1 : ℕ)) - l =
          t * (((c + 1) + (k : ℝ) * t) / ((c + 1) + d + k) - l) +
          (1 - t) * ((c + (k : ℝ) * t) / (c + (d + 1) + k) - l) := by
        push_cast
        have dpos : c + d + (k : ℝ) + 1 ≠ 0 := by positivity
        rw [show (c + 1) + d + (k : ℝ) = c + d + (k : ℝ) + 1 by ring,
            show c + (d + 1) + (k : ℝ) = c + d + (k : ℝ) + 1 by ring]
        field_simp; ring
      apply max_le
      · rw [hid]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1.le)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1.le)
      · exact add_nonneg (mul_nonneg ht.1.le (le_max_right _ _))
          (mul_nonneg ht1.le (le_max_right _ _))
    have hw : 0 ≤ t ^ (c - 1) * (1 - t) ^ (d - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht1.le _)
    have := mul_le_mul_of_nonneg_right hconv hw
    linarith

private lemma block_test_ineq (h k : ℕ) (a b c d l : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hkh : k ≤ h)
    (hl : a / (a + b) + (h : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) ≤ l) :
    Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun x y => max (x / (x + y) - l) 0)
      (fun _ f x y => x / (x + y) * f (x + 1) y + y / (x + y) * f x (y + 1)) k c d -
      a / (a + b) - (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) ≤
    max (-(pullFirst h a b c d - pullSecond h a b c d)) 0 := by
  let B : ℕ → ℝ → ℝ → ℝ := fun m =>
    Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun x y => max (x / (x + y) - l) 0)
      (fun _ f x y => x / (x + y) * f (x + 1) y + y / (x + y) * f x (y + 1)) m
  have b_le : ∀ (m : ℕ) (x y : ℝ), 0 < x → 0 < y → 0 ≤ l → B m x y ≤ x / (x + y) := by
    intro m
    induction m with
    | zero => intro x y hx hy hl0; exact max_le (by linarith) (by positivity)
    | succ m ihm =>
      intro x y hx hy hl0
      dsimp only [B]
      have m1 := ihm (x + 1) y (by positivity) hy hl0
      have m2 := ihm x (y + 1) hx (by positivity) hl0
      have hm := mean_avg x y hx hy
      rw [compl_mean x y hx hy] at hm
      nlinarith [mul_le_mul_of_nonneg_left m1 (show 0 ≤ x / (x + y) by positivity),
        mul_le_mul_of_nonneg_left m2 (show 0 ≤ y / (x + y) by positivity), hm]
  induction h generalizing k a b c d with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hkh
    subst hk0
    simp only [Nat.cast_zero, zero_mul, sub_zero, pullFirst, pullSecond, value, add_zero, mul_one, mul_zero, neg_sub] at hl ⊢
    change max (c / (c + d) - l) 0 - a / (a + b) ≤ max (c / (c + d) - a / (a + b)) 0
    have hm1 : max (c / (c + d) - l) 0 ≤ max (c / (c + d) - a / (a + b)) 0 :=
      max_le_max_right 0 (by linarith only [hl])
    linarith only [hm1, show 0 ≤ a / (a + b) by positivity]
  | succ h ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      change max (c / (c + d) - l) 0 - a / (a + b) ≤ _
      have hfree := free_info (h + 1) a b c d ha hb hc hd
      rcases le_or_gt (c / (c + d)) l with hcl | hcl
      · rw [max_eq_right (sub_nonpos.mpr hcl), zero_sub]
        linarith only [le_max_right (-(pullFirst (h + 1) a b c d - pullSecond (h + 1) a b c d)) 0,
          show 0 ≤ a / (a + b) by positivity]
      · rw [max_eq_left (sub_pos.mpr hcl).le]
        refine le_trans ?_ (le_max_left _ _)
        push_cast at hfree hl
        linarith only [hfree, hl, show 0 ≤ a / (a + b) by positivity]
    | succ k =>
      rcases le_or_gt (B (k + 1) c d - a / (a + b) -
          ((k + 1 : ℕ) : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b))) 0 with hneg | hpos
      · exact hneg.trans (le_max_right _ _)
      have hdec1 : a / (a + (b + 1)) ≤ a / (a + b) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
      have hdec2 : (a + 1) / (a + 1 + (b + 1)) ≤ (a + 1) / (a + 1 + b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hstep : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1))) ≤
          ((h + 1 : ℕ) : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
        push_cast
        have hm := mul_le_mul hdec1 hdec2 (by positivity) (by positivity)
        nlinarith only [hm, Nat.cast_nonneg (α := ℝ) h,
          show 0 ≤ a / (a + b) * ((a + 1) / (a + 1 + b)) by positivity]
      have hf_pos : 0 < max (-(pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d)) 0 := by
        rcases eq_or_lt_of_le hkh with heq | hlt
        · have hl0 : 0 ≤ l := le_trans (by positivity) hl
          have hbl := b_le (k + 1) c d hc hd hl0
          have hfree := free_info h a (b + 1) c d ha (by positivity) hc hd
          rw [heq] at hpos
          exact lt_of_lt_of_le (by
            rw [heq] at hbl
            push_cast at hpos
            have hdec_m : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1))) ≤
                (h : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
              have hm := mul_le_mul hdec1 hdec2 (by positivity) (by positivity)
              nlinarith only [hm, Nat.cast_nonneg (α := ℝ) h]
            linarith only [hpos, hbl, hfree, hdec1, hdec_m,
              show 0 ≤ a / (a + b) * ((a + 1) / (a + 1 + b)) by positivity]) (le_max_left _ _)
        · have hl' : a / (a + (b + 1)) + (h : ℝ) * (a / (a + (b + 1))) *
              ((a + 1) / (a + 1 + (b + 1))) ≤ l := by linarith only [hl, hdec1, hstep]
          have hih := ih (k + 1) a (b + 1) c d ha (by positivity) hc hd (by omega) hl'
          have hstep' : ((k + 1 : ℕ) : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1))) ≤
              ((k + 1 : ℕ) : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
            have hm := mul_le_mul hdec1 hdec2 (by positivity) (by positivity)
            nlinarith only [hm, Nat.cast_nonneg (α := ℝ) (k + 1)]
          linarith only [hpos, hih, hdec1, hstep']
      have hg_neg : pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d < 0 := by
        rcases lt_or_ge (pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d) 0 with hlt | hge
        · exact hlt
        · rw [max_eq_right (neg_nonpos.mpr hge)] at hf_pos; linarith
      have hj_fail : max (pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d) 0 = 0 :=
        max_eq_right hg_neg.le
      have hkh' : (h : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) ≤
          ((h + 1 : ℕ) : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
        push_cast; nlinarith only [show 0 ≤ a / (a + b) * ((a + 1) / (a + 1 + b)) by positivity]
      have hl_down : a / (a + b) + (h : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) ≤ l := by
        linarith only [hl, hkh']
      have h1 := ih k a b (c + 1) d ha hb (by positivity) hd (by omega) hl_down
      have h2 := ih k a b c (d + 1) ha hb hc (by positivity) (by omega) hl_down
      have hj_win := one_sided_pos_bound h (a + 1) b c d (by positivity) hb hc hd
      have havg := add_le_add
        (mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (c + d) by positivity))
        (mul_le_mul_of_nonneg_left h2 (show 0 ≤ d / (c + d) by positivity))
      have hsc : c / (c + d) + d / (c + d) = 1 := by field_simp
      rw [symmetric_exchange h a b c d (by positivity) (by positivity)]
      dsimp only
      rw [hj_fail, mul_zero, add_zero, compl_mean c d hc hd,
          swap_gap h (c + 1) d a b, swap_gap h c (d + 1) a b]
      refine le_trans ?_ (le_max_left _ _)
      have hwa := mul_le_mul_of_nonneg_left hj_win (show 0 ≤ a / (a + b) by positivity)
      have hrew :
          c / (c + d) * (B k (c + 1) d - a / (a + b) -
              (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b))) +
            d / (c + d) * (B k c (d + 1) - a / (a + b) -
              (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b))) =
          c / (c + d) * B k (c + 1) d + d / (c + d) * B k c (d + 1) -
            a / (a + b) - (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) := by
        linear_combination -(a / (a + b) + (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b))) * hsc
      have havg' : c / (c + d) * B k (c + 1) d + d / (c + d) * B k c (d + 1) -
            a / (a + b) - (k : ℝ) * (a / (a + b)) * ((a + 1) / (a + 1 + b)) ≤
          c / (c + d) * max (-(pullFirst h a b (c + 1) d - pullSecond h a b (c + 1) d)) 0 +
            d / (c + d) * max (-(pullFirst h a b c (d + 1) - pullSecond h a b c (d + 1))) 0 := by
        rwa [← hrew]
      push_cast
      linarith only [havg', hwa]

-- ============================================================
-- Section 3: Lemma 1 (weighted tail difference) and Lemma 2 (tail at indifference)
-- ============================================================

private lemma lemma1_step (j : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d) 0 -
      (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - a / (a + b)) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) ≤
    max (pullFirst (j + 1) a b c d - pullSecond (j + 1) a b c d) 0 := by
  have hd1 := tail_nonneg 1 (L := a / (a + b)) hc hd
  rcases le_or_gt (pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d) 0 with hle | hgt
  · rw [max_eq_right hle, zero_sub]
    linarith [le_max_right (pullFirst (j + 1) a b c d - pullSecond (j + 1) a b c d) 0]
  have hbm' : pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d ≤
      pullFirst j a b c (d + 1) - pullSecond j a b c (d + 1) := by
    have t1 := monotone_gap j a (b + 1) a b c d ha hb hc hd le_rfl (by linarith)
    have t2 := monotone_gap j c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
    rw [swap_gap j c d a b, swap_gap j c (d + 1) a b] at t2
    linarith
  have hfb : max (pullFirst j c (d + 1) a b - pullSecond j c (d + 1) a b) 0 = 0 := by
    rw [swap_gap j c (d + 1) a b]
    exact max_eq_right (by linarith)
  have hwin : max (pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d) 0 ≤
      max (pullFirst j (a + 1) b c d - pullSecond j (a + 1) b c d) 0 :=
    max_le_max_right 0 (monotone_gap j a (b + 1) (a + 1) b c d ha hb hc hd (by linarith) (by linarith))
  have hw := weighted_shortfall_le j a b c d ha hb hc hd
  refine le_trans ?_ (le_max_left _ _)
  rw [symmetric_exchange j a b c d (by positivity) (by positivity)]
  dsimp only
  rw [hfb, mul_zero, add_zero, swap_gap j (c + 1) d a b]
  have ha0 : 0 ≤ a / (a + b) := by positivity
  have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
  linarith [mul_le_mul_of_nonneg_left hwin ha0,
    mul_le_mul_of_nonneg_left (le_max_left (pullFirst j a (b + 1) c d - pullSecond j a (b + 1) c d) 0) ha1, hw]

private lemma lemma1_lower (j : ℕ) (a b c d L : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hy : c / (c + d) ≤ L) :
    a / (a + b) - L - (j : ℝ) *
      ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - L) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))) ≤
    max (pullFirst j a b c d - pullSecond j a b c d) 0 := by
  induction j generalizing a b c d with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    exact le_trans (by linarith) (le_max_left _ _)
  | succ j ih =>
    let D1 := fun x y : ℝ =>
      (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - L) 0 * (t ^ (x - 1) * (1 - t) ^ (y - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1))
    rcases le_or_gt (a / (a + b) - L - ((j + 1 : ℕ) : ℝ) * D1 c d) 0 with hneg | hpos
    · exact hneg.trans (le_max_right _ _)
    have hDnn : 0 ≤ D1 c d := tail_nonneg 1 hc hd
    have hxL : L < a / (a + b) := by
      have : 0 ≤ ((j + 1 : ℕ) : ℝ) * D1 c d := mul_nonneg (Nat.cast_nonneg _) hDnn
      linarith
    have hy_down : c / (c + (d + 1)) ≤ L :=
      (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)).trans hy
    have hD_down : D1 c (d + 1) ≤ D1 c d := tail_fail_le 1 hc hd
    have hfb_pos : 0 < max (pullFirst j a b c (d + 1) - pullSecond j a b c (d + 1)) 0 := by
      have hih := ih a b c (d + 1) ha hb hc (by positivity) hy_down
      push_cast at hpos
      have : (j : ℝ) * D1 c (d + 1) ≤ (j : ℝ) * D1 c d := mul_le_mul_of_nonneg_left hD_down (Nat.cast_nonneg _)
      linarith
    have hfb_zero : max (pullFirst j c (d + 1) a b - pullSecond j c (d + 1) a b) 0 = 0 := by
      rw [swap_gap j c (d + 1) a b]
      rcases lt_or_ge (pullFirst j a b c (d + 1) - pullSecond j a b c (d + 1)) 0 with hlt | hge
      · rw [max_eq_right hlt.le] at hfb_pos; linarith
      · exact max_eq_right (neg_nonpos.mpr hge)
    have h1 := ih (a + 1) b c d (by positivity) hb hc hd hy
    have h2 := ih a (b + 1) c d ha (by positivity) hc hd hy
    have hw := weighted_shortfall_le j a b c d ha hb hc hd
    have hw' : c / (c + d) * max (-(pullFirst j a b (c + 1) d - pullSecond j a b (c + 1) d)) 0 ≤ D1 c d :=
      hw.trans (tail_anti_L 1 hc hd hxL.le)
    have ma := mean_avg a b ha hb
    refine le_trans ?_ (le_max_left _ _)
    rw [symmetric_exchange j a b c d (by positivity) (by positivity)]
    dsimp only
    rw [hfb_zero, mul_zero, add_zero, swap_gap j (c + 1) d a b]
    have ha0 : 0 ≤ a / (a + b) := by positivity
    have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
    have havg := add_le_add (mul_le_mul_of_nonneg_left h1 ha0) (mul_le_mul_of_nonneg_left h2 ha1)
    push_cast
    linarith [havg, ma, hw']

-- Elementary numerical bounds for C = 8
private lemma inv_e_lt : Real.exp (-1 : ℝ) < 10 / 27 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma x_mul_exp_neg_le {K x : ℝ} (hK : 0 < K) :
    x * Real.exp (-(K * x)) ≤ (10 / 27 : ℝ) / K := by
  have h1 : K * x ≤ Real.exp (K * x - 1) := by linarith [Real.add_one_le_exp (K * x - 1)]
  rw [Real.exp_sub] at h1
  have h2 : K * x * Real.exp (-(K * x)) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos (K * x)).le)
    have hsimp : Real.exp (K * x) / Real.exp 1 * (Real.exp (K * x))⁻¹ = Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    linarith only [hm, hsimp]
  have h3 : K * x * Real.exp (-(K * x)) ≤ 10 / 27 := h2.trans inv_e_lt.le
  rw [le_div_iff₀ hK]
  linarith

private lemma sq_mul_exp_neg_le {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(K * x)) ≤ 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2 := by
  have h := x_mul_exp_neg_le (K := K / 2) (x := x) (by positivity)
  have hnn : 0 ≤ x * Real.exp (-(K / 2 * x)) := by positivity
  have hsq := pow_le_pow_left₀ hnn h 2
  have hl : (x * Real.exp (-(K / 2 * x))) ^ 2 = x ^ 2 * Real.exp (-(K * x)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hr : ((10 / 27 : ℝ) / (K / 2)) ^ 2 = 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2 := by
    field_simp; ring
  rwa [hl, hr] at hsq

private lemma log_80_33_lt : Real.log (80 / 33 : ℝ) < 9 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (80 / 33 : ℝ) ^ 10 < (Real.exp (9 / 10)) ^ 10 := by
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (9 / 10 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        show Real.exp ((9 : ℕ) : ℝ) = (Real.exp 1) ^ 9 by simp [← Real.exp_nat_mul]]
    exact (by norm_num : (80 / 33 : ℝ) ^ 10 < (2.718 : ℝ) ^ 9).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  by_contra! hle
  exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le hle 10) hpow

private lemma log_80_33_gt : (4 / 5 : ℝ) < Real.log (80 / 33 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (4 / 5)) ^ 10 < (80 / 33 : ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (4 / 5 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        show Real.exp ((8 : ℕ) : ℝ) = (Real.exp 1) ^ 8 by simp [← Real.exp_nat_mul]]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num : (2.719 : ℝ) ^ 8 < (80 / 33 : ℝ) ^ 10)
  by_contra! hle
  exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hle 10) hpow

private lemma log_40_11_lt : Real.log (40 / 11 : ℝ) < 13 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (40 / 11 : ℝ) ^ 10 < (Real.exp (13 / 10)) ^ 10 := by
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (13 / 10 : ℝ) = ((13 : ℕ) : ℝ) by norm_num,
        show Real.exp ((13 : ℕ) : ℝ) = (Real.exp 1) ^ 13 by simp [← Real.exp_nat_mul]]
    exact (by norm_num : (40 / 11 : ℝ) ^ 10 < (2.718 : ℝ) ^ 13).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  by_contra! hle
  exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le hle 10) hpow

private lemma log_40_11_gt : (6 / 5 : ℝ) < Real.log (40 / 11 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (6 / 5)) ^ 10 < (40 / 11 : ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (6 / 5 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        show Real.exp ((12 : ℕ) : ℝ) = (Real.exp 1) ^ 12 by simp [← Real.exp_nat_mul]]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num : (2.719 : ℝ) ^ 12 < (40 / 11 : ℝ) ^ 10)
  by_contra! hle
  exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hle 10) hpow

private lemma exp_neg_2904_lt : Real.exp (-(2904 / 1000 : ℝ)) < 1 / 18 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (18 : ℝ) ^ 10 < (Real.exp (2904 / 1000)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    have hge : (29 : ℝ) ≤ ((10 : ℕ) : ℝ) * (2904 / 1000 : ℝ) := by norm_num
    have h29 : Real.exp ((29 : ℕ) : ℝ) = (Real.exp 1) ^ 29 := by
      simp [← Real.exp_nat_mul]
    have hlt : (18 : ℝ) ^ 10 < (Real.exp 1) ^ 29 :=
      (by norm_num : (18 : ℝ) ^ 10 < (2.718 : ℝ) ^ 29).trans
        (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
    exact hlt.trans_le (by rw [← h29]; exact Real.exp_le_exp.mpr (by exact_mod_cast hge))
  have he : (18 : ℝ) < Real.exp (2904 / 1000) := by
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le hle 10) hpow
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma exp_neg_5512_lt : Real.exp (-(5512 / 1000 : ℝ)) < 1 / 240 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (240 : ℝ) ^ 2 < (Real.exp (5512 / 1000)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hge : (11 : ℝ) ≤ ((2 : ℕ) : ℝ) * (5512 / 1000 : ℝ) := by norm_num
    have h11 : Real.exp ((11 : ℕ) : ℝ) = (Real.exp 1) ^ 11 := by
      simp [← Real.exp_nat_mul]
    have hlt : (240 : ℝ) ^ 2 < (Real.exp 1) ^ 11 :=
      (by norm_num : (240 : ℝ) ^ 2 < (2.718 : ℝ) ^ 11).trans
        (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
    exact hlt.trans_le (by rw [← h11]; exact Real.exp_le_exp.mpr (by exact_mod_cast hge))
  have he : (240 : ℝ) < Real.exp (5512 / 1000) := by
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le hle 2) hpow
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

-- Pointwise kernel bound for affine-shift Beta tail substitution.
private lemma tail_affine_shift_pt (i : ℕ) {c d a lp lam pk u : ℝ}
    (hc : 1 ≤ c) (hd : 1 < d) (hlp : 0 < lp) (ha : lp < a) (ha1 : a < 1)
    (hlam_lo : lp / a ≤ lam) (hlam_hi : lam < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - a)
    (hpk_u : (a + u) ^ i * Real.exp (-((d - 1) * (1 - lam) * u)) ≤ pk) :
    (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1)) ≤
    pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
      (u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) := by
  let K := (d - 1) * (1 - lam)
  have ha_pos : 0 < a := hlp.trans ha
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos hlp ha_pos) hlam_lo
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_hi
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
  have h1mlp_pos : 0 < 1 - lp := by linarith
  have hsu_pos : 0 < lp + lam * u := by linarith [mul_nonneg hlam_pos.le hu0]
  have h1ms_pos : 0 < 1 - lp - lam * u := by
    have : lam * u ≤ lam * (1 - a) := mul_le_mul_of_nonneg_left hu1 hlam_pos.le
    nlinarith
  have hrat_nn : 0 ≤ (a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg ha_pos.le hlp.le) _)
      (Real.rpow_nonneg (div_nonneg h1ma_pos.le h1mlp_pos.le) _)
  have hratio_c : (a + u) ^ (c - 1) ≤ (a / lp) ^ (c - 1) * (lp + lam * u) ^ (c - 1) := by
    have hl : (a + u) / (lp + lam * u) ≤ a / lp := by
      rw [div_le_div_iff₀ hsu_pos hlp]
      have hle : lp ≤ lam * a := (div_le_iff₀ ha_pos).mp hlam_lo
      nlinarith [hu0, hle]
    have hp := Real.rpow_le_rpow (div_nonneg (by linarith [hu0]) hsu_pos.le) hl (show 0 ≤ c - 1 by linarith)
    rw [Real.div_rpow (by linarith [hu0]) hsu_pos.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hsu_pos _)] at hp
    exact hp
  have hratio_d : (1 - a - u) ^ (d - 1) ≤
      ((1 - a) / (1 - lp)) ^ (d - 1) * Real.exp (-(K * u)) * (1 - lp - lam * u) ^ (d - 1) := by
    have hl : (1 - a - u) / (1 - lp - lam * u) ≤ ((1 - a) / (1 - lp)) * Real.exp (-((1 - lam) * u)) := by
      have hlin : (1 - a - u) / (1 - lp - lam * u) ≤ ((1 - a) / (1 - lp)) * (1 - (1 - lam) * u) := by
        rw [div_le_iff₀ h1ms_pos]
        have hpos_coef : 0 ≤ (1 - lp) * a - lam * (1 - a) * lp := by
          have h1 : lam * ((1 - a) * lp) ≤ 1 * ((1 - a) * lp) :=
            mul_le_mul_of_nonneg_right hlam_hi.le (mul_nonneg h1ma_pos.le hlp.le)
          linarith only [h1, ha]
        have hterm : 0 ≤ u * ((1 - lp) * a - lam * (1 - a) * lp + (1 - a) * lam * (1 - lam) * u) :=
          mul_nonneg hu0 (add_nonneg hpos_coef (mul_nonneg (mul_nonneg (mul_nonneg h1ma_pos.le hlam_pos.le) h1mlam.le) hu0))
        have hmul : (1 - a - u) * (1 - lp) ≤ (1 - a) * (1 - (1 - lam) * u) * (1 - lp - lam * u) := by
          have hid : (1 - a) * (1 - (1 - lam) * u) * (1 - lp - lam * u) - (1 - a - u) * (1 - lp) =
              u * ((1 - lp) * a - lam * (1 - a) * lp + (1 - a) * lam * (1 - lam) * u) := by ring
          linarith only [hid, hterm]
        have hdiv := div_le_div_of_nonneg_right hmul h1mlp_pos.le
        have hlhs : (1 - a - u) * (1 - lp) / (1 - lp) = 1 - a - u := mul_div_cancel_right₀ _ h1mlp_pos.ne'
        have hrhs : (1 - a) * (1 - (1 - lam) * u) * (1 - lp - lam * u) / (1 - lp) =
            (1 - a) / (1 - lp) * (1 - (1 - lam) * u) * (1 - lp - lam * u) := by ring
        linarith only [hdiv, hlhs, hrhs]
      exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-((1 - lam) * u))])
        (div_nonneg h1ma_pos.le h1mlp_pos.le))
    have h1mau_nn : 0 ≤ 1 - a - u := by linarith [hu1]
    have hp := Real.rpow_le_rpow (div_nonneg h1mau_nn h1ms_pos.le) hl (show 0 ≤ d - 1 by linarith)
    rw [Real.div_rpow h1mau_nn h1ms_pos.le,
        Real.mul_rpow (div_nonneg h1ma_pos.le h1mlp_pos.le) (Real.exp_pos _).le,
        ← Real.exp_mul, div_le_iff₀ (Real.rpow_pos_of_pos h1ms_pos _)] at hp
    have hexp_eq : -((1 - lam) * u) * (d - 1) = -(K * u) := by unfold K; ring
    rwa [hexp_eq] at hp
  have hbase_nn : 0 ≤ u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1)) :=
    mul_nonneg hu0 (mul_nonneg (Real.rpow_nonneg hsu_pos.le _) (Real.rpow_nonneg h1ms_pos.le _))
  calc (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1))
    _ ≤ (a + u) ^ i * u * (((a / lp) ^ (c - 1) * (lp + lam * u) ^ (c - 1)) *
          (((1 - a) / (1 - lp)) ^ (d - 1) * Real.exp (-(K * u)) * (1 - lp - lam * u) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hratio_c hratio_d (Real.rpow_nonneg (by linarith [hu1]) _)
            (mul_nonneg (Real.rpow_nonneg (div_nonneg ha_pos.le hlp.le) _) (Real.rpow_nonneg hsu_pos.le _)))
          (mul_nonneg (pow_nonneg (by linarith [hu0]) i) hu0)
    _ = ((a + u) ^ i * Real.exp (-(K * u))) *
          ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
          (u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) := by ring
    _ ≤ pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
          (u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpk_u hrat_nn) hbase_nn

-- Affine-shift Beta tail comparison: for 0 < lp < a < 1, lp/a ≤ lam < 1, c ≥ 1, d > 1,
-- substitute s = lp + lam * (t - a), avoiding any 1/γ^2 blowup and remaining uniform in w > 1.
private lemma tail_affine_shift (i : ℕ) (hi : i = 1 ∨ i = 2) {c d a lp lam : ℝ}
    (hc : 1 ≤ c) (hd : 1 < d) (hlp : 0 < lp) (ha : lp < a) (ha1 : a < 1)
    (hlam_lo : lp / a ≤ lam) (hlam_hi : lam < 1) :
    let K := (d - 1) * (1 - lam)
    let pk := if i = 1 then a + (10 / 27 : ℝ) / K
              else a ^ 2 + 2 * a * (10 / 27 : ℝ) / K + 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2
    (∫ t in (0 : ℝ)..1, t ^ i * max (t - a) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) ≤
    (1 / lam ^ 2) * pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
      ((∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))) := by
  dsimp only
  let K := (d - 1) * (1 - lam)
  let pk := if i = 1 then a + (10 / 27 : ℝ) / K
            else a ^ 2 + 2 * a * (10 / 27 : ℝ) / K + 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2
  have ha_pos : 0 < a := hlp.trans ha
  have hc_pos : 0 < c := by linarith
  have hd_pos : 0 < d := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos hlp ha_pos) hlam_lo
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_hi
  have hK_pos : 0 < K := mul_pos (by linarith) h1mlam
  have hBp : 0 < ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1) := beta_int_pos hc_pos hd_pos
  have hpk_nn : 0 ≤ pk := by
    rcases hi with rfl | rfl
    · have : pk = a + (10 / 27 : ℝ) / K := by simp [pk]
      rw [this]; exact add_nonneg ha_pos.le (div_nonneg (by norm_num) hK_pos.le)
    · have : pk = a ^ 2 + 2 * a * (10 / 27 : ℝ) / K + 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2 := by simp [pk]
      rw [this]
      exact add_nonneg (add_nonneg (sq_nonneg a)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) (by norm_num)) hK_pos.le))
        (div_nonneg (by norm_num) (sq_nonneg K))
  have hrat_nn : 0 ≤ (a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg ha_pos.le hlp.le) _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hBp.le
  have hnum_int := beta_tail_integrable i (L := a) hc_pos hd_pos
  have hsplit := integral_add_adjacent_intervals
    (hnum_int.mono_set (by rw [uIcc_of_le ha_pos.le, uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, hx.2.trans ha1.le⟩))
    (hnum_int.mono_set (by rw [uIcc_of_le ha1.le, uIcc_of_le (by norm_num)]; intro x hx; exact ⟨ha_pos.le.trans hx.1, hx.2⟩))
  have hzero : ∫ t in (0 : ℝ)..a, t ^ i * max (t - a) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1)) = 0 := by
    calc _ = ∫ t in (0 : ℝ)..a, (0 : ℝ) := by
          refine integral_congr fun t ht => ?_
          rw [uIcc_of_le ha_pos.le] at ht
          rw [max_eq_right (sub_nonpos.mpr ht.2), mul_zero, zero_mul]
      _ = 0 := integral_zero
  rw [← hsplit, hzero, zero_add]
  have hlhs_eq : ∫ t in a..1, t ^ i * max (t - a) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1)) =
      ∫ u in (0 : ℝ)..(1 - a), (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun t : ℝ => t ^ i * max (t - a) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) a
      (a := (0 : ℝ)) (b := 1 - a)
    rw [add_zero, show a + (1 - a) = (1 : ℝ) by ring] at hcomp
    rw [← hcomp]
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le (sub_nonneg.mpr ha1.le)] at hu
    rw [add_sub_cancel_left, max_eq_left hu.1, show 1 - (a + u) = 1 - a - u by ring]
  let s_hi := lp + lam * (1 - a)
  have hshi_lt1 : s_hi < 1 := by unfold s_hi; nlinarith
  have hU_int := beta_tail_integrable 0 (L := lp) hc_pos hd_pos
  have hrhs_sub_eq :
      ∫ s in lp..s_hi, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) =
      lam ^ 2 * ∫ u in (0 : ℝ)..(1 - a),
        u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1)) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun s : ℝ => s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1))) lp
      (a := (0 : ℝ)) (b := lam * (1 - a))
    rw [add_zero] at h1
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => (lp + x) ^ 0 * max (lp + x - lp) 0 * ((lp + x) ^ (c - 1) * (1 - (lp + x)) ^ (d - 1)))
      (a := (0 : ℝ)) (b := 1 - a) hlam_pos.ne'
    rw [mul_zero, smul_eq_mul] at h2
    rw [show s_hi = lp + lam * (1 - a) from rfl, ← h1]
    have h3 : ∫ x in (0 : ℝ)..(lam * (1 - a)),
        (lp + x) ^ 0 * max (lp + x - lp) 0 * ((lp + x) ^ (c - 1) * (1 - (lp + x)) ^ (d - 1)) =
        lam * ∫ u in (0 : ℝ)..(1 - a),
          (lp + lam * u) ^ 0 * max (lp + lam * u - lp) 0 *
            ((lp + lam * u) ^ (c - 1) * (1 - (lp + lam * u)) ^ (d - 1)) := by
      rw [h2, mul_inv_cancel_left₀ hlam_pos.ne']
    rw [h3, sq, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le (sub_nonneg.mpr ha1.le)] at hu
    rw [pow_zero, one_mul, add_sub_cancel_left,
        max_eq_left (mul_nonneg hlam_pos.le hu.1), show 1 - (lp + lam * u) = 1 - lp - lam * u by ring]
    ring
  have hext : ∫ s in lp..s_hi, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) ≤
      ∫ s in (0 : ℝ)..1, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) := by
    have hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) :=
      fun s hs => mul_nonneg (mul_nonneg (pow_nonneg hs.1 0) (le_max_right _ _))
        (mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
    have hlp_le_shi : lp ≤ s_hi := by unfold s_hi; linarith [mul_nonneg hlam_pos.le (sub_nonneg.mpr ha1.le)]
    have h0l : IntervalIntegrable (fun s : ℝ => s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1))) volume 0 lp :=
      hU_int.mono_set (by rw [uIcc_of_le hlp.le, uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have hls : IntervalIntegrable (fun s : ℝ => s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1))) volume lp s_hi :=
      hU_int.mono_set (by rw [uIcc_of_le hlp_le_shi, uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h0s : IntervalIntegrable (fun s : ℝ => s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1))) volume 0 s_hi :=
      hU_int.mono_set (by rw [uIcc_of_le (hlp.le.trans hlp_le_shi), uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have hs1 : IntervalIntegrable (fun s : ℝ => s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1))) volume s_hi 1 :=
      hU_int.mono_set (by rw [uIcc_of_le hshi_lt1.le, uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    have s1 := integral_add_adjacent_intervals h0l hls
    have s2 := integral_add_adjacent_intervals h0s hs1
    have i1 : 0 ≤ ∫ s in (0 : ℝ)..lp, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) :=
      integral_nonneg hlp.le fun s hs => hnn s ⟨hs.1, by linarith [hs.2]⟩
    have i3 : 0 ≤ ∫ s in s_hi..1, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) :=
      integral_nonneg hshi_lt1.le fun s hs => hnn s ⟨by linarith [hs.1], hs.2⟩
    linarith only [s1, s2, i1, i3]
  have hpt : ∀ u ∈ Icc (0 : ℝ) (1 - a),
      (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1)) ≤
      pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
        (u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) := by
    intro u hu
    have hpk_u : (a + u) ^ i * Real.exp (-(K * u)) ≤ pk := by
      rcases hi with rfl | rfl
      · have hpk1 : pk = a + (10 / 27 : ℝ) / K := by simp [pk]
        rw [hpk1, pow_one, add_mul]
        have h1 : a * Real.exp (-(K * u)) ≤ a :=
          mul_le_of_le_one_right ha_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
        linarith only [h1, x_mul_exp_neg_le hK_pos (x := u)]
      · have hpk2 : pk = a ^ 2 + 2 * a * (10 / 27 : ℝ) / K + 4 * (10 / 27 : ℝ) ^ 2 / K ^ 2 := by simp [pk]
        rw [hpk2]
        have h1 : a ^ 2 * Real.exp (-(K * u)) ≤ a ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg a) (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
        have h2 := mul_le_mul_of_nonneg_left (x_mul_exp_neg_le hK_pos (x := u)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_pos.le)
        have h3 := sq_mul_exp_neg_le hK_pos hu.1
        have hexp : (a + u) ^ 2 * Real.exp (-(K * u)) =
            a ^ 2 * Real.exp (-(K * u)) + 2 * a * (u * Real.exp (-(K * u))) + u ^ 2 * Real.exp (-(K * u)) := by ring
        have hmul_eq : 2 * a * ((10 / 27 : ℝ) / K) = 2 * a * (10 / 27 : ℝ) / K := by ring
        linarith only [h1, h2, h3, hexp, hmul_eq]
    exact tail_affine_shift_pt i hc hd hlp ha ha1 hlam_lo hlam_hi hu.1 hu.2 hpk_u
  have hc1_nn : 0 ≤ c - 1 := by linarith
  have hd1_nn : 0 ≤ d - 1 := by linarith
  have hli : IntervalIntegrable (fun u : ℝ =>
      (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1))) volume 0 (1 - a) := by
    have h1 : Continuous (fun u : ℝ => (a + u) ^ i * u) :=
      ((continuous_const.add continuous_id).pow i).mul continuous_id
    have h2 : Continuous (fun u : ℝ => (a + u) ^ (c - 1)) :=
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hc1_nn)
    have h3 : Continuous (fun u : ℝ => (1 - a - u) ^ (d - 1)) :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hd1_nn)
    exact (h1.mul (h2.mul h3)).intervalIntegrable _ _
  have hri : IntervalIntegrable (fun u : ℝ =>
      u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) volume 0 (1 - a) := by
    have h1 : Continuous (fun u : ℝ => lp + lam * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun u : ℝ => 1 - lp - lam * u) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun u : ℝ => (lp + lam * u) ^ (c - 1)) :=
      h1.rpow_const (fun _ => Or.inr hc1_nn)
    have hc3 : Continuous (fun u : ℝ => (1 - lp - lam * u) ^ (d - 1)) :=
      h2.rpow_const (fun _ => Or.inr hd1_nn)
    exact (continuous_id.mul (hc2.mul hc3)).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on (sub_nonneg.mpr ha1.le) hli
    (hri.const_mul (pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)))) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hlhs_eq]
  have h1lam2_nn : 0 ≤ (1 / lam ^ 2) * pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) :=
    mul_nonneg (mul_nonneg (div_nonneg zero_le_one (sq_nonneg lam)) hpk_nn) hrat_nn
  calc ∫ u in (0 : ℝ)..(1 - a), (a + u) ^ i * u * ((a + u) ^ (c - 1) * (1 - a - u) ^ (d - 1))
    _ ≤ pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
          ∫ u in (0 : ℝ)..(1 - a), u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1)) := hint
    _ = (1 / lam ^ 2) * pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
          ∫ s in lp..s_hi, s ^ 0 * max (s - lp) 0 * (s ^ (c - 1) * (1 - s) ^ (d - 1)) := by
          rw [hrhs_sub_eq]
          have hne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
          calc pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
                ∫ u in (0 : ℝ)..(1 - a), u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))
            _ = (1 / lam ^ 2 * lam ^ 2) * (pk * ((a / lp) ^ (c - 1) * ((1 - a) / (1 - lp)) ^ (d - 1)) *
                ∫ u in (0 : ℝ)..(1 - a), u * ((lp + lam * u) ^ (c - 1) * (1 - lp - lam * u) ^ (d - 1))) := by
                rw [one_div_mul_cancel hne, one_mul]
            _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hext h1lam2_nn

-- Helper: linear * exp(-r*(V-8)) bound for V ≥ 8.
private lemma affine_exp_bound_8 {A B r V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : B ≤ r * (A + B * 8)) (hV : 8 ≤ V) :
    (A + B * V) * Real.exp (-(r * (V - 8))) ≤ A + B * 8 := by
  have h1 : 1 + r * (V - 8) ≤ Real.exp (r * (V - 8)) := by
    linarith [Real.add_one_le_exp (r * (V - 8))]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h2 : A + B * V ≤ (A + B * 8) * (1 + r * (V - 8)) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A + B * 8 by linarith)
  linarith

-- Lemma 2 for C = 8: block test at h ≥ v with k = ceil(v), lp = 11/(40*w).
private lemma lemma2_large_h (n r : ℕ) (p a b c d : ℝ)
    (hp : 0 < p) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnp_le : (n : ℝ) * p ≤ 1 / 8)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a / (a + b) ≤ p) (hu_lt : a + b < (n : ℝ) / 7)
    (hpy : p ≤ c / (c + d)) (hy_le_lp : c / (c + d) ≤ 11 / (40 * (a + b + 1)))
    (htie : pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d = 0)
    (hV_ge : 8 * (a + b + 1) ≤ c + d) (hge : c + d ≤ ((r - 1 : ℕ) : ℝ)) :
    let w := a + b + 1
    let lp := 11 / (40 * w)
    let U := (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
    (r : ℝ) * U ≤ (57 * ((c + d) / w) + 113) / 224 := by
  dsimp only
  let u := a + b
  let v := c + d
  let w := u + 1
  let V := v / w
  let lp := 11 / (40 * w)
  let h := r - 1
  let U := (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
  have hu_pos : 0 < u := add_pos ha hb
  have hv_pos : 0 < v := add_pos hc hd
  have hw_pos : 0 < w := by unfold w; linarith only [hu_pos]
  have hw_gt1 : 1 < w := by unfold w; linarith only [hu_pos]
  have hV8 : 8 ≤ V := (le_div_iff₀ hw_pos).mpr hV_ge
  have hhr : (h : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
  have hxm_le : a / (a + (b + 1)) ≤ a / u :=
    div_le_div_of_nonneg_left ha.le hu_pos (by unfold u; linarith)
  have hpu : p * u ≤ 1 / 56 := by
    have := mul_le_mul_of_nonneg_left hu_lt.le hp.le
    nlinarith only [this, hnp_le]
  let k := Nat.ceil v
  have hvk : v ≤ (k : ℝ) := Nat.le_ceil v
  have hkv1 : (k : ℝ) < v + 1 := Nat.ceil_lt_add_one hv_pos.le
  have hkh : k ≤ h := Nat.ceil_le.mpr hge
  -- Use l = lp / 2 + p / 2 so E[Y_k | φ] ≥ (y + φ)/2 ≥ (p + φ)/2 gives (Y_k - l)_+ ≥ (1/2)*(φ - lp)_+.
  let l := lp / 2 + p / 2
  have hadm : a / (a + (b + 1)) + (h : ℝ) * (a / (a + (b + 1))) *
      ((a + 1) / (a + 1 + (b + 1))) ≤ l := by
    have hw_xm : w * (a / (a + (b + 1))) = a := by unfold w u; field_simp; ring
    have hxm_p : a / (a + (b + 1)) ≤ p := hxm_le.trans hx
    suffices hrem : a / (a + (b + 1)) / 2 + (h : ℝ) * (a / (a + (b + 1))) *
        ((a + 1) / (a + 1 + (b + 1))) ≤ lp / 2 by
      unfold l; linarith
    have hw_rhs : w * (lp / 2) = 11 / 80 := by unfold lp; field_simp; ring
    have hmul : w * (a / (a + (b + 1)) / 2 + (h : ℝ) * (a / (a + (b + 1))) *
        ((a + 1) / (a + 1 + (b + 1)))) ≤ 11 / 80 := by
      have hau : a ≤ p * u := (div_le_iff₀ hu_pos).mp hx
      have hterm1 : a / 2 ≤ 1 / 112 := by linarith only [hau, hpu]
      have hterm2 : (h : ℝ) * a * ((a + 1) / (a + 1 + (b + 1))) ≤ 57 / 448 := by
        have h1 : (h : ℝ) * (a / u) ≤ 1 / 8 := by
          have hhn : (h : ℝ) ≤ n := by
            have : (r : ℝ) ≤ n := by exact_mod_cast hrn
            linarith only [hhr, this]
          exact (mul_le_mul hhn hx (by positivity) (Nat.cast_nonneg _)).trans hnp_le
        have h2 : u * ((a + 1) / (a + 1 + (b + 1))) ≤ 57 / 56 := by
          rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring,
              mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [hau, hpu, hu_pos]
        have heq : (h : ℝ) * a * ((a + 1) / (a + 1 + (b + 1))) =
            ((h : ℝ) * (a / u)) * (u * ((a + 1) / (a + 1 + (b + 1)))) := by field_simp
        rw [heq]
        exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
      calc w * (a / (a + (b + 1)) / 2 + (h : ℝ) * (a / (a + (b + 1))) *
              ((a + 1) / (a + 1 + (b + 1))))
        _ = (w * (a / (a + (b + 1)))) / 2 +
              (h : ℝ) * (w * (a / (a + (b + 1)))) * ((a + 1) / (a + 1 + (b + 1))) := by ring
        _ = a / 2 + (h : ℝ) * a * ((a + 1) / (a + 1 + (b + 1))) := by rw [hw_xm]
        _ ≤ 1 / 112 + 57 / 448 := add_le_add hterm1 hterm2
        _ ≤ 11 / 80 := by norm_num
    exact le_of_mul_le_mul_left (by rwa [hw_rhs]) hw_pos
  have hbt := block_test_ineq h k a (b + 1) c d l ha (by positivity) hc hd hkh hadm
  rw [htie, neg_zero, max_self] at hbt
  have hbg := blockExp_ge_tail k c d l hc hd
  -- Show (c + k*t)/(v + k) ≥ (p + t)/2 whenever t ≥ lp (since y ≥ p and k ≥ v).
  have hjensen : (1 / 2) * U ≤ (∫ t in (0 : ℝ)..1,
      max ((c + (k : ℝ) * t) / (c + d + k) - l) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1)) := by
    have hBp := beta_int_pos hc hd
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hBp.le
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on (by norm_num) ((beta_tail_integrable 0 (L := lp) hc hd).const_mul _)
      ((beta_int_integrable hc hd).continuousOn_mul (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ =>
        max ((c + (k : ℝ) * t) / (c + d + k) - l) 0))) ?_
    intro t ht
    have hmax_ge : (1 / 2) * (t ^ 0 * max (t - lp) 0) ≤
        max ((c + (k : ℝ) * t) / (c + d + k) - l) 0 := by
      rw [pow_zero, one_mul, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
      rcases le_or_gt t lp with htl | htl
      · exact (max_eq_right (by linarith only [htl] : (1 / 2 : ℝ) * (t - lp) ≤ 0)).trans_le (le_max_right _ _)
      · refine max_le_max_right 0 ?_
        have hpt : p ≤ t := hpy.trans (hy_le_lp.trans htl.le)
        have hmean_ge : (p + t) / 2 ≤ (c + (k : ℝ) * t) / (c + d + k) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hcp : p * v ≤ c := (le_div_iff₀ hv_pos).mp hpy
          have hkv : v * (t - p) ≤ (k : ℝ) * (t - p) :=
            mul_le_mul_of_nonneg_right hvk (sub_nonneg.mpr hpt)
          have hvt : v = c + d := rfl
          linarith only [hcp, hkv, hvt]
        unfold l; linarith only [hmean_ge]
    have hw_nn : 0 ≤ t ^ (c - 1) * (1 - t) ^ (d - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    have hm := mul_le_mul_of_nonneg_right hmax_ge hw_nn
    linarith only [hm]
  have hU_hi : U ≤ (57 * V + 113) / 28 * p := by
    have h1 : U ≤ 2 * (a / (a + (b + 1))) * (1 + (k : ℝ) * ((a + 1) / (a + 1 + (b + 1)))) := by
      linarith only [hbt, hbg, hjensen]
    have h2 : a / (a + (b + 1)) ≤ p := hxm_le.trans hx
    have h3 : (k : ℝ) * ((a + 1) / (a + 1 + (b + 1))) ≤ (V + 1) * (57 / 56) := by
      have hk_le : (k : ℝ) / w ≤ V + 1 := by
        unfold V; rw [div_le_iff₀ hw_pos]
        have hvw : (V + 1) * w = v + w := by unfold V; field_simp
        linarith only [hkv1, hw_gt1, hvw]
      have hz_le : (a + 1) / (a + 1 + (b + 1)) ≤ (57 / 56) / w := by
        rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring,
            div_le_div_iff₀ (by positivity) hw_pos]
        have hau : a ≤ p * u := (div_le_iff₀ hu_pos).mp hx
        have hw_eq : w = u + 1 := rfl
        rw [hw_eq]; nlinarith only [hau, hpu, hu_pos]
      have hm := mul_le_mul hk_le (mul_le_mul_of_nonneg_left hz_le hw_pos.le)
        (by positivity) (by linarith only [hV8])
      have hcancel : w * ((57 / 56) / w) = 57 / 56 := by field_simp
      rw [hcancel] at hm
      have hred : (k : ℝ) / w * (w * ((a + 1) / (a + 1 + (b + 1)))) =
          (k : ℝ) * ((a + 1) / (a + 1 + (b + 1))) := by field_simp
      rwa [hred] at hm
    have h4 : 2 * (a / (a + (b + 1))) * (1 + (k : ℝ) * ((a + 1) / (a + 1 + (b + 1)))) ≤
        2 * p * (1 + (V + 1) * (57 / 56)) :=
      mul_le_mul (by linarith only [h2]) (by linarith only [h3]) (by positivity) (by positivity)
    linarith only [h1, h4]
  have hrp : (r : ℝ) * p ≤ 1 / 8 := by
    have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    exact (mul_le_mul_of_nonneg_right hr_le hp.le).trans hnp_le
  calc (r : ℝ) * U ≤ (r : ℝ) * ((57 * V + 113) / 28 * p) :=
        mul_le_mul_of_nonneg_left hU_hi (Nat.cast_nonneg _)
    _ = ((r : ℝ) * p) * ((57 * V + 113) / 28) := by ring
    _ ≤ (1 / 8) * ((57 * V + 113) / 28) :=
        mul_le_mul_of_nonneg_right hrp (by linarith only [hV8])
    _ = (57 * V + 113) / 224 := by ring

private lemma lemma2_ratio_exp {c d w v V ak log_hi log_lo : ℝ}
    (hw_gt1 : 1 < w) (hV8 : 8 ≤ V) (hV_eq : V = v / w) (hv_eq : v = c + d)
    (hd_gt1 : 1 < d) (hc_le_V7 : c ≤ V / 7)
    (hak_lo : 11 / 40 < ak) (hak_hi : ak ≤ 1)
    (hlog_hi : Real.log (ak / (11 / 40)) < log_hi)
    (hlog_lo : log_lo < Real.log (ak / (11 / 40))) :
    let lp := 11 / (40 * w)
    (ak / w / lp) ^ (c - 1) * ((1 - ak / w) / (1 - lp)) ^ (d - 1) ≤
      Real.exp (V / 7 * log_hi - log_lo - (ak - 11 / 40) * V) := by
  dsimp only
  let lp := 11 / (40 * w)
  have hw_pos : 0 < w := by linarith only [hw_gt1]
  have hwne : w ≠ 0 := hw_pos.ne'
  have hak_pos : 0 < ak := by linarith only [hak_lo]
  have hlp_lt1 : lp < 1 := by unfold lp; rw [div_lt_one (by positivity)]; linarith only [hw_gt1]
  have hak_lt1 : ak / w < 1 := by rw [div_lt_one hw_pos]; linarith only [hak_hi, hw_gt1]
  have ha_eq : ak / w / lp = ak / (11 / 40) := by unfold lp; field_simp
  have hc_hi : c - 1 ≤ V / 7 - 1 := by linarith only [hc_le_V7]
  have hlog_nn : 0 ≤ Real.log (ak / (11 / 40)) :=
    Real.log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 11 / 40)).mpr hak_lo.le)
  have ht1 : (ak / w / lp) ^ (c - 1) ≤ Real.exp (V / 7 * log_hi - log_lo) := by
    rw [ha_eq, Real.rpow_def_of_pos (div_pos hak_pos (by norm_num))]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hc_hi hlog_nn
    have hV7 : 0 ≤ V / 7 := by linarith only [hV8]
    nlinarith only [hmul, hlog_hi, hlog_lo, hV7]
  have ht2 : ((1 - ak / w) / (1 - lp)) ^ (d - 1) ≤ Real.exp (-(ak - 11 / 40) * V) := by
    have hstep1 : (1 - ak / w) / (1 - lp) ≤ Real.exp (-((ak - 11 / 40) / (w - 11 / 40))) := by
      have heq : (1 - ak / w) / (1 - lp) = 1 - (ak - 11 / 40) / (w - 11 / 40) := by
        have hdwne : w - 11 / 40 ≠ 0 := by linarith only [hw_gt1]
        have h1 : 1 - ak / w = (w - ak) / w := by rw [one_sub_div hwne]
        have h2 : 1 - lp = (w - 11 / 40) / w := by
          unfold lp
          rw [show (11 : ℝ) / (40 * w) = (11 / 40) / w by ring, one_sub_div hwne]
        rw [h1, h2, div_div_div_cancel_right₀ hwne, eq_sub_iff_add_eq, ← add_div,
            show w - ak + (ak - 11 / 40) = w - 11 / 40 by ring, div_self hdwne]
      rw [heq]; linarith [Real.add_one_le_exp (-((ak - 11 / 40) / (w - 11 / 40)))]
    have hpow := Real.rpow_le_rpow
      (div_nonneg (sub_nonneg.mpr hak_lt1.le) (sub_nonneg.mpr hlp_lt1.le))
      hstep1 (show 0 ≤ d - 1 by linarith only [hd_gt1])
    rw [← Real.exp_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hdw : V ≤ (d - 1) / (w - 11 / 40) := by
      have hdw_pos : 0 < w - 11 / 40 := by linarith only [hw_gt1]
      rw [le_div_iff₀ hdw_pos]
      have hvw : V * w = v := by rw [hV_eq]; exact div_mul_cancel₀ v hwne
      linarith only [hc_le_V7, hvw, hv_eq, hV8]
    have hmul := mul_le_mul_of_nonneg_left hdw (show 0 ≤ ak - 11 / 40 by linarith only [hak_lo])
    have heq : -((ak - 11 / 40) / (w - 11 / 40)) * (d - 1) =
        -((ak - 11 / 40) * ((d - 1) / (w - 11 / 40))) := by ring
    linarith only [hmul, heq]
  have h2_nn : 0 ≤ ((1 - ak / w) / (1 - lp)) ^ (d - 1) :=
    Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hak_lt1.le) (sub_nonneg.mpr hlp_lt1.le)) _
  calc (ak / w / lp) ^ (c - 1) * ((1 - ak / w) / (1 - lp)) ^ (d - 1)
    _ ≤ Real.exp (V / 7 * log_hi - log_lo) * Real.exp (-(ak - 11 / 40) * V) :=
        mul_le_mul ht1 ht2 h2_nn (Real.exp_pos _).le
    _ = Real.exp (V / 7 * log_hi - log_lo - (ak - 11 / 40) * V) := by
        rw [← Real.exp_add, show V / 7 * log_hi - log_lo + -(ak - 11 / 40) * V =
          V / 7 * log_hi - log_lo - (ak - 11 / 40) * V by ring]

private lemma lemma2_D_bounds {c d w v V : ℝ}
    (hw_gt1 : 1 < w) (hV8 : 8 ≤ V) (hV_eq : V = v / w) (hv_eq : v = c + d)
    (hc1 : 1 ≤ c) (hd_gt1 : 1 < d) (hc_le_V7 : c ≤ V / 7)
    (hK_ge : 123 / 140 ≤ (d - 1) * (1 - (17 / 20 : ℝ)) / w) :
    let L := 2 / (3 * w)
    let L1 := 1 / w
    let lp := 11 / (40 * w)
    let U := (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
    let D := fun (i : ℕ) (th : ℝ) =>
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - th) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
    (w * D 1 L ≤ (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) *
        Real.exp (-(263 / 1000 * (V - 8))) * Real.exp (-(2904 / 1000)) * U) ∧
    (w * D 1 L1 ≤ (400 / 289) * (1 + (10 / 27) * (140 / 123)) *
        Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000)) * U) ∧
    (w ^ 2 * D 2 L1 ≤ (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
        Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000)) * U) := by
  dsimp only
  let L := 2 / (3 * w)
  let L1 := 1 / w
  let lp := 11 / (40 * w)
  let lam := (17 / 20 : ℝ)
  let U := (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
  let D := fun (i : ℕ) (th : ℝ) =>
    (∫ t in (0 : ℝ)..1, t ^ i * max (t - th) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
  have hw_pos : 0 < w := by linarith only [hw_gt1]
  have hc_pos : 0 < c := by linarith only [hc1]
  have hd_pos : 0 < d := by linarith only [hd_gt1]
  have hU_nn : 0 ≤ U := tail_nonneg 0 hc_pos hd_pos
  have hlp_pos : 0 < lp := div_pos (by norm_num : (0 : ℝ) < 11) (mul_pos (by norm_num : (0 : ℝ) < 40) hw_pos)
  have hlp_lt1 : lp < 1 := by unfold lp; rw [div_lt_one (by positivity)]; linarith only [hw_gt1]
  have hL_lt1 : L < 1 := by unfold L; rw [div_lt_one (by positivity)]; linarith only [hw_gt1]
  have hL1_lt1 : L1 < 1 := by unfold L1; rw [div_lt_one hw_pos]; exact hw_gt1
  have hlam_lt1 : lam < 1 := by unfold lam; norm_num
  have h1lam2 : (1 / lam ^ 2 : ℝ) = 400 / 289 := by unfold lam; norm_num
  have hK_mul : (123 / 140 : ℝ) * w ≤ (d - 1) * (1 - lam) := by
    have := mul_le_mul_of_nonneg_right hK_ge hw_pos.le
    rwa [div_mul_cancel₀ _ hw_pos.ne'] at this
  have hK_pos : 0 < (d - 1) * (1 - lam) := lt_of_lt_of_le (by linarith only [hw_gt1]) hK_mul
  have hK_inv : w / ((d - 1) * (1 - lam)) ≤ 140 / 123 := by
    rw [div_le_iff₀ hK_pos]; linarith only [hK_mul]
  have hD1L : w * D 1 L ≤ (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) *
      Real.exp (-(263 / 1000 * (V - 8))) * Real.exp (-(2904 / 1000)) * U := by
    have hts := tail_affine_shift 1 (Or.inl rfl) (c := c) (d := d) (a := L) (lp := lp) (lam := lam)
      hc1 hd_gt1 hlp_pos
      (by unfold lp L; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hw_pos])
      hL_lt1
      (by unfold lp L lam; rw [show 11 / (40 * w) / (2 / (3 * w)) = 33 / 80 by field_simp; ring]; norm_num)
      hlam_lt1
    dsimp only at hts
    have hlog := lemma2_ratio_exp hw_gt1 hV8 hV_eq hv_eq hd_gt1 hc_le_V7 (ak := 2 / 3) (log_hi := 9 / 10) (log_lo := 4 / 5)
      (by norm_num) (by norm_num)
      (by rw [show (2 / 3 : ℝ) / (11 / 40) = 80 / 33 by norm_num]; exact log_80_33_lt)
      (by rw [show (2 / 3 : ℝ) / (11 / 40) = 80 / 33 by norm_num]; exact log_80_33_gt)
    have hL_eq : (2 / 3 : ℝ) / w = L := by unfold L; field_simp
    rw [hL_eq] at hlog
    have hpk : w * (L + (10 / 27 : ℝ) / ((d - 1) * (1 - lam))) ≤ 2 / 3 + (10 / 27) * (140 / 123) := by
      have h1 : w * L = 2 / 3 := by unfold L; field_simp
      have h2 : w * ((10 / 27 : ℝ) / ((d - 1) * (1 - lam))) = (10 / 27) * (w / ((d - 1) * (1 - lam))) := by ring
      rw [mul_add, h1, h2]; linarith only [hK_inv]
    have hexp_le : Real.exp (V / 7 * (9 / 10) - 4 / 5 - (2 / 3 - 11 / 40) * V) ≤
        Real.exp (-(263 / 1000 * (V - 8))) * Real.exp (-(2904 / 1000)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith only [hV8]
    have hm := mul_le_mul_of_nonneg_left hts hw_pos.le
    rw [h1lam2] at hm
    have hrew : w * ((400 / 289) * (if (1 : ℕ) = 1 then L + (10 / 27 : ℝ) / ((d - 1) * (1 - lam))
          else L ^ 2 + 2 * L * (10 / 27 : ℝ) / ((d - 1) * (1 - lam)) + 4 * (10 / 27 : ℝ) ^ 2 / ((d - 1) * (1 - lam)) ^ 2) *
          ((L / lp) ^ (c - 1) * ((1 - L) / (1 - lp)) ^ (d - 1)) * U) =
        (400 / 289) * (w * (L + (10 / 27) / ((d - 1) * (1 - lam)))) *
          ((L / lp) ^ (c - 1) * ((1 - L) / (1 - lp)) ^ (d - 1)) * U := by simp only [ite_true]; ring
    have hrat_nn : 0 ≤ (L / lp) ^ (c - 1) * ((1 - L) / (1 - lp)) ^ (d - 1) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hw_pos.le)) hlp_pos.le) _)
        (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hL_lt1.le) (sub_nonneg.mpr hlp_lt1.le)) _)
    calc w * D 1 L ≤ (400 / 289) * (w * (L + (10 / 27) / ((d - 1) * (1 - lam)))) *
          ((L / lp) ^ (c - 1) * ((1 - L) / (1 - lp)) ^ (d - 1)) * U := hrew ▸ hm
      _ ≤ (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) *
          (Real.exp (-(263 / 1000 * (V - 8))) * Real.exp (-(2904 / 1000))) * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hpk (by norm_num)) (hlog.trans hexp_le) hrat_nn (by norm_num)) hU_nn
      _ = _ := by ring
  have hlog1 := lemma2_ratio_exp hw_gt1 hV8 hV_eq hv_eq hd_gt1 hc_le_V7 (ak := 1) (log_hi := 13 / 10) (log_lo := 6 / 5)
    (by norm_num) (by norm_num)
    (by rw [show (1 : ℝ) / (11 / 40) = 40 / 11 by norm_num]; exact log_40_11_lt)
    (by rw [show (1 : ℝ) / (11 / 40) = 40 / 11 by norm_num]; exact log_40_11_gt)
  have hexp_le1 : Real.exp (V / 7 * (13 / 10) - 6 / 5 - (1 - 11 / 40) * V) ≤
      Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith only [hV8]
  have hrat_nn1 : 0 ≤ (L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (div_nonneg zero_le_one hw_pos.le) hlp_pos.le) _)
      (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hL1_lt1.le) (sub_nonneg.mpr hlp_lt1.le)) _)
  have hD1_1 : w * D 1 L1 ≤ (400 / 289) * (1 + (10 / 27) * (140 / 123)) *
      Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000)) * U := by
    have hts := tail_affine_shift 1 (Or.inl rfl) (c := c) (d := d) (a := L1) (lp := lp) (lam := lam)
      hc1 hd_gt1 hlp_pos
      (by unfold lp L1; rw [div_lt_div_iff₀ (by positivity) hw_pos]; linarith only [hw_pos])
      hL1_lt1
      (by unfold lp L1 lam; rw [show 11 / (40 * w) / (1 / w) = 11 / 40 by field_simp]; norm_num)
      hlam_lt1
    dsimp only at hts
    have hpk : w * (L1 + (10 / 27 : ℝ) / ((d - 1) * (1 - lam))) ≤ 1 + (10 / 27) * (140 / 123) := by
      have h1 : w * L1 = 1 := by unfold L1; field_simp
      have h2 : w * ((10 / 27 : ℝ) / ((d - 1) * (1 - lam))) = (10 / 27) * (w / ((d - 1) * (1 - lam))) := by ring
      rw [mul_add, h1, h2]; linarith only [hK_inv]
    have hm := mul_le_mul_of_nonneg_left hts hw_pos.le
    rw [h1lam2] at hm
    have hrew : w * ((400 / 289) * (if (1 : ℕ) = 1 then L1 + (10 / 27 : ℝ) / ((d - 1) * (1 - lam))
          else L1 ^ 2 + 2 * L1 * (10 / 27 : ℝ) / ((d - 1) * (1 - lam)) + 4 * (10 / 27 : ℝ) ^ 2 / ((d - 1) * (1 - lam)) ^ 2) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U) =
        (400 / 289) * (w * (L1 + (10 / 27) / ((d - 1) * (1 - lam)))) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U := by simp only [ite_true]; ring
    calc w * D 1 L1 ≤ (400 / 289) * (w * (L1 + (10 / 27) / ((d - 1) * (1 - lam)))) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U := hrew ▸ hm
      _ ≤ (400 / 289) * (1 + (10 / 27) * (140 / 123)) *
          (Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000))) * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hpk (by norm_num)) (hlog1.trans hexp_le1) hrat_nn1 (by norm_num)) hU_nn
      _ = _ := by ring
  have hD2_1 : w ^ 2 * D 2 L1 ≤ (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
      Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000)) * U := by
    have hts := tail_affine_shift 2 (Or.inr rfl) (c := c) (d := d) (a := L1) (lp := lp) (lam := lam)
      hc1 hd_gt1 hlp_pos
      (by unfold lp L1; rw [div_lt_div_iff₀ (by positivity) hw_pos]; linarith only [hw_pos])
      hL1_lt1
      (by unfold lp L1 lam; rw [show 11 / (40 * w) / (1 / w) = 11 / 40 by field_simp]; norm_num)
      hlam_lt1
    dsimp only at hts
    have hpk : w ^ 2 * (L1 ^ 2 + 2 * L1 * (10 / 27 : ℝ) / ((d - 1) * (1 - lam)) +
        4 * (10 / 27 : ℝ) ^ 2 / ((d - 1) * (1 - lam)) ^ 2) ≤
        1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2 := by
      have h1 : w ^ 2 * L1 ^ 2 = 1 := by unfold L1; field_simp
      have h2 : w ^ 2 * (2 * L1 * (10 / 27 : ℝ) / ((d - 1) * (1 - lam))) =
          2 * (10 / 27) * (w / ((d - 1) * (1 - lam))) := by unfold L1; field_simp
      have h3 : w ^ 2 * (4 * (10 / 27 : ℝ) ^ 2 / ((d - 1) * (1 - lam)) ^ 2) =
          4 * (10 / 27) ^ 2 * (w / ((d - 1) * (1 - lam))) ^ 2 := by field_simp
      have hsq : (w / ((d - 1) * (1 - lam))) ^ 2 ≤ (140 / 123 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hw_pos.le hK_pos.le) hK_inv 2
      rw [mul_add, mul_add, h1, h2, h3]; linarith only [hK_inv, hsq]
    have hm := mul_le_mul_of_nonneg_left hts (sq_nonneg w)
    rw [h1lam2] at hm
    have hrew : w ^ 2 * ((400 / 289) * (if (2 : ℕ) = 1 then L1 + (10 / 27 : ℝ) / ((d - 1) * (1 - lam))
          else L1 ^ 2 + 2 * L1 * (10 / 27 : ℝ) / ((d - 1) * (1 - lam)) + 4 * (10 / 27 : ℝ) ^ 2 / ((d - 1) * (1 - lam)) ^ 2) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U) =
        (400 / 289) * (w ^ 2 * (L1 ^ 2 + 2 * L1 * (10 / 27) / ((d - 1) * (1 - lam)) +
          4 * (10 / 27) ^ 2 / ((d - 1) * (1 - lam)) ^ 2)) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U := by
      rw [if_neg (by norm_num : (2 : ℕ) ≠ 1)]; ring
    calc w ^ 2 * D 2 L1 ≤ (400 / 289) * (w ^ 2 * (L1 ^ 2 + 2 * L1 * (10 / 27) / ((d - 1) * (1 - lam)) +
          4 * (10 / 27) ^ 2 / ((d - 1) * (1 - lam)) ^ 2)) *
          ((L1 / lp) ^ (c - 1) * ((1 - L1) / (1 - lp)) ^ (d - 1)) * U := hrew ▸ hm
      _ ≤ (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
          (Real.exp (-(539 / 1000 * (V - 8))) * Real.exp (-(5512 / 1000))) * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hpk (by norm_num)) (hlog1.trans hexp_le1) hrat_nn1 (by norm_num)) hU_nn
      _ = _ := by ring
  exact ⟨hD1L, hD1_1, hD2_1⟩

private lemma lemma2_step1 (n r : ℕ) (p a b c d : ℝ)
    (hp : 0 < p) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnp : 8 * (n : ℝ) * p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a / (a + b) ≤ p) (hur : a + b + (r : ℝ) ≤ 8 * (n : ℝ) / 7)
    (hmass_lt : c + d < a + b + (r : ℝ) - 1)
    (hcb : p * (c + d) + 1 - p * ((n : ℝ) - r) ≤ c)
    (htie : pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d = 0) :
    let u := a + b
    let v := c + d
    let w := u + 1
    let V := v / w
    p ≤ c / v ∧ c / v * w ≤ 1 / 7 ∧ c / v ≤ 11 / (40 * w) ∧ c / v ≤ 2 / (3 * w) ∧
    8 * w ≤ v ∧ 8 ≤ V ∧ u < (n : ℝ) / 7 ∧ c ≤ V / 7 ∧ 1 < d ∧
    123 / 140 ≤ (d - 1) * (1 - (17 / 20 : ℝ)) / w := by
  dsimp only
  let u := a + b
  let v := c + d
  let w := u + 1
  let V := v / w
  let lp := 11 / (40 * w)
  let h := r - 1
  have hu_pos : 0 < u := add_pos ha hb
  have hv_pos : 0 < v := add_pos hc hd
  have hw_pos : 0 < w := by unfold w; linarith
  have hw_gt1 : 1 < w := by unfold w; linarith
  have hhr : (h : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
  have hnp_le : (n : ℝ) * p ≤ 1 / 8 := by linarith
  have hpy : p ≤ c / v := by
    rw [le_div_iff₀ hv_pos]
    have : p * ((n : ℝ) - r) ≤ 1 / 8 := by
      have : (n : ℝ) - r ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith only [this, hp, hnp_le]
    linarith only [hcb, this]
  have hl1 : a / u ≤ (a + 1) / (a + 1 + (b + 1) + h) := by
    rw [div_le_div_iff₀ hu_pos (by positivity)]
    have h1 : (h : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have : (1 : ℝ) ≤ n := by exact_mod_cast (hr1.trans hrn)
      linarith
    have h2 : a / u * ((h : ℝ) + 2) ≤ 1 := by
      have := mul_le_mul hx h1 (by positivity) hp.le
      nlinarith
    have h3 : a * ((h : ℝ) + 2) ≤ u := by
      rwa [div_mul_eq_mul_div, div_le_one hu_pos] at h2
    linarith
  have hl2 : a / u ≤ c / (c + d + h) := by
    have hcp : p * (v + (h : ℝ)) ≤ c := by
      have hhn : (h : ℝ) ≤ n := by
        have : (r : ℝ) ≤ n := by exact_mod_cast hrn
        linarith only [hhr, this]
      have hph : p * (h : ℝ) ≤ 1 / 8 := by nlinarith only [hhn, hp, hnp_le]
      have hnr : p * ((n : ℝ) - r) ≤ 1 / 8 := by
        have : (n : ℝ) - r ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) r]
        nlinarith only [this, hp, hnp_le]
      linarith only [hcb, hph, hnr]
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hx (show 0 ≤ v + (h : ℝ) by positivity)
    linarith
  have hfi := free_info_floor h a (b + 1) c d (a / u) ha (by positivity) hc hd hl1 hl2
  rw [htie] at hfi
  have hzx : (a + 1) / (a + 1 + (b + 1)) - a / u ≤ 1 / (u + 2) := by
    rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring,
        div_sub_div _ _ (by positivity) hu_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hzx_nn : 0 ≤ (a + 1) / (a + 1 + (b + 1)) - a / u := by
    rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring, sub_nonneg, div_le_div_iff₀ hu_pos (by positivity)]
    have : 2 * a ≤ u := by
      have : a / u ≤ 1 / 8 := hx.trans (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (hr1.trans hrn)
        nlinarith)
      rw [div_le_iff₀ hu_pos] at this; linarith
    linarith
  have hxm_le : a / (a + (b + 1)) ≤ a / u :=
    div_le_div_of_nonneg_left ha.le hu_pos (by unfold u; linarith)
  have hy_bound : c / v ≤ a / u + (h : ℝ) * (a / u) / (u + 2) := by
    have hmul : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1)) - a / u) ≤
        (h : ℝ) * (a / u) * (1 / (u + 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hxm_le (Nat.cast_nonneg _)) hzx hzx_nn (by positivity)
    have heq_mul : (h : ℝ) * (a / u) * (1 / (u + 2)) = (h : ℝ) * (a / u) / (u + 2) := by ring
    linarith only [hfi, hmul, hxm_le, heq_mul]
  have hyw_7 : c / v * w ≤ 1 / 7 := by
    have h1 : c / v ≤ a / u * ((u + (r : ℝ) + 1) / (u + 2)) := by
      have : a / u + (h : ℝ) * (a / u) / (u + 2) = a / u * ((u + (r : ℝ) + 1) / (u + 2)) := by
        rw [show (h : ℝ) = (r : ℝ) - 1 by linarith]; field_simp; ring
      linarith
    have h2 : w * ((u + (r : ℝ) + 1) / (u + 2)) ≤ u + (r : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      unfold w; nlinarith
    have h3 : c / v * w ≤ p * (u + (r : ℝ)) := calc
      c / v * w ≤ a / u * (w * ((u + (r : ℝ) + 1) / (u + 2))) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hw_pos.le]
      _ ≤ a / u * (u + (r : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ p * (u + (r : ℝ)) := mul_le_mul_of_nonneg_right hx (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hur hp.le
    nlinarith only [h3, h4, hnp_le]
  have hy_le_lp : c / v ≤ lp := by
    unfold lp; rw [le_div_iff₀ (by positivity)]; linarith only [hyw_7]
  have hy_le_L : c / v ≤ 2 / (3 * w) := hy_le_lp.trans (by
    unfold lp; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hw_pos])
  have hV_ge : 8 * w ≤ v := by
    have hlo : 7 / (8 * v) ≤ c / v - p := by
      have hp_nr : p * ((n : ℝ) - r) ≤ 1 / 8 := by
        have h1 : (n : ℝ) - r ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) r]
        nlinarith only [h1, hp, hnp_le]
      have hcp : p * v + 7 / 8 ≤ c := by linarith only [hcb, hp_nr]
      have hdiv := div_le_div_of_nonneg_right hcp hv_pos.le
      have heq : (p * v + 7 / 8) / v = 7 / (8 * v) + p := by field_simp; ring
      linarith only [hdiv, heq]
    have hhi : c / v - p ≤ 1 / (8 * (u + 2)) := by
      have h1 : (h : ℝ) * (a / u) ≤ 1 / 8 := by
        have hhn : (h : ℝ) ≤ n := by
          have : (r : ℝ) ≤ n := by exact_mod_cast hrn
          linarith only [hhr, this]
        exact (mul_le_mul hhn hx (by positivity) (Nat.cast_nonneg _)).trans hnp_le
      have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ u + 2 by positivity)
      have heq : (1 / 8 : ℝ) / (u + 2) = 1 / (8 * (u + 2)) := by field_simp
      linarith only [hy_bound, hx, h2, heq]
    have hcmp : 7 / (8 * v) ≤ 1 / (8 * (u + 2)) := hlo.trans hhi
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcmp
    have h7 : 7 * (u + 2) ≤ v := by linarith only [hcmp]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [Nat.cast_one] at hmass_lt; linarith only [h7, hmass_lt, hu_pos]
    · have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      have hlo2 : (1 - p * ((n : ℝ) - r)) / v ≤ c / v - p := by
        have hdiv := div_le_div_of_nonneg_right hcb hv_pos.le
        have heq : (p * v + 1 - p * ((n : ℝ) - r)) / v = (1 - p * ((n : ℝ) - r)) / v + p := by
          field_simp; ring
        linarith only [hdiv, heq]
      have hhi2 : c / v - p ≤ p * ((r : ℝ) - 1) / (u + 2) := by
        have h1 : (h : ℝ) * (a / u) ≤ p * ((r : ℝ) - 1) := by
          have hh_eq : (h : ℝ) = (r : ℝ) - 1 := by linarith
          rw [hh_eq]; nlinarith only [hx, hr1_pos]
        have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ u + 2 by positivity)
        linarith only [hy_bound, hx, h2]
      have hcmp2 := hlo2.trans hhi2
      rw [div_le_div_iff₀ hv_pos (by positivity)] at hcmp2
      have h8 : 8 * (p * ((r : ℝ) - 1)) ≤ 1 - p * ((n : ℝ) - r) := by
        have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
        nlinarith only [hnp, hr_le, hp]
      have : 8 * (u + 2) * (p * ((r : ℝ) - 1)) ≤ v * (p * ((r : ℝ) - 1)) := by
        nlinarith only [hcmp2, h8, hu_pos]
      have hle := le_of_mul_le_mul_right this (mul_pos hp hr1_pos)
      unfold w; linarith only [hle]
  have hV8 : 8 ≤ V := (le_div_iff₀ hw_pos).mpr hV_ge
  have hu_lt : u < (n : ℝ) / 7 := by
    have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith only [hV_ge, hmass_lt, hr_le]
  have hc_le_V7 : c ≤ V / 7 := by
    have h1 : c ≤ v / (7 * w) := by
      have := (div_le_iff₀ hv_pos).mp (show c / v ≤ 1 / (7 * w) by
        rw [le_div_iff₀ (by positivity)]; linarith only [hyw_7])
      linarith [show 1 / (7 * w) * v = v / (7 * w) by ring]
    have h2 : V / 7 = v / (7 * w) := by unfold V; ring
    linarith only [h1, h2]
  have hd_gt1 : 1 < d := by
    have hd_eq : d = v - c := by unfold v; ring
    have hv8 : 8 < v := by linarith only [hV_ge, hw_gt1]
    have hV_lt_v : V < v := by unfold V; rw [div_lt_iff₀ hw_pos]; nlinarith only [hv_pos, hw_gt1]
    linarith only [hd_eq, hv8, hc_le_V7, hV_lt_v]
  have hK_ge : 123 / 140 ≤ (d - 1) * (1 - (17 / 20 : ℝ)) / w := by
    have h1 : c / w ≤ V / 7 := by
      rw [div_le_iff₀ hw_pos]
      have : V / 7 * w = v / 7 := by unfold V; field_simp
      rw [this]
      calc c ≤ V / 7 := hc_le_V7
        _ ≤ v / 7 := by
            have : V ≤ v := by unfold V; rw [div_le_iff₀ hw_pos]; nlinarith only [hv_pos, hw_gt1]
            linarith
    have h2 : (d - 1) / w = V - c / w - 1 / w := by unfold V v; field_simp; ring
    have h3 : 1 / w < 1 := by rw [div_lt_one hw_pos]; exact hw_gt1
    have h4 : V * (6 / 7) - 1 ≤ (d - 1) / w := by linarith only [h1, h2, h3]
    rw [mul_div_right_comm, show (1 : ℝ) - 17 / 20 = 3 / 20 by norm_num]
    linarith only [h4, hV8]
  exact ⟨hpy, hyw_7, hy_le_lp, hy_le_L, hV_ge, hV8, hu_lt, hc_le_V7, hd_gt1, hK_ge⟩

private lemma lemma2_tail (n r : ℕ) (p a b c d : ℝ)
    (hp : 0 < p) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnp : 8 * (n : ℝ) * p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a / (a + b) ≤ p) (hur : a + b + (r : ℝ) ≤ 8 * (n : ℝ) / 7)
    (hmass_lt : c + d < a + b + (r : ℝ) - 1)
    (hc1 : 1 ≤ c) (hcb : p * (c + d) + 1 - p * ((n : ℝ) - r) ≤ c)
    (htie : pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d = 0) :
    let u := a + b
    let w := u + 1
    let L := 2 / (3 * w)
    let L1 := 1 / w
    let D := fun (i : ℕ) (th : ℝ) =>
      (∫ t in (0 : ℝ)..1, t ^ i * max (t - th) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
      (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
    c / (c + d) ≤ L ∧ (r : ℝ) * w * D 1 L < 1 / 4 ∧
      (r : ℝ) * w ^ 2 * D 2 L1 < 1 / 16 ∧ w ^ 2 * D 1 L1 < 1 / 100 := by
  dsimp only
  let u := a + b
  let v := c + d
  let w := u + 1
  let V := v / w
  let L := 2 / (3 * w)
  let L1 := 1 / w
  let lp := 11 / (40 * w)
  let h := r - 1
  have hu_pos : 0 < u := add_pos ha hb
  have hv_pos : 0 < v := add_pos hc hd
  have hw_pos : 0 < w := by unfold w; linarith only [hu_pos]
  have hw_gt1 : 1 < w := by unfold w; linarith only [hu_pos]
  have hhr : (h : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
  have hnp_le : (n : ℝ) * p ≤ 1 / 8 := by linarith only [hnp]
  obtain ⟨hpy, hyw_7, hy_le_lp, hy_le_L, hV_ge, hV8, hu_lt, hc_le_V7, hd_gt1, hK_ge⟩ :=
    lemma2_step1 n r p a b c d hp hr1 hrn hnp ha hb hc hd hx hur hmass_lt hcb htie
  -- Apply lemma2_D_bounds for (L, i=1), (L1, i=1), (L1, i=2).
  let U := (∫ t in (0 : ℝ)..1, t ^ 0 * max (t - lp) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
  let D := fun (i : ℕ) (th : ℝ) =>
    (∫ t in (0 : ℝ)..1, t ^ i * max (t - th) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
    (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))
  have hU_nn : 0 ≤ U := tail_nonneg 0 hc hd
  have hUy : U ≤ c / v := tail_zero_le_mean (L := lp) hc hd
    (div_pos (by norm_num : (0 : ℝ) < 11) (mul_pos (by norm_num : (0 : ℝ) < 40) hw_pos)).le
  obtain ⟨hD1L, hD1_1, hD2_1⟩ := lemma2_D_bounds hw_gt1 hV8 rfl rfl hc1 hd_gt1 hc_le_V7 hK_ge
  -- Step 3: Bound r * U ≤ (57*V + 113)/224 for both h < v and h ≥ v.
  have hrU : (r : ℝ) * U ≤ (57 * V + 113) / 224 := by
    rcases lt_or_ge (h : ℝ) v with hlt | hge
    · have h1 : (r : ℝ) ≤ v + 1 := by linarith only [hhr, hlt]
      have h2 : (r : ℝ) * U ≤ (v + 1) * (c / v) :=
        mul_le_mul h1 hUy hU_nn (by linarith only [hv_pos])
      have h3 : (v + 1) * (c / v) = (V + 1 / w) * (c / v * w) := by unfold V; field_simp
      have hw1 : 1 / w ≤ 1 := (div_le_one hw_pos).mpr hw_gt1.le
      have h4 : (V + 1 / w) * (c / v * w) ≤ (V + 1) * (1 / 7) :=
        mul_le_mul (by linarith only [hw1]) hyw_7 (mul_nonneg (div_nonneg hc.le hv_pos.le) hw_pos.le) (by linarith only [hV8])
      linarith only [h2, h3, h4, hV8]
    · exact lemma2_large_h n r p a b c d hp hr1 hrn hnp_le ha hb hc hd hx hu_lt hpy hy_le_lp htie hV_ge hge
  have hb1 : (113 / 224 + 57 / 224 * V) * Real.exp (-(263 / 1000 * (V - 8))) ≤ 569 / 224 := by
    have := affine_exp_bound_8 (A := 113 / 224) (B := 57 / 224) (r := 263 / 1000) (V := V)
      (by norm_num) (by norm_num) (by norm_num) hV8
    linarith only [this]
  have hb2 : (113 / 224 + 57 / 224 * V) * Real.exp (-(539 / 1000 * (V - 8))) ≤ 569 / 224 := by
    have := affine_exp_bound_8 (A := 113 / 224) (B := 57 / 224) (r := 539 / 1000) (V := V)
      (by norm_num) (by norm_num) (by norm_num) hV8
    linarith only [this]
  have he1 := exp_neg_2904_lt
  have he2 := exp_neg_5512_lt
  have hres1 : (r : ℝ) * w * D 1 L < 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hD1L (Nat.cast_nonneg (α := ℝ) r)
    have hprod := mul_le_mul_of_nonneg_right hrU (Real.exp_pos (-(263 / 1000 * (V - 8)))).le
    have hstep1 : (r : ℝ) * U * Real.exp (-(263 / 1000 * (V - 8))) ≤ 569 / 224 :=
      hprod.trans (by linarith only [hb1])
    calc (r : ℝ) * w * D 1 L
      _ ≤ (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) *
          ((r : ℝ) * U * Real.exp (-(263 / 1000 * (V - 8)))) * Real.exp (-(2904 / 1000)) := by
          rw [mul_assoc]
          exact hm.trans_eq (by ring)
      _ ≤ (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) * (569 / 224) * Real.exp (-(2904 / 1000)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) (Real.exp_pos _).le
      _ < (400 / 289) * (2 / 3 + (10 / 27) * (140 / 123)) * (569 / 224) * (1 / 18) :=
          mul_lt_mul_of_pos_left he1 (by norm_num)
      _ < 1 / 4 := by norm_num
  have hres2 : (r : ℝ) * w ^ 2 * D 2 L1 < 1 / 16 := by
    have hm := mul_le_mul_of_nonneg_left hD2_1 (Nat.cast_nonneg (α := ℝ) r)
    have hprod := mul_le_mul_of_nonneg_right hrU (Real.exp_pos (-(539 / 1000 * (V - 8)))).le
    have hstep1 : (r : ℝ) * U * Real.exp (-(539 / 1000 * (V - 8))) ≤ 569 / 224 :=
      hprod.trans (by linarith only [hb2])
    calc (r : ℝ) * w ^ 2 * D 2 L1
      _ ≤ (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
          ((r : ℝ) * U * Real.exp (-(539 / 1000 * (V - 8)))) * Real.exp (-(5512 / 1000)) := by
          rw [mul_assoc]
          exact hm.trans_eq (by ring)
      _ ≤ (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
          (569 / 224) * Real.exp (-(5512 / 1000)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) (Real.exp_pos _).le
      _ < (400 / 289) * (1 + 2 * (10 / 27) * (140 / 123) + 4 * (10 / 27) ^ 2 * (140 / 123) ^ 2) *
          (569 / 224) * (1 / 240) :=
          mul_lt_mul_of_pos_left he2 (by norm_num)
      _ < 1 / 16 := by norm_num
  have hres3 : w ^ 2 * D 1 L1 < 1 / 100 := by
    have hm := mul_le_mul_of_nonneg_left hD1_1 hw_pos.le
    have hwU : w * U ≤ 1 / 7 := (mul_le_mul_of_nonneg_left hUy hw_pos.le).trans (by rwa [mul_comm])
    have he0 : Real.exp (-(539 / 1000 * (V - 8))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hV8])
    have hstep1 : w * U * Real.exp (-(539 / 1000 * (V - 8))) ≤ 1 / 7 :=
      (mul_le_mul_of_nonneg_left he0 (mul_nonneg hw_pos.le hU_nn)).trans (by linarith only [hwU])
    calc w ^ 2 * D 1 L1
      _ ≤ (400 / 289) * (1 + (10 / 27) * (140 / 123)) *
          (w * U * Real.exp (-(539 / 1000 * (V - 8)))) * Real.exp (-(5512 / 1000)) := by
          rw [sq, mul_assoc]
          exact hm.trans_eq (by ring)
      _ ≤ (400 / 289) * (1 + (10 / 27) * (140 / 123)) * (1 / 7) * Real.exp (-(5512 / 1000)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) (Real.exp_pos _).le
      _ < (400 / 289) * (1 + (10 / 27) * (140 / 123)) * (1 / 7) * (1 / 240) :=
          mul_lt_mul_of_pos_left he2 (by norm_num)
      _ < 1 / 100 := by norm_num
  exact ⟨hy_le_L, hres1, hres2, hres3⟩

-- ============================================================
-- Section 5: Remaining masses (raw comparison G_r(A,B) ≥ G_{r-1}(A^-,B))
-- ============================================================

private lemma raw_comparison (r : ℕ) (a b c d : ℝ)
    (hr1 : 1 ≤ r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hmass : a + b + (r : ℝ) - 1 ≤ c + d) :
    pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d ≤
    pullFirst r a b c d - pullSecond r a b c d := by
  induction r generalizing a b c d with
  | zero => exact absurd hr1 (by omega)
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, add_sub_cancel_right] at hmass
      have hx_gap : a / (a + b) - a / (a + (b + 1)) = a / (a + b) / (a + b + 1) := by field_simp; ring
      have h1_ex := symmetric_exchange 0 a b c d (by positivity) (by positivity)
      dsimp only at h1_ex
      rw [swap_gap 0 (c + 1) d a b, swap_gap 0 c (d + 1) a b] at h1_ex
      simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero] at h1_ex ⊢
      have hpos : 0 ≤ a / (a + b) * max ((a + 1) / (a + 1 + b) - c / (c + d)) 0 +
          (1 - a / (a + b)) * max (a / (a + (b + 1)) - c / (c + d)) 0 := by
        have : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
        positivity
      rcases le_or_gt (a / (a + b)) (c / (c + d)) with hle | hgt
      · have hy_hi : a / (a + b) ≤ (c + 1) / (c + 1 + d) :=
          hle.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
        have hcost : c / (c + d) * max (-(a / (a + b) - (c + 1) / (c + 1 + d))) 0 +
            (1 - c / (c + d)) * max (-(a / (a + b) - c / (c + (d + 1)))) 0 ≤
            c / (c + d) - a / (a + b) + a / (a + b) / (c + d + 1) := by
          rw [neg_sub, neg_sub, max_eq_left (by linarith)]
          have mb := mean_avg c d hc hd
          have hm1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
          rcases le_or_gt (a / (a + b)) (c / (c + (d + 1))) with hy1 | hy1
          · rw [max_eq_left (by linarith)]
            linarith [mb, show 0 ≤ a / (a + b) / (c + d + 1) by positivity]
          · rw [max_eq_right (by linarith), mul_zero, add_zero]
            have hdiff : c / (c + d) - c / (c + (d + 1)) = c / (c + d) / (c + d + 1) := by field_simp; ring
            have hsub_le : a / (a + b) - c / (c + (d + 1)) ≤ a / (a + b) / (c + d + 1) := by
              have : c / (c + (d + 1)) = (c + d) / (c + d + 1) * (c / (c + d)) := by field_simp; ring
              have : (c + d) / (c + d + 1) * (a / (a + b)) ≤ c / (c + (d + 1)) := by
                rw [this]; exact mul_le_mul_of_nonneg_left hle (by positivity)
              have : a / (a + b) - (c + d) / (c + d + 1) * (a / (a + b)) = a / (a + b) / (c + d + 1) := by
                field_simp; ring
              linarith
            have h1c : 1 - c / (c + d) ≤ 1 := by linarith [show 0 ≤ c / (c + d) by positivity]
            nlinarith [mb, hsub_le, h1c]
        have hdiv : a / (a + b) / (c + d + 1) ≤ a / (a + b) / (a + b + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith
      · have hy_lo : c / (c + (d + 1)) < a / (a + b) :=
          (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)).trans_lt hgt
        have hj_lo : a / (a + b) - c / (c + d) ≤
            a / (a + b) * max ((a + 1) / (a + 1 + b) - c / (c + d)) 0 +
            (1 - a / (a + b)) * max (a / (a + (b + 1)) - c / (c + d)) 0 := by
          have ma := mean_avg a b ha hb
          have ha0 : 0 ≤ a / (a + b) := by positivity
          have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
          linarith [mul_le_mul_of_nonneg_left (le_max_left ((a + 1) / (a + 1 + b) - c / (c + d)) 0) ha0,
            mul_le_mul_of_nonneg_left (le_max_left (a / (a + (b + 1)) - c / (c + d)) 0) ha1, ma]
        have hcost : c / (c + d) * max (-(a / (a + b) - (c + 1) / (c + 1 + d))) 0 +
            (1 - c / (c + d)) * max (-(a / (a + b) - c / (c + (d + 1)))) 0 ≤
            a / (a + b) / (c + d + 1) := by
          rw [neg_sub, neg_sub, max_eq_right (show c / (c + (d + 1)) - a / (a + b) ≤ 0 by linarith only [hy_lo]),
              mul_zero, add_zero]
          have hjump : (c + 1) / (c + 1 + d) - c / (c + d) = (1 - c / (c + d)) / (c + d + 1) := by
            field_simp; ring
          have hcap : max ((c + 1) / (c + 1 + d) - a / (a + b)) 0 ≤ 1 / (c + d + 1) := by
            refine max_le ?_ (by positivity)
            have : (1 - c / (c + d)) / (c + d + 1) ≤ 1 / (c + d + 1) :=
              div_le_div_of_nonneg_right (by linarith [show 0 ≤ c / (c + d) by positivity]) (by positivity)
            linarith
          have hm1 := mul_le_mul_of_nonneg_left hcap (show 0 ≤ c / (c + d) by positivity)
          have hcg : c / (c + d) / (c + d + 1) ≤ a / (a + b) / (c + d + 1) :=
            div_le_div_of_nonneg_right hgt.le (by positivity)
          have heq : c / (c + d) * (1 / (c + d + 1)) = c / (c + d) / (c + d + 1) := by ring
          linarith only [hm1, heq, hcg]
        have hdiv : a / (a + b) / (c + d + 1) ≤ a / (a + b) / (a + b + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith only [h1_ex, hj_lo, hcost, hdiv, hx_gap]
    | succ k =>
      have h1 := ih (a + 1) b c d (by omega) (by positivity) hb hc hd (by push_cast at hmass ⊢; linarith)
      have h2 := ih a (b + 1) c d (by omega) ha (by positivity) hc hd (by push_cast at hmass ⊢; linarith)
      have h3 := ih a b (c + 1) d (by omega) ha hb (by positivity) hd (by push_cast at hmass ⊢; linarith)
      have h4 := ih a b c (d + 1) (by omega) ha hb hc (by positivity) (by push_cast at hmass ⊢; linarith)
      rw [symmetric_exchange (k + 1) a b c d (by positivity) (by positivity),
          symmetric_exchange k a (b + 1) c d (by positivity) (by positivity)]
      dsimp only
      have hab : a / (a + (b + 1)) ≤ a / (a + b) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
      have hord : max (pullFirst k a (b + 1) c d - pullSecond k a (b + 1) c d) 0 ≤
          max (pullFirst k (a + 1) b c d - pullSecond k (a + 1) b c d) 0 :=
        max_le_max_right 0 (monotone_gap k a (b + 1) (a + 1) b c d ha hb hc hd
          (by linarith) (by linarith))
      have hord' : max (pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d) 0 ≤
          max (pullFirst (k + 1) (a + 1) b c d - pullSecond (k + 1) (a + 1) b c d) 0 :=
        max_le_max_right 0 (monotone_gap (k + 1) a (b + 1) (a + 1) b c d ha hb hc hd
          (by linarith) (by linarith))
      apply sub_le_sub
      · exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hab
          (max_le_max_right 0 h1) (max_le_max_right 0 h2) hord'
      · have hc1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
        rw [swap_gap (k + 1) (c + 1) d a b, swap_gap (k + 1) c (d + 1) a b,
            swap_gap k (c + 1) d a (b + 1), swap_gap k c (d + 1) a (b + 1)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (max_le_max_right 0 (neg_le_neg h3)) (by positivity))
          (mul_le_mul_of_nonneg_left (max_le_max_right 0 (neg_le_neg h4)) hc1)

-- Section 4: Lemma 3 (simultaneous failure sign & shortfall bound)
-- ============================================================

private lemma lemma3_main (n r : ℕ) (p a b c d : ℝ)
    (hp : 0 < p) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnp : 8 * (n : ℝ) * p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a / (a + b) ≤ p) (hur : a + b + (r : ℝ) ≤ 8 * (n : ℝ) / 7)
    (hc1 : 1 ≤ c) (hcb : p * (c + d) + 1 - p * ((n : ℝ) - r) ≤ c) :
    (c + d < a + b + (r : ℝ) - 1 →
      0 ≤ pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d →
      0 < pullFirst r a b c d - pullSecond r a b c d) ∧
    (0 ≤ pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d →
      0 ≤ pullFirst r a b c d - pullSecond r a b c d) ∧
    max (-(pullFirst r a b c d - pullSecond r a b c d)) 0 ≤
      max (-(pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d)) 0 +
      (r : ℝ) * (a / (a + b)) *
        ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))) := by
  induction r generalizing a b c d with
  | zero => exact absurd hr1 (by omega)
  | succ m ih =>
    have hnp_le : (n : ℝ) * p ≤ 1 / 8 := by linarith
    have hxy : p < c / (c + d) := by
      rw [lt_div_iff₀ (by positivity)]
      have : p * ((n : ℝ) - (m + 1 : ℕ)) ≤ 1 / 8 := by
        have : (n : ℝ) - (m + 1 : ℕ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        nlinarith only [this, hp, hnp_le]
      linarith only [hcb, this]
    simp only [Nat.add_sub_cancel] at ih ⊢
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul] at hur hcb ⊢
      have hxm : a / (a + (b + 1)) < c / (c + d) :=
        (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans_lt (hx.trans_lt hxy)
      refine ⟨fun _ hge => ?_, fun hge => ?_, ?_⟩
      · simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero] at hge; linarith
      · simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero] at hge; linarith
      · have hyl : a / (a + b) < c / (c + (d + 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have hp_n : p * (n : ℝ) ≤ 1 / 8 := by linarith only [hnp_le]
          have hmul := mul_le_mul_of_nonneg_right hx (show 0 ≤ c + (d + 1) by positivity)
          linarith only [hcb, hp_n, hmul]
        have hyu : a / (a + b) < (c + 1) / (c + 1 + d) :=
          hyl.trans (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
        have hg1 : a / (a + b) - c / (c + d) ≤ pullFirst 1 a b c d - pullSecond 1 a b c d := by
          rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
          dsimp only
          rw [swap_gap 0 (c + 1) d a b, swap_gap 0 c (d + 1) a b]
          simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
          have e1 : max (-(a / (a + b) - (c + 1) / (c + 1 + d))) 0 = (c + 1) / (c + 1 + d) - a / (a + b) := by
            rw [neg_sub, max_eq_left (by linarith only [hyu])]
          have e2 : max (-(a / (a + b) - c / (c + (d + 1)))) 0 = c / (c + (d + 1)) - a / (a + b) := by
            rw [neg_sub, max_eq_left (by linarith only [hyl])]
          rw [e1, e2]
          have mb := mean_avg c d hc hd
          have ha0 : 0 ≤ a / (a + b) := by positivity
          have ha1 : 0 ≤ 1 - a / (a + b) := by rw [compl_mean a b ha hb]; positivity
          have hpos : 0 ≤ a / (a + b) * max ((a + 1) / (a + 1 + b) - c / (c + d)) 0 +
              (1 - a / (a + b)) * max (a / (a + (b + 1)) - c / (c + d)) 0 := by positivity
          linarith [mb, hpos]
        have hF0 : max (-(pullFirst 0 a (b + 1) c d - pullSecond 0 a (b + 1) c d)) 0 =
            c / (c + d) - a / (a + (b + 1)) := by
          simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero, neg_sub]
          exact max_eq_left (by linarith)
        have hDnn : 0 ≤ (a / (a + b)) *
            ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 * (t ^ (c - 1) * (1 - t) ^ (d - 1))) /
            (∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d - 1))) :=
          mul_nonneg (by positivity) (tail_nonneg 1 hc hd)
        rw [hF0]
        refine max_le ?_ (by linarith [show 0 ≤ c / (c + d) - a / (a + (b + 1)) by linarith])
        have : a / (a + (b + 1)) ≤ a / (a + b) := div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
        linarith
    | succ k =>
      -- Helper: first prove strict (13) at m + 1 = k + 2 when v < u + r - 1.
      have hsign : c + d < a + b + ((k + 2 : ℕ) : ℝ) - 1 →
          0 ≤ pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d →
          0 < pullFirst (k + 2) a b c d - pullSecond (k + 2) a b c d := by
        intro hmass_lt hge
        let v := c + d
        have hv_pos : 0 < v := add_pos hc hd
        -- Find tie c0 ∈ [c, v) with G_{k+1}(A^-, (c0, v - c0)) = 0.
        let c_hi := max c (v * (1 - (1 - a / (a + (b + 1))) / (2 * ((k : ℝ) + 2))))
        have hchi_lt : c_hi < v := by
          apply max_lt (by unfold v; linarith)
          have hxm1 : a / (a + (b + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith [div_pos (sub_pos.mpr hxm1) (show 0 < 2 * ((k : ℝ) + 2) by positivity)]
        have hchi_ge : c ≤ c_hi := le_max_left _ _
        have hchi_neg : pullFirst (k + 1) a (b + 1) c_hi (v - c_hi) -
            pullSecond (k + 1) a (b + 1) c_hi (v - c_hi) ≤ 0 := by
          have htr := gap_upper_trivial (k + 1) a (b + 1) c_hi (v - c_hi)
            ha (by positivity) (hc.trans_le hchi_ge) (sub_pos.mpr hchi_lt)
          rw [show c_hi + (v - c_hi) = v by ring] at htr
          have hfrac : 1 - (1 - a / (a + (b + 1))) / (2 * ((k : ℝ) + 2)) ≤ c_hi / v := by
            rw [le_div_iff₀ hv_pos]
            linarith only [le_max_right c (v * (1 - (1 - a / (a + (b + 1))) / (2 * ((k : ℝ) + 2))))]
          push_cast at htr
          have hxm1 : a / (a + (b + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ (k : ℝ) + 2 by positivity)
          have hcanc : ((k : ℝ) + 2) * ((1 - a / (a + (b + 1))) / (2 * ((k : ℝ) + 2))) =
              (1 - a / (a + (b + 1))) / 2 := by field_simp
          linarith only [htr, hmul, hcanc, hxm1]
        have hcont := (gap_continuous_c (k + 1) a (b + 1) v ha (by positivity)).mono
          (show Icc c c_hi ⊆ Ioo 0 v from fun t ht => ⟨hc.trans_le ht.1, ht.2.trans_lt hchi_lt⟩)
        have h0_mem : (0 : ℝ) ∈ Icc
            (pullFirst (k + 1) a (b + 1) c_hi (v - c_hi) - pullSecond (k + 1) a (b + 1) c_hi (v - c_hi))
            (pullFirst (k + 1) a (b + 1) c (v - c) - pullSecond (k + 1) a (b + 1) c (v - c)) :=
          ⟨hchi_neg, by simpa [show v - c = d by unfold v; ring] using hge⟩
        obtain ⟨c0, hc0_mem, hc0_tie⟩ := intermediate_value_Icc' hchi_ge hcont h0_mem
        let d0 := v - c0
        dsimp only at hc0_tie
        change pullFirst (k + 1) a (b + 1) c0 d0 - pullSecond (k + 1) a (b + 1) c0 d0 = 0 at hc0_tie
        have hc0_pos : 0 < c0 := hc.trans_le hc0_mem.1
        have hd0_pos : 0 < d0 := sub_pos.mpr (hc0_mem.2.trans_lt hchi_lt)
        have htot0 : c0 + d0 = v := by unfold d0; ring
        have hc0_1 : 1 ≤ c0 := hc1.trans hc0_mem.1
        have hcb0 : p * (c0 + d0) + 1 - p * ((n : ℝ) - (k + 2 : ℕ)) ≤ c0 := by
          rw [htot0]; exact hcb.trans hc0_mem.1
        -- Reduce to proving G_{k+2}(A, (c0, d0)) > 0 by monotonicity.
        suffices hpos0 : 0 < pullFirst (k + 2) a b c0 d0 - pullSecond (k + 2) a b c0 d0 by
          have hm_good := monotone_gap (k + 2) c d c0 d0 a b hc hd0_pos ha hb hc0_mem.1
            (by unfold d0 v; linarith [hc0_mem.1])
          rw [swap_gap (k + 2) c d a b, swap_gap (k + 2) c0 d0 a b] at hm_good
          linarith
        -- Apply Lemma 2 at (A, B0) with r = k + 2.
        have hl2 := lemma2_tail n (k + 2) p a b c0 d0 hp (by omega) hrn hnp
          ha hb hc0_pos hd0_pos hx hur (by rw [htot0]; exact hmass_lt) hc0_1 hcb0 hc0_tie
        dsimp only at hl2
        obtain ⟨hyL, hrwD1, hrw2D2, hw2D1⟩ := hl2
        -- Apply IH (13) strictly at (A^-, B0) with r = k + 1 (preserves v < u + r - 1!).
        have hAm_neg : pullFirst k a (b + 1 + 1) c0 d0 - pullSecond k a (b + 1 + 1) c0 d0 < 0 := by
          have hih := (ih a (b + 1) c0 d0 (by omega) (by omega) ha (by positivity) hc0_pos hd0_pos
            ((div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans hx)
            (by push_cast at hur ⊢; linarith) hc0_1
            (by push_cast at hcb0 ⊢; linarith)).1
          have hmlt' : c0 + d0 < a + (b + 1) + ((k + 1 : ℕ) : ℝ) - 1 := by
            rw [htot0]; push_cast at hmass_lt ⊢; linarith
          by_contra! hnn
          exact (hih hmlt' hnn).ne hc0_tie.symm
        -- Apply IH (14) at (A, B0^+) with r = k + 1.
        have hBp := (ih a b (c0 + 1) d0 (by omega) (by omega) ha hb (by positivity) hd0_pos hx
          (by push_cast at hur ⊢; linarith) (by linarith)
          (by push_cast at hcb0 ⊢; linarith)).2.2
        -- F_{k+1}(A, B0^-) = 0 by monotonicity from the tie.
        have hFm_zero : max (pullFirst (k + 1) c0 (d0 + 1) a b - pullSecond (k + 1) c0 (d0 + 1) a b) 0 = 0 := by
          have t1 := monotone_gap (k + 1) a (b + 1) a b c0 d0 ha hb hc0_pos hd0_pos le_rfl (by linarith)
          have t2 := monotone_gap (k + 1) c0 (d0 + 1) c0 d0 a b hc0_pos hd0_pos ha hb le_rfl (by linarith)
          rw [swap_gap (k + 1) c0 d0 a b] at t2
          exact max_eq_right (by linarith only [t1, t2, hc0_tie])
        -- Tie relation: y0 * F_k(A^-, B0^+) ≤ x^- * J_k(A^{-+}, B0).
        have htie_rel : c0 / (c0 + d0) * max (-(pullFirst k a (b + 1) (c0 + 1) d0 -
            pullSecond k a (b + 1) (c0 + 1) d0)) 0 ≤
            a / (a + (b + 1)) * max (pullFirst k (a + 1) (b + 1) c0 d0 - pullSecond k (a + 1) (b + 1) c0 d0) 0 := by
          have hex := symmetric_exchange k a (b + 1) c0 d0 (by positivity) (by positivity)
          dsimp only at hex
          rw [hc0_tie] at hex
          have hJ0 : max (pullFirst k a (b + 1 + 1) c0 d0 - pullSecond k a (b + 1 + 1) c0 d0) 0 = 0 :=
            max_eq_right hAm_neg.le
          rw [hJ0, mul_zero, add_zero, swap_gap k (c0 + 1) d0 a (b + 1)] at hex
          have hnn : 0 ≤ (1 - c0 / (c0 + d0)) * max (pullFirst k c0 (d0 + 1) a (b + 1) - pullSecond k c0 (d0 + 1) a (b + 1)) 0 :=
            mul_nonneg (by rw [compl_mean c0 d0 hc0_pos hd0_pos]; positivity) (le_max_right _ _)
          linarith
        -- Exchange at (A, B0) with r = k + 2, using L = 2/(3w) for W and L1 = 1/w for penalties.
        let w := a + b + 1
        let L := 2 / (3 * w)
        let L1 := 1 / w
        let D1 := fun th : ℝ =>
          (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - th) 0 * (t ^ (c0 - 1) * (1 - t) ^ (d0 - 1))) /
          (∫ t in (0 : ℝ)..1, t ^ (c0 - 1) * (1 - t) ^ (d0 - 1))
        let D2 := fun th : ℝ =>
          (∫ t in (0 : ℝ)..1, t ^ 2 * max (t - th) 0 * (t ^ (c0 - 1) * (1 - t) ^ (d0 - 1))) /
          (∫ t in (0 : ℝ)..1, t ^ (c0 - 1) * (1 - t) ^ (d0 - 1))
        let W := max (pullFirst (k + 1) (a + 1) b c0 d0 - pullSecond (k + 1) (a + 1) b c0 d0) 0
        have hw_pos : 0 < w := by unfold w; positivity
        have hxplus : L1 ≤ (a + 1) / (a + 1 + b) := by
          unfold L1 w; rw [show a + 1 + b = a + b + 1 by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hLx : L ≤ (a + 1) / (a + 1 + b) :=
          (show L ≤ L1 by unfold L L1; rw [div_le_div_iff₀ (by positivity) hw_pos]; linarith).trans hxplus
        have hy_D2 : c0 / (c0 + d0) * ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
            (t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1))) /
            (∫ t in (0 : ℝ)..1, t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1))) ≤ D2 L1 := by
          have hs := tail_succ_eq 1 (L := (a + 1) / (a + 1 + b)) hc0_pos hd0_pos
          dsimp only at hs
          rw [hs]
          exact tail_anti_L 2 hc0_pos hd0_pos hxplus
        have hstep1 := lemma1_step k (a + 1) b c0 d0 (by positivity) hb hc0_pos hd0_pos
        have hD1_le : (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
            (t ^ (c0 - 1) * (1 - t) ^ (d0 - 1))) /
            (∫ t in (0 : ℝ)..1, t ^ (c0 - 1) * (1 - t) ^ (d0 - 1)) ≤ D1 L1 :=
          tail_anti_L 1 hc0_pos hd0_pos hxplus
        have hW_ge : 1 / (12 * w) < W := by
          have hlo := lemma1_lower (k + 1) (a + 1) b c0 d0 L (by positivity) hb hc0_pos hd0_pos hyL
          have h1 : 1 / (3 * w) ≤ (a + 1) / (a + 1 + b) - L := by
            have : L1 - L = 1 / (3 * w) := by unfold L1 L; field_simp; ring
            linarith
          have h2 : ((k + 1 : ℕ) : ℝ) * D1 L ≤ ((k + 2 : ℕ) : ℝ) * D1 L :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (tail_nonneg 1 hc0_pos hd0_pos)
          have h3 : ((k + 2 : ℕ) : ℝ) * D1 L < 1 / (4 * w) := by
            rw [lt_div_iff₀ (by positivity)]
            calc ((k + 2 : ℕ) : ℝ) * D1 L * (4 * w) = 4 * (((k + 2 : ℕ) : ℝ) * w * D1 L) := by ring
              _ < 4 * (1 / 4) := by linarith
              _ = 1 := by norm_num
          have h4 : 1 / (3 * w) - 1 / (4 * w) = 1 / (12 * w) := by field_simp; ring
          linarith
        have hgap_x : a / (a + b) - a / (a + (b + 1)) = a / (a + b) / w := by
          unfold w; field_simp; ring
        have hex0 := symmetric_exchange (k + 1) a b c0 d0 (by positivity) (by positivity)
        dsimp only at hex0
        rw [hFm_zero, mul_zero, add_zero, swap_gap (k + 1) (c0 + 1) d0 a b] at hex0
        have hBp_mul := mul_le_mul_of_nonneg_left hBp (show 0 ≤ c0 / (c0 + d0) by positivity)
        have hJ_nn : 0 ≤ (1 - a / (a + b)) * max (pullFirst (k + 1) a (b + 1) c0 d0 - pullSecond (k + 1) a (b + 1) c0 d0) 0 :=
          mul_nonneg (by rw [compl_mean a b ha hb]; positivity) (le_max_right _ _)
        have hxm_lt : a / (a + (b + 1)) ≤ a / (a + b) :=
          div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
        have hfinal : a / (a + b) / w * W - a / (a + b) * D1 L1 - ((k + 2 : ℕ) : ℝ) * (a / (a + b)) * D2 L1 ≤
            pullFirst (k + 2) a b c0 d0 - pullSecond (k + 2) a b c0 d0 := by
          have hyD2_mul := mul_le_mul_of_nonneg_left hy_D2 (show 0 ≤ ((k + 1 : ℕ) : ℝ) * (a / (a + b)) by positivity)
          have hstep1_mul := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ a / (a + (b + 1)) by positivity)
          have hD1_mul := mul_le_mul_of_nonneg_left hD1_le (show 0 ≤ a / (a + (b + 1)) by positivity)
          have hxmD1 := mul_le_mul_of_nonneg_right hxm_lt (tail_nonneg 1 (L := L1) hc0_pos hd0_pos)
          have hkD2 := mul_le_mul_of_nonneg_right (show ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by push_cast; linarith)
            (mul_nonneg (show 0 ≤ a / (a + b) by positivity) (tail_nonneg 2 (L := L1) hc0_pos hd0_pos))
          have hgapW : (a / (a + b) - a / (a + (b + 1))) * W = a / (a + b) / w * W := by rw [hgap_x]
          have hassoc_y : c0 / (c0 + d0) * (((k + 1 : ℕ) : ℝ) * (a / (a + b)) *
              ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
                (t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1))) /
                (∫ t in (0 : ℝ)..1, t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1)))) =
              ((k + 1 : ℕ) : ℝ) * (a / (a + b)) * (c0 / (c0 + d0) *
              ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
                (t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1))) /
                (∫ t in (0 : ℝ)..1, t ^ ((c0 + 1) - 1) * (1 - t) ^ (d0 - 1)))) := by ring
          simp only [Nat.add_sub_cancel] at hBp_mul
          dsimp only [W] at hgapW
          rw [mul_add] at hBp_mul
          rw [sub_mul] at hgapW
          rw [mul_sub] at hstep1_mul
          linarith only [hex0, hBp_mul, htie_rel, hJ_nn, hgapW, hstep1_mul, hD1_mul, hxmD1,
            hyD2_mul, hassoc_y, hkD2]
        have hpos_rhs : 0 < a / (a + b) / w * W - a / (a + b) * D1 L1 - ((k + 2 : ℕ) : ℝ) * (a / (a + b)) * D2 L1 := by
          have hx_pos : 0 < a / (a + b) := by positivity
          have hterm : a / (a + b) / w * (1 / (12 * w)) < a / (a + b) / w * W :=
            mul_lt_mul_of_pos_left hW_ge (by positivity)
          have heq : a / (a + b) / w * (1 / (12 * w)) - a / (a + b) * D1 L1 - ((k + 2 : ℕ) : ℝ) * (a / (a + b)) * D2 L1 =
              a / (a + b) / w ^ 2 * (1 / 12 - w ^ 2 * D1 L1 - ((k + 2 : ℕ) : ℝ) * w ^ 2 * D2 L1) := by
            field_simp
          have hcoef : 0 < 1 / 12 - w ^ 2 * D1 L1 - ((k + 2 : ℕ) : ℝ) * w ^ 2 * D2 L1 := by linarith
          linarith [mul_pos (div_pos hx_pos (sq_pos_of_pos hw_pos)) hcoef]
        exact hpos_rhs.trans_le hfinal
      have hsign_weak : 0 ≤ pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d →
          0 ≤ pullFirst (k + 2) a b c d - pullSecond (k + 2) a b c d := by
        intro hge
        rcases lt_or_ge (c + d) (a + b + ((k + 2 : ℕ) : ℝ) - 1) with hmlt | hmge
        · exact (hsign hmlt hge).le
        · exact hge.trans (raw_comparison (k + 2) a b c d (by omega) ha hb hc hd hmge)
      refine ⟨hsign, hsign_weak, ?_⟩
      -- Second, prove (14) at r = k + 2 using hsign_weak just proved.
      let D1 := fun x y : ℝ =>
        (∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 * (t ^ (x - 1) * (1 - t) ^ (y - 1))) /
        (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1))
      have hDnn : 0 ≤ ((k + 2 : ℕ) : ℝ) * (a / (a + b)) * D1 c d :=
        mul_nonneg (by positivity) (tail_nonneg 1 hc hd)
      rcases le_or_gt 0 (pullFirst (k + 2) a b c d - pullSecond (k + 2) a b c d) with hpos | hneg
      · rw [max_eq_right (neg_nonpos.mpr hpos)]
        exact add_nonneg (le_max_right _ _) hDnn
      have hAm_lt : pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d < 0 := by
        by_contra! hnn; exact not_lt_of_ge (hsign_weak hnn) hneg
      have hAmm_lt : pullFirst k a (b + 1 + 1) c d - pullSecond k a (b + 1 + 1) c d < 0 := by
        have hih := (ih a (b + 1) c d (by omega) (by omega) ha (by positivity) hc hd
          ((div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans hx)
          (by push_cast at hur ⊢; linarith) hc1
          (by push_cast at hcb ⊢; linarith)).2.1
        by_contra! hnn; exact not_lt_of_ge (hih hnn) hAm_lt
      have hBp := (ih a b (c + 1) d (by omega) (by omega) ha hb (by positivity) hd hx
        (by push_cast at hur ⊢; linarith) (by linarith)
        (by push_cast at hcb ⊢; linarith)).2.2
      have hBm := (ih a b c (d + 1) (by omega) (by omega) ha hb hc (by positivity) hx
        (by push_cast at hur ⊢; linarith) hc1
        (by push_cast at hcb ⊢; linarith)).2.2
      have hmart := tail_martingale 1 (L := (a + 1) / (a + 1 + b)) hc hd
      dsimp only at hmart
      have hstep1 := lemma1_step k (a + 1) b c d (by positivity) hb hc hd
      have hex_m := symmetric_exchange k a (b + 1) c d (by positivity) (by positivity)
      dsimp only at hex_m
      rw [max_eq_right hAmm_lt.le, mul_zero, add_zero,
          swap_gap k (c + 1) d a (b + 1), swap_gap k c (d + 1) a (b + 1)] at hex_m
      have hex0 := symmetric_exchange (k + 1) a b c d (by positivity) (by positivity)
      dsimp only at hex0
      rw [swap_gap (k + 1) (c + 1) d a b, swap_gap (k + 1) c (d + 1) a b] at hex0
      rw [max_eq_left (neg_pos.mpr hneg).le]
      rw [max_eq_left (neg_pos.mpr hAm_lt).le]
      have hc0 : 0 ≤ c / (c + d) := by positivity
      have hc1' : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d hc hd]; positivity
      have havg := add_le_add (mul_le_mul_of_nonneg_left hBp hc0) (mul_le_mul_of_nonneg_left hBm hc1')
      rw [compl_mean c d hc hd] at havg
      have hxm_le : a / (a + (b + 1)) ≤ a / (a + b) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
      have hJ_nn : 0 ≤ (1 - a / (a + b)) * max (pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d) 0 :=
        mul_nonneg (by rw [compl_mean a b ha hb]; positivity) (le_max_right _ _)
      have hW_nn : 0 ≤ max (pullFirst (k + 1) (a + 1) b c d - pullSecond (k + 1) (a + 1) b c d) 0 :=
        le_max_right _ _
      have hD_nn : 0 ≤ D1 c d := tail_nonneg 1 hc hd
      have hmul_k := mul_le_mul_of_nonneg_left hmart.le (show 0 ≤ ((k + 1 : ℕ) : ℝ) * (a / (a + b)) by positivity)
      have hmul_s := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ a / (a + (b + 1)) by positivity)
      have hmul_W := mul_le_mul_of_nonneg_right hxm_le hW_nn
      have hmul_D := mul_le_mul_of_nonneg_right hxm_le hD_nn
      rw [← compl_mean c d hc hd] at havg hmul_k
      dsimp only [D1] at hmul_W hmul_D
      simp only [Nat.add_sub_cancel] at havg
      push_cast at havg hmul_k ⊢
      rw [mul_add, mul_add] at havg
      rw [mul_sub] at hmul_s
      have hdist :
          c / (c + d) * ((↑k + 1) * (a / (a + b)) *
            ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
              (t ^ (c + 1 - 1) * (1 - t) ^ (d - 1))) /
              ∫ t in (0 : ℝ)..1, t ^ (c + 1 - 1) * (1 - t) ^ (d - 1))) +
          (1 - c / (c + d)) * ((↑k + 1) * (a / (a + b)) *
            ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
              (t ^ (c - 1) * (1 - t) ^ (d + 1 - 1))) /
              ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d + 1 - 1))) =
          (↑k + 1) * (a / (a + b)) *
            (c / (c + d) *
              ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
                (t ^ (c + 1 - 1) * (1 - t) ^ (d - 1))) /
                ∫ t in (0 : ℝ)..1, t ^ (c + 1 - 1) * (1 - t) ^ (d - 1)) +
            (1 - c / (c + d)) *
              ((∫ t in (0 : ℝ)..1, t ^ 1 * max (t - (a + 1) / (a + 1 + b)) 0 *
                (t ^ (c - 1) * (1 - t) ^ (d + 1 - 1))) /
                ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (d + 1 - 1))) := by ring
      linarith only [hex0, hex_m, havg, hdist, hmul_k, hmul_s, hmul_W, hmul_D, hJ_nn]

-- ============================================================
-- Weak sign implication for ALL masses (combining Lemma 3 and Section 5).
private lemma weak_sign_all_masses (n r : ℕ) (p a b c d : ℝ)
    (hp : 0 < p) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnp : 8 * (n : ℝ) * p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a / (a + b) ≤ p)
    (hc1 : 1 ≤ c) (hcb : p * (c + d) + 1 - p * ((n : ℝ) - r) ≤ c)
    (hge : 0 ≤ pullFirst (r - 1) a (b + 1) c d - pullSecond (r - 1) a (b + 1) c d) :
    0 ≤ pullFirst r a b c d - pullSecond r a b c d := by
  by_cases hur : a + b + (r : ℝ) ≤ 8 * (n : ℝ) / 7
  · exact (lemma3_main n r p a b c d hp hr1 hrn hnp ha hb hc hd hx hur hc1 hcb).2.1 hge
  push Not at hur
  -- u + r > 8n/7 => u > n/7 => 7u > n ≥ r - 1. And G_{r-1}(A^-, B) ≥ 0 => v ≥ 7(u+2) > u + r - 1.
  let u := a + b
  let v := c + d
  let h := r - 1
  have hu_pos : 0 < u := add_pos ha hb
  have hv_pos : 0 < v := add_pos hc hd
  have hhr : (h : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
  have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hr1.trans hrn)
  have hnp_le : (n : ℝ) * p ≤ 1 / 8 := by linarith
  have hu_large : (n : ℝ) / 7 < u := by linarith
  have hl1 : a / u ≤ (a + 1) / (a + 1 + (b + 1) + h) := by
    rw [div_le_div_iff₀ hu_pos (by positivity)]
    have h2 : a / u * ((h : ℝ) + 2) ≤ 1 := by
      have := mul_le_mul hx (show (h : ℝ) + 2 ≤ 2 * (n : ℝ) by linarith) (by positivity) hp.le
      nlinarith
    have : a * ((h : ℝ) + 2) ≤ u := by rwa [div_mul_eq_mul_div, div_le_one hu_pos] at h2
    linarith
  have hl2 : a / u ≤ c / (c + d + h) := by
    have hcp : p * (v + (h : ℝ)) ≤ c := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ v + (h : ℝ) by positivity)]
  have hfi := free_info_floor h a (b + 1) c d (a / u) ha (by positivity) hc hd hl1 hl2
  have hzx : (a + 1) / (a + 1 + (b + 1)) - a / u ≤ 1 / (u + 2) := by
    rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring,
        div_sub_div _ _ (by positivity) hu_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hzx_nn : 0 ≤ (a + 1) / (a + 1 + (b + 1)) - a / u := by
    rw [show a + 1 + (b + 1) = u + 2 by unfold u; ring, sub_nonneg, div_le_div_iff₀ hu_pos (by positivity)]
    have : a / u ≤ 1 / 8 := hx.trans (by nlinarith)
    rw [div_le_iff₀ hu_pos] at this; linarith
  have hxm_le : a / (a + (b + 1)) ≤ a / u := div_le_div_of_nonneg_left ha.le hu_pos (by unfold u; linarith)
  have hlo : 7 / (8 * v) ≤ c / v - p := by
    have : p * v + 7 / 8 ≤ c := by
      have : p * ((n : ℝ) - r) ≤ 1 / 8 := by nlinarith
      linarith
    rw [le_sub_iff_add_le, show 7 / (8 * v) + p = (p * v + 7 / 8) / v by field_simp; ring,
        div_le_div_iff₀ hv_pos hv_pos]
    nlinarith
  have hhi : c / v - p ≤ 1 / (8 * (u + 2)) := by
    have hmul : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1)) - a / u) ≤
        (h : ℝ) * (a / u) * (1 / (u + 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hxm_le (Nat.cast_nonneg _)) hzx hzx_nn (by positivity)
    have h1 : (h : ℝ) * (a / u) ≤ 1 / 8 := by
      have := mul_le_mul (show (h : ℝ) ≤ n by linarith) hx (by positivity) (Nat.cast_nonneg _)
      nlinarith
    have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ u + 2 by positivity)
    have heq : (1 / 8 : ℝ) / (u + 2) = 1 / (8 * (u + 2)) := by field_simp
    have hmul' : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1)) - a / u) ≤
        (h : ℝ) * (a / u) / (u + 2) := by rwa [mul_one_div] at hmul
    have hcv : c / v = c / (c + d) := rfl
    change 0 ≤ pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d at hge
    linarith only [hfi, hmul', h2, heq, hx, hxm_le, hge, hcv]
  have hcmp : 7 / (8 * v) ≤ 1 / (8 * (u + 2)) := hlo.trans hhi
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcmp
  have hmass : a + b + (r : ℝ) - 1 ≤ c + d := by
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [Nat.cast_one, add_sub_cancel_right]; linarith only [hcmp, hu_pos]
    · have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      have hlo2 : (1 - p * ((n : ℝ) - r)) / v ≤ c / v - p := by
        have hdiv := div_le_div_of_nonneg_right hcb hv_pos.le
        have heq : (p * v + 1 - p * ((n : ℝ) - r)) / v = (1 - p * ((n : ℝ) - r)) / v + p := by
          field_simp; ring
        linarith only [hdiv, heq]
      have hhi2 : c / v - p ≤ p * ((r : ℝ) - 1) / (u + 2) := by
        have hmul : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1)) - a / u) ≤
            (h : ℝ) * (a / u) * (1 / (u + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxm_le (Nat.cast_nonneg _)) hzx hzx_nn (by positivity)
        have h1 : (h : ℝ) * (a / u) ≤ p * ((r : ℝ) - 1) := by
          have hh_eq : (h : ℝ) = (r : ℝ) - 1 := by linarith
          rw [hh_eq]; nlinarith only [hx, hr1_pos]
        have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ u + 2 by positivity)
        have hmul' : (h : ℝ) * (a / (a + (b + 1))) * ((a + 1) / (a + 1 + (b + 1)) - a / u) ≤
            (h : ℝ) * (a / u) / (u + 2) := by rwa [mul_one_div] at hmul
        change 0 ≤ pullFirst h a (b + 1) c d - pullSecond h a (b + 1) c d at hge
        linarith only [hfi, hmul', h2, hx, hxm_le, hge]
      have hcmp2 := hlo2.trans hhi2
      rw [div_le_div_iff₀ hv_pos (by positivity)] at hcmp2
      have h8 : 8 * (p * ((r : ℝ) - 1)) ≤ 1 - p * ((n : ℝ) - r) := by nlinarith only [hnp, hr_le, hp]
      have : 8 * (u + 2) * (p * ((r : ℝ) - 1)) ≤ v * (p * ((r : ℝ) - 1)) := by
        nlinarith only [hcmp2, h8, hu_pos]
      have hv8 : 8 * (u + 2) ≤ v := le_of_mul_le_mul_right this (mul_pos hp hr1_pos)
      linarith only [hv8, hu_large, hr_le]
  exact hge.trans (raw_comparison r a b c d hr1 ha hb hc hd hmass)

-- ============================================================
-- Section 6: Shortfall monotonicity and the uniform 8*N*y ≤ 1 theorem
-- ============================================================

private lemma shortfall_mono_u (n j r : ℕ) (p t c d : ℝ)
    (hp : 0 < p) (hnp : 8 * (n : ℝ) * p ≤ 1) (ht : 0 < t)
    (hc : p * t + 1 ≤ c) (hd : 0 < d) (hcd : c + d = t + (j : ℝ))
    (hjr : j + r ≤ n) {u1 u2 : ℝ} (hu1 : 0 < u1) (hu12 : u1 ≤ u2) (hu2t : u2 ≤ t) :
    max (-(pullFirst r (p * u1) ((1 - p) * u1) c d - pullSecond r (p * u1) ((1 - p) * u1) c d)) 0 ≤
    max (-(pullFirst r (p * u2) ((1 - p) * u2) c d - pullSecond r (p * u2) ((1 - p) * u2) c d)) 0 := by
  induction r generalizing j c d u1 u2 with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    have hmean : ∀ u : ℝ, 0 < u → p * u / (p * u + (1 - p) * u) = p := fun u hu => by
      rw [show p * u + (1 - p) * u = u by ring]; field_simp
    rw [hmean u1 hu1, hmean u2 (hu1.trans_le hu12)]
  | succ r ih =>
    have hc_pos : 0 < c := by linarith [mul_pos hp ht]
    have hp1 : p < 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hf := sub_pos.mpr hp1
    let F := fun u : ℝ =>
      max (-(pullFirst (r + 1) (p * u) ((1 - p) * u) c d -
        pullSecond (r + 1) (p * u) ((1 - p) * u) c d)) 0
    have hstep_pos : ∀ u : ℝ, 0 < u → u ≤ t → 0 < F u →
        F u = c / (c + d) * max (-(pullFirst r (p * u) ((1 - p) * u) (c + 1) d -
                pullSecond r (p * u) ((1 - p) * u) (c + 1) d)) 0 +
              (1 - c / (c + d)) * max (-(pullFirst r (p * u) ((1 - p) * u) c (d + 1) -
                pullSecond r (p * u) ((1 - p) * u) c (d + 1))) 0 -
              p * max (pullFirst r (p * u + 1) ((1 - p) * u) c d -
                pullSecond r (p * u + 1) ((1 - p) * u) c d) 0 := by
      intro u hu _ hFu
      have hglt : pullFirst (r + 1) (p * u) ((1 - p) * u) c d -
          pullSecond (r + 1) (p * u) ((1 - p) * u) c d < 0 := by
        by_contra! hnn
        rw [show F u = 0 from max_eq_right (neg_nonpos.mpr hnn)] at hFu; linarith
      have hfail_lt : pullFirst r (p * u) ((1 - p) * u + 1) c d -
          pullSecond r (p * u) ((1 - p) * u + 1) c d < 0 := by
        by_contra! hnn
        have hcb : p * (c + d) + 1 - p * ((n : ℝ) - (r + 1 : ℕ)) ≤ c := by
          rw [hcd]; push_cast
          have : (j : ℝ) + ((r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hjr
          nlinarith
        have hws := weak_sign_all_masses n (r + 1) p (p * u) ((1 - p) * u) c d hp (by omega)
          (by omega) hnp (mul_pos hp hu) (mul_pos hf hu) (by linarith) hd
          (by rw [show p * u + (1 - p) * u = u by ring]; exact (show p * u / u = p by field_simp).le)
          (by linarith [mul_pos hp ht]) hcb hnn
        exact not_lt_of_ge hws hglt
      have hmean : p * u / (p * u + (1 - p) * u) = p := by field_simp; ring
      dsimp only [F]
      rw [max_eq_left (neg_pos.mpr hglt).le,
          symmetric_exchange r (p * u) ((1 - p) * u) c d (by linarith [mul_pos hp hu, mul_pos hf hu]) (by linarith)]
      dsimp only
      rw [max_eq_right hfail_lt.le, mul_zero, add_zero, hmean,
          swap_gap r (c + 1) d (p * u) ((1 - p) * u), swap_gap r c (d + 1) (p * u) ((1 - p) * u)]
      ring
    have hmono_on_pos : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ t → 0 < F u → 0 < F v → F u ≤ F v := by
      intro u v hu huv hvt hFu hFv
      rw [hstep_pos u hu (huv.trans hvt) hFu, hstep_pos v (hu.trans_le huv) hvt hFv]
      have h1 := ih (j + 1) (c + 1) d (by linarith) hd (by push_cast; linarith) (by omega) hu huv hvt
      have h2 := ih (j + 1) c (d + 1) hc (by positivity) (by push_cast; linarith) (by omega) hu huv hvt
      have h3 := matched_after_success r p u v c d hp hp1 hu huv (by linarith) hd
        (by
          have : (r : ℝ) + 1 ≤ n := by exact_mod_cast (show r + 1 ≤ n by omega)
          nlinarith)
      have hc0 : 0 ≤ c / (c + d) := div_nonneg (by linarith) (by linarith)
      have hc1 : 0 ≤ 1 - c / (c + d) := by rw [compl_mean c d (by linarith) hd]; positivity
      linarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left h2 hc1,
        mul_le_mul_of_nonneg_left (max_le_max_right 0 h3) hp.le]
    rcases eq_or_lt_of_le (show 0 ≤ F u1 from le_max_right _ _) with h0 | hpos1
    · change F u1 ≤ F u2; rw [← h0]; exact le_max_right _ _
    by_cases hall : ∀ u ∈ Icc u1 u2, 0 < F u
    · exact hmono_on_pos u1 u2 hu1 hu12 hu2t hpos1 (hall u2 ⟨hu12, le_rfl⟩)
    push Not at hall
    let Z := {u ∈ Icc u1 u2 | F u = 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨u, hu, hle⟩ := hall
      exact ⟨u, hu, le_antisymm hle (le_max_right _ _)⟩
    have hZ_bdd : BddBelow Z := ⟨u1, fun _ h => h.1.1⟩
    let u0 := sInf Z
    have hcont : ContinuousOn F (Icc u1 u2) := by
      refine ContinuousOn.sup (ContinuousOn.neg ?_) continuousOn_const
      exact (gap_continuous_u (r + 1) p c d hp hp1 (by linarith) hd).mono
        (fun u hu => hu1.trans_le hu.1)
    have hclosed : IsClosed Z := by
      have hpre : Z = Icc u1 u2 ∩ F ⁻¹' {0} := rfl
      rw [hpre]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hu0_mem : u0 ∈ Z := hclosed.csInf_mem hZ_ne hZ_bdd
    have hu1_lt : u1 < u0 := lt_of_le_of_ne hu0_mem.1.1 fun heq => by
      rw [← heq] at hu0_mem; linarith [hu0_mem.2]
    have hle_seq : ∀ u ∈ Ico u1 u0, F u1 ≤ F u := by
      intro u hu
      have hFu : 0 < F u := by
        rcases eq_or_lt_of_le (show 0 ≤ F u from le_max_right _ _) with h0 | hp'
        · have : u ∈ Z := ⟨⟨hu.1, hu.2.le.trans hu0_mem.1.2⟩, h0.symm⟩
          exact absurd (csInf_le hZ_bdd this) (not_le_of_gt hu.2)
        exact hp'
      exact hmono_on_pos u1 u hu1 hu.1 (hu.2.le.trans (hu0_mem.1.2.trans hu2t)) hpos1 hFu
    -- Take u → u0⁻ by continuity to get F u1 ≤ F u0 = 0, contradiction.
    have hlim : F u1 ≤ F u0 := by
      have hcl : u0 ∈ closure (Ico u1 u0) := by
        rw [closure_Ico hu1_lt.ne]; exact ⟨hu1_lt.le, le_rfl⟩
      have : (nhdsWithin u0 (Ico u1 u0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Filter.Tendsto F (nhdsWithin u0 (Ico u1 u0)) (nhds (F u0)) :=
        (hcont u0 hu0_mem.1).mono (fun u hu => ⟨hu.1, hu.2.le.trans hu0_mem.1.2⟩)
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hle_seq)
    linarith [hu0_mem.2]

private lemma rare_success (N : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a + b ≤ c + d) (he : c / (c + d) ≤ a / (a + b))
    (hr : 8 * (N : ℝ) * (c / (c + d)) ≤ 1) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  induction N generalizing a b c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    exact he
  | succ m ih =>
    let p := c / (c + d)
    let u := a + b
    let v := c + d
    have hp : 0 < p := by unfold p; positivity
    have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hf := sub_pos.mpr hp1
    have hu : 0 < u := add_pos ha hb
    have hv : 0 < v := add_pos hc hd
    have hpv : p * v = c := div_mul_cancel₀ _ hv.ne'
    have hfv : (1 - p) * v = d := by linarith
    have hpu_le : p * u ≤ a := (le_div_iff₀ hu).mp he
    have hfu_ge : b ≤ (1 - p) * u := by unfold u; linarith
    have hmono : pullFirst (m + 1) (p * u) ((1 - p) * u) (p * v) ((1 - p) * v) -
        pullSecond (m + 1) (p * u) ((1 - p) * u) (p * v) ((1 - p) * v) ≤
        pullFirst (m + 1) a b c d - pullSecond (m + 1) a b c d := by
      rw [hpv, hfv]
      exact monotone_gap (m + 1) (p * u) ((1 - p) * u) a b c d (by positivity) hb hc hd hpu_le hfu_ge
    suffices hdiag : 0 ≤ pullFirst (m + 1) (p * u) ((1 - p) * u) (p * v) ((1 - p) * v) -
        pullSecond (m + 1) (p * u) ((1 - p) * u) (p * v) ((1 - p) * v) by
      linarith
    have hih_fail : pullSecond m (p * u) ((1 - p) * u) (p * v) ((1 - p) * v + 1) ≤
        pullFirst m (p * u) ((1 - p) * u) (p * v) ((1 - p) * v + 1) := by
      apply ih (p * u) ((1 - p) * u) (p * v) ((1 - p) * v + 1) (by positivity) (by positivity) (by positivity) (by positivity)
      · linarith
      · rw [show p * u + (1 - p) * u = u by ring, show p * v + ((1 - p) * v + 1) = v + 1 by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        field_simp; nlinarith
      · have hmean : p * v / (p * v + ((1 - p) * v + 1)) ≤ p := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
        nlinarith
    have h1' := matched_after_success m p u v (p * v) ((1 - p) * v) hp hp1 hu hm
      (by positivity) (by positivity) (by
        have : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
        nlinarith)
    have h2 := shortfall_mono_u (m + 1) 1 m p v (p * v + 1) ((1 - p) * v) hp hr hv le_rfl
      (by positivity) (by push_cast; ring) (by omega) hu hm le_rfl
    have heq_diag : max (pullFirst m (p * v + 1) ((1 - p) * v) (p * v) ((1 - p) * v) -
          pullSecond m (p * v + 1) ((1 - p) * v) (p * v) ((1 - p) * v)) 0 =
        max (-(pullFirst m (p * v) ((1 - p) * v) (p * v + 1) ((1 - p) * v) -
          pullSecond m (p * v) ((1 - p) * v) (p * v + 1) ((1 - p) * v))) 0 := by
      rw [swap_gap m (p * v + 1) ((1 - p) * v) (p * v) ((1 - p) * v)]
    rw [symmetric_exchange m (p * u) ((1 - p) * u) (p * v) ((1 - p) * v) (by linarith [mul_pos hp hu, mul_pos hf hu]) (by linarith [mul_pos hp hv, mul_pos hf hv])]
    dsimp only
    rw [show p * u / (p * u + (1 - p) * u) = p by field_simp; ring,
        show p * v / (p * v + (1 - p) * v) = p by field_simp; ring,
        swap_gap m (p * v + 1) ((1 - p) * v) (p * u) ((1 - p) * u),
        swap_gap m (p * v) ((1 - p) * v + 1) (p * u) ((1 - p) * u),
        max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hih_fail)), mul_zero, add_zero]
    have hnn : 0 ≤ (1 - p) * max (pullFirst m (p * u) ((1 - p) * u + 1) (p * v) ((1 - p) * v) -
        pullSecond m (p * u) ((1 - p) * u + 1) (p * v) ((1 - p) * v)) 0 := by positivity
    have hdiff := sub_le_sub (max_le_max_right 0 h1') h2
    linarith [mul_nonneg hp.le (show 0 ≤ max (pullFirst m (p * u + 1) ((1 - p) * u) (p * v) ((1 - p) * v) -
          pullSecond m (p * u + 1) ((1 - p) * u) (p * v) ((1 - p) * v)) 0 -
        max (-(pullFirst m (p * u) ((1 - p) * u) (p * v + 1) ((1 - p) * v) -
          pullSecond m (p * u) ((1 - p) * u) (p * v + 1) ((1 - p) * v))) 0 by linarith [heq_diag])]

-- ============================================================
-- Uniform 8*N*y ≤ 1 theorem (closes 1/16 < (k+1)*y ≤ 1/8)
-- ============================================================

theorem rare_success_eight (N : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a + b ≤ c + d) (he : c / (c + d) ≤ a / (a + b))
    (hr : 8 * (N : ℝ) * (c / (c + d)) ≤ 1) :
    pullSecond N a b c d ≤ pullFirst N a b c d :=
  rare_success N a b c d ha hb hc hd hm he hr

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R2_H1_R1
