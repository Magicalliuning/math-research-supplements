import DiscLaw

/-! An exact support estimate at three boundary points, for a real
coefficient. Only the ambient unit disk is needed for the lower bound. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace AreaChart.Disc

def remainder (n : ℕ) (z w : ℂ) :=
  z^n - w^n - n * w^(n-1)*(z-w)

theorem jet (n : ℕ) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖remainder n z w‖ ≤ pairs n * ‖z-w‖^2 := by
  induction n with
  | zero => simp [remainder,pairs]
  | succ n ih =>
    have he : remainder (n+1) z w =
        w * remainder n z w + (z-w)*(z^n-w^n) := by
      cases n with
      | zero => simp [remainder]
      | succ k =>
        simp only [remainder,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
        ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 1 * (pairs n * ‖z-w‖^2) + ‖z-w‖ * (n*‖z-w‖) :=
        add_le_add (mul_le_mul hw ih (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (diff_power n hz hw) (norm_nonneg _))
      _ = _ := by unfold pairs; rw [Nat.cast_succ]; ring

lemma disk (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re^2 + z.im^2 ≤ 1 := by
  have h : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  nlinarith

lemma re22 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (z^22).re ≤ 484 * (z.re+1) := by
  have ht := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (jet 22 hz (by simp : ‖(-1:ℂ)‖ ≤ 1)))
  rw [remainder,Complex.sq_norm,Complex.normSq_apply] at ht
  norm_num [pairs,Complex.sub_re,Complex.sub_im] at ht
  nlinarith [disk z hz]

lemma im22 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    462 * z.im + 22*z.re - (z^22).im ≤ 462 := by
  have ht := (neg_le_abs _).trans
    ((Complex.abs_im_le_norm _).trans (jet 22 hz (by simp : ‖Complex.I‖ ≤ 1)))
  have h1 : Complex.I^21 = Complex.I := by
    rw [show (21:ℕ) = 4*5+1 by rfl,pow_add,pow_mul,Complex.I_pow_four]
    simp
  have h2 : Complex.I^22 = -1 := by rw [pow_succ,h1,Complex.I_mul_I]
  rw [remainder,h2,show (22:ℕ)-1=21 by rfl,h1,Complex.sq_norm,Complex.normSq_apply] at ht
  norm_num [pairs,Complex.sub_re,Complex.sub_im,Complex.mul_im] at ht
  nlinarith [disk z hz]

def realChart (a : ℝ) := chart (mono (a:ℂ) 22)

lemma coordinates (a : ℝ) (z : ℂ) :
    (realChart a z).re = z.re+a*(z^22).re ∧
    (realChart a z).im = z.im-a*(z^22).im := by
  simp [realChart,chart,mono,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

theorem left (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/500) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    -1+a ≤ (realChart a z).re := by
  rw [(coordinates a z).1]
  have h : -z.re ≤ 1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hz)
  nlinarith [mul_le_mul_of_nonneg_left (re22 hz) ha.le,
    mul_nonneg (by linarith : 0 ≤ 1-484*a) (by linarith : 0 ≤ z.re+1)]

theorem high (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/500) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hx : a < (realChart a z).re) :
    (realChart a z).im < 1 := by
  rw [(coordinates a z).1] at hx
  rw [(coordinates a z).2]
  have hx' : z.re > 0 := by
    have h := (Complex.re_le_norm _).trans (power_le 22 hz)
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have hy : z.im ≤ 1 := (Complex.im_le_norm _).trans hz
  nlinarith [mul_le_mul_of_nonneg_left (im22 hz) ha.le,
    mul_nonneg (by linarith : 0 ≤ 1-462*a) (by linarith : 0 ≤ 1-z.im),
    mul_pos ha hx']

theorem low (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/500) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hx : a < (realChart a z).re) :
    -1 < (realChart a z).im := by
  have he : realChart a (conj z) = conj (realChart a z) := by
    simp [realChart,chart,mono]
  have hh : a < (realChart a (conj z)).re := by rwa [he,Complex.conj_re]
  have h := high a ha hb (by simpa using hz : ‖conj z‖ ≤ 1) hh
  rw [he,Complex.conj_im] at h
  linarith

#print axioms jet
#print axioms left
#print axioms high
#print axioms low
end AreaChart.Disc
