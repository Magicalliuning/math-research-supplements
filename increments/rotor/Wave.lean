import Spectrum

/-!
# Integer stencils for the half-plane harmonic measure
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace RotorSpectrum
open OMA.S_oeis_a402155 RotorMoment Real intervalIntegral

def wave {K : Type} [CommRing K] (f : ℤ → K) : ℕ → ℤ → K
  | 0, x => 2 * f x
  | 1, x => 2 * f x - f (x+1) - f (x-1)
  | k+2, x => 2*wave f (k+1) x - wave f (k+1) (x+1) -
      wave f (k+1) (x-1) - 4*wave f k x

lemma wave_linear {K : Type} [CommRing K] (f g : ℤ → K) (a b : K) (k : ℕ) (x : ℤ) :
    wave (fun i => a*f i + b*g i) k x = a*wave f k x + b*wave g k x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => rw [wave,wave,wave];ring
  | one => rw [wave,wave,wave];ring
  | more k ih jh =>
    rw [wave,jh,jh,jh,ih,wave.eq_3 f x k,wave.eq_3 g x k]
    ring

lemma cast_wave (f : ℤ → ℤ) (k : ℕ) (x : ℤ) :
    ((wave f k x : ℤ):ℝ) = wave (fun i => (f i:ℝ)) k x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => simp [wave]
  | one => simp [wave]
  | more k ih jh =>
    rw [wave,wave.eq_3 _ x k]
    push_cast
    rw [jh,jh,jh,ih]

lemma wave_vanish {K : Type} [CommRing K] (c : K) (k : ℕ) (x : ℤ) :
    wave (fun _ => c) (2*k+1) x = 0 := by
  have const (m : ℕ) (a b : ℤ) : wave (fun _ => c) m a = wave (fun _ => c) m b := by
    induction m using Nat.twoStepInduction generalizing a b with
    | zero => rfl
    | one => rfl
    | more m ih jh =>
      rw [wave,wave.eq_3 _ b m,jh a b,jh (a+1) (b+1),jh (a-1) (b-1),ih a b]
  induction k with
  | zero => norm_num [wave]; ring
  | succ k ih =>
    rw [show 2*k.succ+1=2*k+1+2 by omega,wave,ih,const _ (x+1) x,const _ (x-1) x]
    ring

def D (i : ℤ) : ℤ :=
  (if i=0 then 4 else 0) - (if i+1=0 then 1 else 0) - (if i-1=0 then 1 else 0)

lemma cos_int (i : ℤ) :
    (∫ t in (0:ℝ)..π, cos (i*t)) = if i=0 then π else 0 := by
  by_cases hi : i = 0
  · simp [hi]
  rw [if_neg hi, integral_comp_mul_left cos (by exact_mod_cast hi : (i:ℝ)≠0),integral_cos]
  simp [sin_int_mul_pi]

lemma trig_pair (i : ℤ) (t : ℝ) :
    cos (((i+1:ℤ):ℝ)*t) + cos (((i-1:ℤ):ℝ)*t) = 2*cos (i*t)*cos t := by
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul] using cos_rel (i*t) t

lemma trig_base (i : ℤ) :
    π*((D i:ℝ) - 2*q i) = ∫ t in (0:ℝ)..π, 2*root t*cos (i*t) := by
  have eq : (fun t => 2*root t*cos (i*t)) =
      fun t => (4:ℝ)*cos (i*t) - cos (((i+1:ℤ):ℝ)*t) - cos (((i-1:ℤ):ℝ)*t)
        - 2*mode i t := by
    funext t; unfold mode
    linear_combination trig_pair i t
  rw [eq,integral_sub,integral_sub,integral_sub,integral_const_mul,integral_const_mul,
      cos_int,cos_int,cos_int]
  · rw [show q i = (1/π)*∫ t in (0:ℝ)..π, mode i t by rfl]
    unfold D
    push_cast
    split_ifs <;> field_simp <;> ring
  all_goals apply Continuous.intervalIntegrable; try simp only [mode,root]
  all_goals fun_prop

def modeQ (k : ℕ) (i : ℤ) (t : ℝ) := Q k (cos t) * (2 * root t * cos (i*t))

lemma modeQ_int (k : ℕ) (i : ℤ) :
    IntervalIntegrable (modeQ k i) MeasureTheory.volume 0 π := by
  have h := continuousQ k
  apply Continuous.intervalIntegrable
  unfold modeQ root
  fun_prop

lemma spectral (k : ℕ) (i : ℤ) :
    π * (((wave D k i : ℤ) : ℝ) - 2*wave q k i) = ∫ t in (0:ℝ)..π, modeQ k i t := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    simp only [wave,modeQ,Q]
    rw [integral_const_mul,← trig_base]
    push_cast
    ring
  | one =>
    have eq : modeQ 1 i = fun t => 2*(2 * root t * cos (i*t)) -
        2 * root t * cos (((i+1:ℤ):ℝ)*t) - 2 * root t * cos (((i-1:ℤ):ℝ)*t) := by
      funext t
      simp only [modeQ,Q]
      linear_combination (2 * root t) * trig_pair i t
    rw [eq, integral_sub,integral_sub,integral_const_mul (2:ℝ),
      ← trig_base,← trig_base,← trig_base,wave,wave]
    · push_cast
      ring
    all_goals apply Continuous.intervalIntegrable; unfold root; fun_prop
  | more k ih jh =>
    have eq : modeQ (k+2) i = fun t => 2*modeQ (k+1) i t -
        modeQ (k+1) (i+1) t - modeQ (k+1) (i-1) t - 4*modeQ k i t := by
      funext t
      unfold modeQ
      rw [Q]
      linear_combination (2 * root t * Q (k+1) (cos t)) * trig_pair i t
    have c := (modeQ_int (k+1) i).const_mul (2:ℝ)
    have d := c.sub (modeQ_int (k+1) (i+1))
    have e := d.sub (modeQ_int (k+1) (i-1))
    rw [eq,integral_sub e ((modeQ_int k i).const_mul 4),
      integral_sub d (modeQ_int _ _),integral_sub c (modeQ_int _ _),
      integral_const_mul,integral_const_mul,
      ← jh,← jh,← jh,← ih,wave.eq_3 D i k,wave.eq_3 q i k]
    push_cast
    ring

theorem center (k : ℕ) :
    π * (((wave D k 0 : ℤ) : ℝ) - 2*wave q k 0) =
      2 * ∫ t in (0:ℝ)..π, Q k (cos t) * root t := by
  rw [spectral, ← integral_const_mul]
  apply integral_congr
  intro t _
  simp [modeQ]
  ring

theorem first : π * (3-2*(q 0-q 1)) = 8 := by
  have h := center 1
  rw [first_moment] at h
  have neg : q (-1) = q 1 := by simp [q]
  norm_num [wave,D,neg] at h
  linarith

theorem odd_constraint (k : ℕ) (hk : 0 < k) :
    (2*(k:ℝ)+1)*(((wave D (2*k+1) 0 : ℤ) : ℝ) - 2*wave q (2*k+1) 0) =
      2^(2*k+1)*(-1)^k*(3-2*(q 0-q 1)) := by
  apply mul_left_cancel₀ pi_ne_zero
  have h := center (2*k+1)
  have g := odd_moment k hk
  linear_combination (2*(k:ℝ)+1)*h + 2*g - (2:ℝ)^(2*k+1)*(-1)^k*first

end RotorSpectrum
end
#print axioms RotorSpectrum.odd_constraint
