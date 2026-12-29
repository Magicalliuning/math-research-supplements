import Wave
import Parity
/-!
# Arithmetic constraints forced by exact resets
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace RotorSpectrum
open OMA.S_oeis_a402155 RotorCycles Finset

/-- For any fixed stencil the response to discrepancy differences is bounded. -/
lemma wave_bounded (f : ℕ → ℤ → ℝ)
    (h : ∀ i, ∃ b, ∀ n, |f n i| ≤ b) (k : ℕ) (x : ℤ) :
    ∃ b : ℝ, ∀ n, |wave (f n) k x| ≤ b := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero =>
    obtain ⟨b,hb⟩ := h x
    refine ⟨2*b,fun n => ?_⟩
    rw [wave,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hb n) (by norm_num)
  | one =>
    obtain ⟨a,ha⟩ := h x
    obtain ⟨b,hb⟩ := h (x+1)
    obtain ⟨c,hc⟩ := h (x-1)
    refine ⟨2*a+b+c,fun n => ?_⟩
    rw [wave,abs_le]
    have h1 := abs_le.mp (ha n)
    have h2 := abs_le.mp (hb n)
    have h3 := abs_le.mp (hc n)
    constructor <;> linarith
  | more k ih jh =>
    obtain ⟨a,ha⟩ := jh x
    obtain ⟨b,hb⟩ := jh (x+1)
    obtain ⟨c,hc⟩ := jh (x-1)
    obtain ⟨d,hd⟩ := ih x
    refine ⟨2*a+b+c+4*d,fun n => ?_⟩
    rw [wave,abs_le]
    have h1 := abs_le.mp (ha n)
    have h2 := abs_le.mp (hb n)
    have h3 := abs_le.mp (hc n)
    have h4 := abs_le.mp (hd n)
    constructor <;> linarith

def profile (n : ℕ) (i : ℤ) : ℤ := c n i
def diff (n : ℕ) (i : ℤ) : ℝ :=
  ((c n i:ℝ)-n*q i) - ((c n 0:ℝ)-n*q 0)
def clock (n : ℕ) : ℤ := 3*n - 2*(profile n 0-profile n 1)
def stencil (k n : ℕ) : ℤ :=
  (2*k+1:ℤ)*((n:ℤ)*wave D (2*k+1) 0 - 2*wave (profile n) (2*k+1) 0) -
    2^(2*k+1)*(-1)^k * clock n

lemma add_stencil (k : ℕ) : linearOnProfiles (stencil k) := by
  intro n m hnm
  have pair : profile (n+m) = fun i => (1:ℤ)*profile n i + 1*profile m i := by
    funext i
    simp only [profile,one_mul]
    exact hnm i
  unfold stencil clock
  rw [pair,wave_linear,Nat.cast_add]
  ring

lemma wave_diff (n k : ℕ) :
    wave (diff n) (2*k+1) 0 =
    ((wave (profile n) (2*k+1) 0:ℤ):ℝ) - n*wave q (2*k+1) 0 := by
  let f (i : ℤ) : ℝ := (profile n i:ℝ)
  let g (i : ℤ) : ℝ := 1*f i + (-(n:ℝ))*q i
  let r := (c n 0:ℝ)-n*q 0
  have a : diff n = fun i => 1*g i + (-1:ℝ)*r := by
    funext i
    simp only [diff,g,f,r,profile,Int.cast_natCast]
    ring
  rw [a,wave_linear g (fun _ => r),wave_vanish,cast_wave]
  unfold g
  rw [wave_linear]
  dsimp [f]
  ring

lemma stencil_real (n k : ℕ) (hk : 0 < k) :
    (stencil k n:ℝ) =
      (-2*(2*k+1:ℝ))*wave (diff n) (2*k+1) 0 -
      (2*2^(2*k+1)*(-1)^k:ℝ)*diff n 1 := by
  rw [wave_diff]
  unfold stencil clock diff profile
  push_cast
  linear_combination (n:ℝ) * odd_constraint k hk

theorem bounded_stencil (h : Dipoles) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℤ, ∀ n, |stencil k n| ≤ b := by
  let c : ℝ := -2*(2*k+1:ℝ)
  let d : ℝ := 2*2^(2*k+1)*(-1)^k
  obtain ⟨a,ha⟩ := wave_bounded diff h (2*k+1) 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨l,hl⟩ := exists_int_gt (|c| * a + |d| * b)
  refine ⟨l,fun n => ?_⟩
  have e : |(stencil k n:ℝ)| ≤ (l:ℝ) := by
    rw [stencil_real n k hk]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,abs_mul d]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ha n) (abs_nonneg c))
      (mul_le_mul_of_nonneg_left (hb n) (abs_nonneg d))).trans hl.le
  exact_mod_cast e

lemma odd_dvd (k n : ℕ) (h : stencil k n = 0) : ((2*k+1:ℕ):ℤ) ∣ clock n := by
  let r := 2*k+1
  have hr : Odd r := ⟨k,rfl⟩
  have hy : (r:ℤ) ∣ (2:ℤ)^r*(-1)^k*clock n := by
    refine ⟨n*wave D r 0-2*wave (profile n) r 0,?_⟩
    dsimp [r]
    exact (sub_eq_zero.mp h).symm
  apply Int.natAbs_dvd_natAbs.mp
  have g := Int.natAbs_dvd_natAbs.mpr hy
  simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_one,one_pow,mul_one] at g ⊢
  exact (hr.coprime_two_right.pow_right r).dvd_of_dvd_mul_left g

theorem reset_mod (h : Dipoles) (r : ℕ) (hr : Odd r) :
    ∃ F : Finset (ℤ × ℤ), ∀ (n : ℕ) (z : ZTable), Balanced n z → quiet F z →
        (r:ℤ) ∣ clock n := by
  obtain ⟨k,rfl⟩ := hr
  by_cases hk : k=0
  · subst k; exact ⟨∅, fun _ _ _ _ => by simp⟩
  obtain ⟨b,hb⟩ := bounded_stencil h k (by omega)
  obtain ⟨F,hf⟩ := rigid _ (add_stencil k) b hb
  exact ⟨F,fun n z hz hq => odd_dvd k n (hf n z hz hq)⟩

end RotorSpectrum
end
#print axioms RotorSpectrum.stencil_real
#print axioms RotorSpectrum.reset_mod
