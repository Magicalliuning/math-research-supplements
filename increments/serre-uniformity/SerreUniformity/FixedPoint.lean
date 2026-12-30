import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-point enclosures for exponentials of square roots

For the rational CM table, twenty decimal places of π from Mathlib suffice.
We retain four guard digits in the fixed-point operations.  All divisions
in the verifier are natural divisions, with upper endpoints rounded out.
-/
open Real Finset
namespace SerreUniformity

def certScale : ℕ := 10 ^ 24
def piLo24 : ℕ := 3141592653589793238460000
def piHi24 : ℕ := 3141592653589793238470000

theorem pi_scaled_bounds :
    (piLo24 : ℝ) / (certScale : ℝ) ≤ π ∧ π ≤ (piHi24 : ℝ) / (certScale : ℝ) := by
  constructor
  · refine le_trans ?_ Real.pi_gt_d20.le
    norm_num [piLo24, certScale]
  · refine Real.pi_lt_d20.le.trans ?_
    norm_num [piHi24, certScale]

theorem div_floor_le_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

theorem real_le_div_ceil {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ (a + b - 1) / b * b := by
    have := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast hnat

/-- Degree-10 Taylor bounds for `exp y` when `0 ≤ y ≤ 1 / 2`. -/
theorem exp_taylor10_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (∑ k ∈ Finset.range 11, y ^ k / (k.factorial : ℝ)) ≤ Real.exp y ∧
      Real.exp y ≤ (∑ k ∈ Finset.range 11, y ^ k / (k.factorial : ℝ)) +
        2 * y ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) := by
  constructor
  · exact Real.sum_le_exp_of_nonneg hy0 11
  · have h := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; linarith) (n := 11) (by omega)
    have hle := (abs_le.1 h).2
    rw [abs_of_nonneg hy0] at hle
    have hcoef : ((11 : ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * 11) ≤ 2 / (Nat.factorial 11 : ℝ) := by
      have : (0 : ℝ) < (Nat.factorial 11 : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) this]
      norm_num
    have : y ^ 11 * (((11 : ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) ≤
        2 * y ^ 11 / (Nat.factorial 11 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg hy0 11)
      linarith
    linarith

def mulLo (S a b : ℕ) : ℕ := (a * b) / S
def mulHi (S a b : ℕ) : ℕ := (a * b + S - 1) / S

theorem mulLo_le {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : ℕ}
    (hx : (a : ℝ) / S ≤ x) (hy : (b : ℝ) / S ≤ y) :
    (mulLo S a b : ℝ) / S ≤ x * y := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : (mulLo S a b : ℝ) / S ≤ ((a : ℝ) / S) * ((b : ℝ) / S) := by
    dsimp [mulLo]
    have hfl := div_floor_le_real (a := a * b) hS
    rw [div_mul_div_comm, div_le_div_iff₀ hSR (mul_pos hSR hSR)]
    have : ((a * b / S : ℕ) : ℝ) * S ≤ (a : ℝ) * (b : ℝ) := by
      have := (le_div_iff₀ hSR).1 hfl
      push_cast at this; linarith
    nlinarith
  exact h1.trans (mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx))

theorem le_mulHi {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : ℕ}
    (_hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / S) (hy0 : 0 ≤ y) (hy : y ≤ (b : ℝ) / S) :
    x * y ≤ (mulHi S a b : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : ((a : ℝ) / S) * ((b : ℝ) / S) ≤ (mulHi S a b : ℝ) / S := by
    dsimp [mulHi]
    have hce := real_le_div_ceil (a := a * b) hS
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR]
    have : (a : ℝ) * (b : ℝ) ≤ (((a * b + S - 1) / S : ℕ) : ℝ) * S := by
      have := (div_le_iff₀ hSR).1 hce
      push_cast at this; linarith
    nlinarith
  exact (mul_le_mul hx hy hy0 (by positivity)).trans h1

def sqStepLo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => sqStepLo S k ((n * n) / S)

def sqStepHi (S : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => sqStepHi S k ((n * n + S - 1) / S)

theorem sqStepLo_le {S : ℕ} (hS : 0 < S) :
    ∀ (k : ℕ) (x : ℝ) (lo : ℕ), (lo : ℝ) / S ≤ x → (sqStepLo S k lo : ℝ) / S ≤ x ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => intro x lo hlo; simpa [sqStepLo] using hlo
  | succ k ih =>
    intro x lo hlo
    have hsq : ((lo * lo / S : ℕ) : ℝ) / S ≤ x ^ 2 := by
      rw [sq]; exact mulLo_le hS hlo hlo
    have hpow : (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ']
    simpa [sqStepLo, hpow] using ih (x ^ 2) ((lo * lo) / S) hsq

theorem le_sqStepHi {S : ℕ} (hS : 0 < S) :
    ∀ (k : ℕ) (x : ℝ) (hi : ℕ), 0 ≤ x → x ≤ (hi : ℝ) / S →
      x ^ (2 ^ k) ≤ (sqStepHi S k hi : ℝ) / S := by
  intro k
  induction k with
  | zero => intro x hi _ hhi; simpa [sqStepHi] using hhi
  | succ k ih =>
    intro x hi hx0 hhi
    have hsq : x ^ 2 ≤ (((hi * hi + S - 1) / S : ℕ) : ℝ) / S := by
      rw [sq]; exact le_mulHi hS hx0 hhi hx0 hhi
    have hpow : (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ']
    simpa [sqStepHi, hpow] using ih (x ^ 2) ((hi * hi + S - 1) / S) (sq_nonneg x) hsq

/-- Pure-`Nat` Horner lower bound for `∑_{k=0}^{10} (y/S)^k / k!` on scale `S`. -/
def hornerStepLo (S y k acc : ℕ) : ℕ := S + (y * acc) / (S * k)

def hornerLo (S y : ℕ) : ℕ :=
  ([10, 9, 8, 7, 6, 5, 4, 3, 2, 1] : List ℕ).foldl (fun acc k => hornerStepLo S y k acc) S

/-- Pure-`Nat` Horner upper bound for `∑_{k=0}^{10} (y/S)^k / k! + 2 (y/S)^11 / 11!` on scale `S`. -/
def hornerStepHi (S y k acc : ℕ) : ℕ := S + (y * acc + S * k - 1) / (S * k)

def hornerHi (S y : ℕ) : ℕ :=
  ([10, 9, 8, 7, 6, 5, 4, 3, 2, 1] : List ℕ).foldl (fun acc k => hornerStepHi S y k acc)
    (S + (2 * y + 10) / 11)

theorem hornerStepLo_le {S y k acc : ℕ} {val : ℝ} (hS : 0 < S) (hk : 0 < k)
    (hacc : (acc : ℝ) / S ≤ val) :
    (hornerStepLo S y k acc : ℝ) / S ≤ 1 + ((y : ℝ) / S) * val / (k : ℝ) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [hornerStepLo]
  push_cast
  rw [add_div, div_self hSR.ne']
  have h1 : ((y * acc / (S * k) : ℕ) : ℝ) / S ≤ ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ) := by
    have hfl := div_floor_le_real (a := y * acc) (b := S * k) (mul_pos hS hk)
    push_cast at hfl
    have hdiv := div_le_div_of_nonneg_right hfl hSR.le
    calc ((y * acc / (S * k) : ℕ) : ℝ) / S
        ≤ ((y : ℝ) * (acc : ℝ) / ((S : ℝ) * (k : ℝ))) / (S : ℝ) := hdiv
      _ = ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ) := by ring
  have h2 : ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ) ≤ ((y : ℝ) / S) * val / (k : ℝ) := by
    gcongr
  linarith

theorem le_hornerStepHi {S y k acc : ℕ} {val : ℝ} (hS : 0 < S) (hk : 0 < k)
    (hacc : val ≤ (acc : ℝ) / S) :
    1 + ((y : ℝ) / S) * val / (k : ℝ) ≤ (hornerStepHi S y k acc : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [hornerStepHi]
  push_cast
  rw [add_div, div_self hSR.ne']
  have h1 : ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ) ≤
      (((y * acc + S * k - 1) / (S * k) : ℕ) : ℝ) / S := by
    have hce := real_le_div_ceil (a := y * acc) (b := S * k) (mul_pos hS hk)
    push_cast at hce
    have hdiv := div_le_div_of_nonneg_right hce hSR.le
    calc ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ)
        = ((y : ℝ) * (acc : ℝ) / ((S : ℝ) * (k : ℝ))) / (S : ℝ) := by ring
      _ ≤ (((y * acc + S * k - 1) / (S * k) : ℕ) : ℝ) / S := hdiv
  have h2 : ((y : ℝ) / S) * val / (k : ℝ) ≤ ((y : ℝ) / S) * ((acc : ℝ) / S) / (k : ℝ) := by
    gcongr
  linarith

theorem hornerLo_le_taylor {S y : ℕ} (hS : 0 < S) :
    (hornerLo S y : ℝ) / S ≤ ∑ k ∈ Finset.range 11, ((y : ℝ) / S) ^ k / (k.factorial : ℝ) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  set t : ℝ := (y : ℝ) / S
  have h10 : (S : ℝ) / S ≤ 1 := by rw [div_self hSR.ne']
  have h9 := hornerStepLo_le (y := y) (k := 10) hS (by omega) h10
  have h8 := hornerStepLo_le (y := y) (k := 9) hS (by omega) h9
  have h7 := hornerStepLo_le (y := y) (k := 8) hS (by omega) h8
  have h6 := hornerStepLo_le (y := y) (k := 7) hS (by omega) h7
  have h5 := hornerStepLo_le (y := y) (k := 6) hS (by omega) h6
  have h4 := hornerStepLo_le (y := y) (k := 5) hS (by omega) h5
  have h3 := hornerStepLo_le (y := y) (k := 4) hS (by omega) h4
  have h2 := hornerStepLo_le (y := y) (k := 3) hS (by omega) h3
  have h1 := hornerStepLo_le (y := y) (k := 2) hS (by omega) h2
  have h0 := hornerStepLo_le (y := y) (k := 1) hS (by omega) h1
  have hrhs :
      1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * 1 / 10) / 9) / 8) / 7) / 6) / 5) / 4) / 3) / 2) / 1 =
      ∑ k ∈ Finset.range 11, t ^ k / (k.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  exact h0.trans hrhs.le

theorem taylor_le_hornerHi {S y : ℕ} (hS : 0 < S) :
    (∑ k ∈ Finset.range 11, ((y : ℝ) / S) ^ k / (k.factorial : ℝ)) +
        2 * ((y : ℝ) / S) ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) ≤
      (hornerHi S y : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  set t : ℝ := (y : ℝ) / S
  have h10 : 1 + 2 * t / 11 ≤ ((S + (2 * y + 10) / 11 : ℕ) : ℝ) / S := by
    push_cast
    rw [add_div, div_self hSR.ne']
    have hce := real_le_div_ceil (a := 2 * y) (b := 11) (by omega)
    have hdiv := div_le_div_of_nonneg_right hce hSR.le
    push_cast at hdiv
    have : 2 * t / 11 = (2 * (y : ℝ) / 11) / (S : ℝ) := by dsimp [t]; ring
    linarith
  have h9 := le_hornerStepHi (y := y) (k := 10) hS (by omega) h10
  have h8 := le_hornerStepHi (y := y) (k := 9) hS (by omega) h9
  have h7 := le_hornerStepHi (y := y) (k := 8) hS (by omega) h8
  have h6 := le_hornerStepHi (y := y) (k := 7) hS (by omega) h7
  have h5 := le_hornerStepHi (y := y) (k := 6) hS (by omega) h6
  have h4 := le_hornerStepHi (y := y) (k := 5) hS (by omega) h5
  have h3 := le_hornerStepHi (y := y) (k := 4) hS (by omega) h4
  have h2 := le_hornerStepHi (y := y) (k := 3) hS (by omega) h3
  have h1 := le_hornerStepHi (y := y) (k := 2) hS (by omega) h2
  have h0 := le_hornerStepHi (y := y) (k := 1) hS (by omega) h1
  have hlhs :
      1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + t * (1 + 2 * t / 11) / 10) / 9) / 8) / 7) / 6) / 5) / 4) / 3) / 2) / 1 =
      (∑ k ∈ Finset.range 11, t ^ k / (k.factorial : ℝ)) +
        2 * t ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  exact le_trans hlhs.ge h0

end SerreUniformity
