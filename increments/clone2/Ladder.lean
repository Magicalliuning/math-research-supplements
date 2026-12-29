import Quartic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Polynomial refinement of the fourth-degree test, and its feasible lower trial. -/
noncomputable section
namespace Clone2.Quartic

def remn (s x r : ℝ) := 1-r*(s-x)
def trialCoeff (s x r : ℝ) := (s+x-1+(x-2)*(x+1)*r)/((s-2)*(s+1))
def low (s x r : ℝ) := den s * (2*trialCoeff s x r - (s-x)*trialCoeff s x r ^ 2)

def refineAt (s x r : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => refineAt s x r n + remn s x (refineAt s x r n) / s

theorem response_residual {s : ℝ} (hs : 2 < s) (x r : ℝ) :
    1-(s-x)*trialCoeff s x r = (x-2)*(x+1)*remn s x r/((s-2)*(s+1)) := by
  have h1 : s-2 ≠ 0 := by linarith
  have h2 : s+1 ≠ 0 := by linarith
  unfold trialCoeff remn
  field_simp
  ring

theorem gap_exact {s : ℝ} (hs : 2 < s) (x r : ℝ) :
    (s-2)*(num s r x - low s x r) = loss x * remn s x r ^ 2 := by
  have h1 : s-2 ≠ 0 := by linarith
  have h2 : s+1 ≠ 0 := by linarith
  unfold low num trialCoeff den loss remn
  field_simp
  ring

theorem lower_le {s x : ℝ} (hs : 2 < s) (hx : x ≤ 2) (r : ℝ) :
    low s x r ≤ den s/(s-x) := by
  have hd : 0 ≤ den s := mul_nonneg (by linarith) (sq_nonneg _)
  rw [le_div_iff₀ (show 0 < s-x by linarith),low]
  linarith only [mul_nonneg hd (sq_nonneg (1-(s-x)*trialCoeff s x r))]

theorem residual_power {s : ℝ} (hs : 2 < s) (x r : ℝ) (n : ℕ) :
    remn s x (refineAt s x r n) = (x/s)^n * remn s x r := by
  have h0 : s ≠ 0 := by linarith
  induction n with
  | zero => simp [refineAt]
  | succ n ih =>
    rw [refineAt,pow_succ',mul_assoc,← ih]
    unfold remn
    field_simp
    ring

theorem gap_power {s : ℝ} (hs : 2 < s) (x r : ℝ) (n : ℕ) :
    num s (refineAt s x r n) x - low s x (refineAt s x r n) =
      (x/s)^(2*n) * (num s r x - low s x r) := by
  apply mul_left_cancel₀ (show s-2 ≠ 0 by linarith)
  rw [gap_exact hs,residual_power hs,mul_left_comm (s-2),gap_exact hs,mul_comm 2 n,pow_mul]
  ring

theorem gap_rate {s x : ℝ} (hs : 2 < s) (hl : -2 ≤ x) (hu : x ≤ 2) (r : ℝ) (n : ℕ) :
    num s (refineAt s x r n) x - low s x (refineAt s x r n) ≤
      (2/s)^(2*n)*(num s r x-low s x r) := by
  rw [gap_power hs]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((lower_le hs hu r).trans (bound hs hu r)))
  rw [pow_mul,pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  rw [div_pow,div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

variable {I : Type} [Fintype I] (s endpoint : ℝ) (x w : I → ℝ) (r : ℝ)

def trueCost := (endpoint-s)*den s + ∑ i,w i*(den s/(s-x i))

def upperCost (n : ℕ) := (endpoint-s)*den s +
  ∑ i, w i * num s (refineAt s (x i) r n) (x i)

def lowerCost (n : ℕ) := (endpoint-s)*den s +
  ∑ i, w i * low s (x i) (refineAt s (x i) r n)

theorem level_zero : upperCost s endpoint x w r 0 = (spectral s endpoint x w).cost r := by
  simp only [upperCost,refineAt,formula]

theorem enclosure (hs : 2 < s) (hu : ∀ i, x i ≤ 2) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    lowerCost s endpoint x w r n ≤ trueCost s endpoint x w ∧
    trueCost s endpoint x w ≤ upperCost s endpoint x w r n := by
  constructor
  · exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (lower_le hs (hu i) _) (hw i))
  · exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bound hs (hu i) _) (hw i))

theorem rate (hs : 2 < s) (hl : ∀ i, -2 ≤ x i) (hu : ∀ i, x i ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    upperCost s endpoint x w r n - lowerCost s endpoint x w r n ≤
    (2/s)^(2*n) * (upperCost s endpoint x w r 0-lowerCost s endpoint x w r 0) := by
  simp only [upperCost,lowerCost,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    ← mul_sub,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm ((2/s)^(2*n))]
  exact mul_le_mul_of_nonneg_left (gap_rate hs (hl i) (hu i) r n) (hw i)

theorem exact_test (hs : 2 < s) (hl : ∀ i, -2 ≤ x i) (hu : ∀ i, x i ≤ 2)
    (hw : ∀ i, 0 ≤ w i) :
    trueCost s endpoint x w ≤ 0 ↔ ∀ n, lowerCost s endpoint x w r n ≤ 0 := by
  constructor
  · exact fun h n => (enclosure s endpoint x w r hs hu hw n).1.trans h
  · intro h
    by_contra! hpos
    let D := upperCost s endpoint x w r 0 - lowerCost s endpoint x w r 0
    have hb : 1 < (s/2)^2 := by nlinarith
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D / trueCost s endpoint x w) hb
    rw [div_lt_iff₀ hpos,← pow_mul] at hn
    have he := rate s endpoint x w r hs hl hu hw n
    have hh := (enclosure s endpoint x w r hs hu hw n).2
    have hp : 0 < s/2 := by linarith
    have hm : trueCost s endpoint x w ≤ (2/s)^(2*n)*D :=
      le_trans (by linarith only [hh,h n]) he
    have hz := mul_le_mul_of_nonneg_left hm (pow_pos hp (2*n)).le
    rw [← mul_assoc,← mul_pow,show s/2*(2/s) = 1 by field_simp,one_pow,one_mul] at hz
    exact hn.not_ge hz

end Clone2.Quartic
