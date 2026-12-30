import Mathlib

/-! Deterministic estimates for the SU(2) buffered block test.
The geometric identification of the force, the plaquette product and
the conditional probability input is separate. -/
namespace WilsonPropagation

/-- Sine of the distance modulo the centre, using the scalar and
vector parts of two unit quaternions. -/
theorem sine_product {a b p q d : ℝ}
    (ha : a^2+p^2=1) (hb : b^2+q^2=1)
    (hd : |d| ≤ p*q) :
    1-(a*b-d)^2 ≤ (p+q)^2 := by
  have hab : |a*b| ≤ 1 := by
    rw [abs_mul]
    have h1 : |a| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg p]
    have h2 : |b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg q]
    simpa using mul_le_mul h1 h2 (abs_nonneg b) zero_le_one
  have hx : a*b*d ≤ p*q := calc
    _ ≤ |a*b*d| := le_abs_self _
    _ ≤ p*q := by rw [abs_mul]; simpa using mul_le_mul hab hd (abs_nonneg _) zero_le_one
  have he : (a*b)^2 = (1-p^2)*(1-q^2) := by
    rw [mul_pow,show a^2=1-p^2 by linarith,show b^2=1-q^2 by linarith]
  nlinarith only [he,hx,sq_nonneg d,sq_nonneg (p*q)]

/-- At a tangential link, the four transverse staples and the incoming
normal staple leave at most this much unbalanced force. -/
theorem layer {F V F' V' δ : ℝ} (hv : 0 ≤ V)
    (force : V' ≤ V+4*F+δ) (cube : F' ≤ F+4*V') :
    4*F'+V'+δ ≤ 18*(4*F+V+δ) := by
  linarith

/-- Layers are indexed from the observed core towards the outside. -/
theorem propagate (F V : ℕ → ℝ) (n : ℕ) {δ : ℝ}
    (coreF : F 0 ≤ δ) (coreV : V 0 ≤ δ)
    (hv : ∀ i < n, 0 ≤ V i)
    (force : ∀ i < n, V (i+1) ≤ V i+4*F i+δ)
    (cube : ∀ i < n, F (i+1) ≤ F i+4*V (i+1)) :
    4*F n+V n+δ ≤ 18^n*(6*δ) := by
  induction n with
  | zero => rw [pow_zero]; linarith
  | succ n ih =>
    have prev := ih (fun i hi => hv i (by omega)) (fun i hi => force i (by omega))
      (fun i hi => cube i (by omega))
    have step := layer (hv n (by omega)) (force n (by omega)) (cube n (by omega))
    rw [pow_succ',mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left prev (by norm_num))

theorem forced_defect (F V : ℕ → ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (coreF : F 0 ≤ δ) (coreV : V 0 ≤ δ)
    (hv : ∀ i, 0 ≤ V i)
    (cube : ∀ i < n, F (i+1) ≤ F i+4*V (i+1))
    (outer : 2*18^n*δ ≤ F n) :
    ∃ i < n, V i+4*F i+δ < V (i+1) := by
  by_contra! h
  have hh := propagate F V n coreF coreV (fun i _ => hv i) h cube
  linarith [hv n,show 0 < (18:ℝ)^n*δ by positivity]

/-- If g is the magnitude of the tangential gradient of a single
linear tilt on the unit sphere, g² = s² - x². -/
theorem tilt_loss {s x g δ : ℝ} (hs : s ≤ 6) (hx : x ≤ s)
    (hg : g^2 = s^2-x^2) (hd : 0 ≤ δ) (h : δ ≤ g) :
    δ^2 / 12 ≤ s-x := by
  nlinarith only [hg, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 12-(s+x) by linarith),
    pow_le_pow_left₀ hd h 2]

end WilsonPropagation

#print axioms WilsonPropagation.sine_product
#print axioms WilsonPropagation.layer
#print axioms WilsonPropagation.propagate
#print axioms WilsonPropagation.forced_defect
#print axioms WilsonPropagation.tilt_loss
