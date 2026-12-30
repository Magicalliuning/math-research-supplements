import Mathlib.Data.Nat.Choose.Sum
import GeometricProbe

noncomputable section
namespace Clone2.Geometric

def sqMass (x : ℝ) := 4-3*x^4

theorem killed {k n : ℕ} (hk : k ≤ n) (x : ℝ) :
    delta (n+1) (fun t => sqMass t ^ k) x = 0 := by
  let a := fun i : ℕ => (-3:ℝ)^i * 4^(k-i) * k.choose i
  have he : (fun t => sqMass t ^ k) =
      (fun t : ℝ => ∑ i ∈ Finset.range (k+1), a i * (t^4)^i) := by
    funext t
    rw [sqMass,show 4-3*t^4 = -3*t^4+4 by ring,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    unfold a
    rw [mul_pow]
    ring
  rw [he,delta_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [delta_scale,annihilate (show i < n+1 by omega),mul_zero]

def even (k : ℕ) (x : ℝ) := 10 * sqMass x ^ k
def odd (k : ℕ) (x : ℝ) := 8 * sqMass x ^ k + 2 * sqMass x ^ (k+1)
def payoff (x : ℝ) := 35/128 + (3/128)*x^2
def inv (a x : ℝ) := 1/(a+3*x^4)
def schur (s x : ℝ) := (2*s^2+10*s+8)*inv (s^2-4) x + (-2)

theorem split_values (s x : ℝ) (hs : 2 < s) :
    schur s x = (10*s+8+2*sqMass x)/(s^2-sqMass x) := by
  have hn : 0 < s^2-4+3*x^4 := by nlinarith [sq_nonneg (x^2)]
  unfold schur inv sqMass
  rw [show s^2-(4-3*x^4) = s^2-4+3*x^4 by ring]
  field_simp
  ring

theorem inverse_sign (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 < x) :
    0 < delta n (inv a) x ∧
    (a+3*x^4*q^(n+1))*delta n (inv a) (x/2) =
      q^n*(a+3*x^4)*delta n (inv a) x := by
  induction n generalizing x with
  | zero =>
    rw [delta,delta]
    constructor
    · unfold inv; positivity
    · unfold inv q
      norm_num
      field_simp
      ring
  | succ n ih =>
    have h (t : ℝ) (ht : 0 < t) :
        (a+3*t^4*q^(n+1))*delta (n+1) (inv a) t =
        q^n*(3*t^4)*(1-q^(n+1))*delta n (inv a) t := by
      rw [delta]
      linarith only [(ih t ht).2]
    have hp : 0 < q := qpos
    have h0 : 0 < a+3*x^4*q^(n+1) := by positivity
    have hq : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hp.le qsmall (Nat.succ_ne_zero n))
    constructor
    · apply pos_of_mul_pos_right _ h0.le
      rw [h x hx]
      have hd := (ih x hx).1
      positivity
    · apply (mul_left_cancel₀ h0.ne')
      have he := h (x/2) (by linarith)
      have hz : (x/2)^4 = x^4*q := by unfold q;ring
      rw [hz,show a+3*(x^4*q)*q^(n+1) = a+3*x^4*q^(n+2) by ring] at he
      rw [he]
      have er := congrArg (fun y : ℝ => (q^n*(3*x^4*q)*(1-q^(n+1))) * y) (ih x hx).2
      have es := congrArg (fun y : ℝ => q^(n+1)*(a+3*x^4)*y) (h x hx)
      simp only [pow_succ] at er es ⊢
      linarith only [er,es]

theorem separation (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (∀ k ≤ n, law n true (even k) x = law n false (even k) x) ∧
    (∀ k < n, law n true (odd k) x = law n false (odd k) x) ∧
    law n true payoff x < law n false payoff x ∧
    ∀ s : ℝ, 2 < s → law n false (schur s) x < law n true (schur s) x := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    unfold even
    rw [← sub_eq_zero,gap,delta_scale,killed hk,mul_zero,zero_div]
  · intro k hk
    unfold odd
    rw [← sub_eq_zero,gap,delta_add,delta_scale,delta_scale,killed hk.le,killed hk]
    ring
  · suffices law n true payoff x - law n false payoff x < 0 by linarith
    rw [gap]
    apply div_neg_of_neg_of_pos _ (norm_pos n)
    unfold payoff
    rw [delta_add,delta_constant,zero_add,delta_scale]
    exact mul_neg_of_pos_of_neg (by norm_num) (strict_square n hx)
  · intro s hs
    rw [← sub_pos,gap]
    apply div_pos _ (norm_pos n)
    unfold schur
    rw [delta_add,delta_constant,add_zero,delta_scale]
    exact mul_pos (by nlinarith) (inverse_sign (n+1) (by nlinarith : 0 < s^2-4) x hx).1

end Clone2.Geometric
