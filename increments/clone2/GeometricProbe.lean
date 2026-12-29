import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A geometric difference operator and a pair of finite probability laws.
The scale parameter is a cosine, and its fourth power is the moment variable. -/
noncomputable section
namespace Clone2.Geometric

def q : ℝ := 1/16
theorem qpos : 0 < q := by norm_num [q]
theorem qsmall : q < 1 := by norm_num [q]

def delta : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n+1, f, x => delta n f (x/2) - q^n*delta n f x

def norm : ℕ → ℝ
  | 0 => 1
  | n+1 => (1+q^(n+1))*norm n

/-- At level n the predicates have n+1 geometric differences. -/
def law : ℕ → Bool → (ℝ → ℝ) → ℝ → ℝ
  | 0, p, f, x => if p then f (x/2) else f x
  | n+1, p, f, x =>
    (law n p f (x/2) + q^(n+1)*law n (!p) f x)/(1+q^(n+1))

theorem norm_pos (n : ℕ) : 0 < norm n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [norm]; exact mul_pos (add_pos one_pos (pow_pos qpos _)) ih

theorem law_const (n : ℕ) (p : Bool) (x c : ℝ) : law n p (fun _ => c) x = c := by
  induction n generalizing x p with
  | zero => simp [law]
  | succ n ih =>
    rw [law,ih,ih]
    apply (div_eq_iff (add_pos one_pos (pow_pos qpos (n+1))).ne').mpr
    ring

theorem law_nonneg (n : ℕ) (p : Bool) (f : ℝ → ℝ)
    (hf : ∀ t, 0 < t → t ≤ 1 → 0 ≤ f t) (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ law n p f x := by
  induction n generalizing x p with
  | zero => rw [law]; split <;> exact hf _ (by linarith) (by linarith)
  | succ n ih =>
    rw [law]
    exact div_nonneg (add_nonneg (ih p _ (by linarith) (by linarith))
      (mul_nonneg (pow_pos qpos _).le (ih (!p) _ hx hu))) (add_pos one_pos (pow_pos qpos _)).le

theorem gap (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    law n true f x - law n false f x = delta (n+1) f x / norm n := by
  induction n generalizing x with
  | zero => simp [law,delta,norm]
  | succ n ih =>
    have h1 := (div_eq_iff (norm_pos n).ne').mp (ih (x/2)).symm
    have h2 := (div_eq_iff (norm_pos n).ne').mp (ih x).symm
    rw [law,law,delta,norm,h1,h2]
    simp only [Bool.not_true,Bool.not_false]
    have h := (norm_pos n).ne'
    have hk := (add_pos one_pos (pow_pos qpos (n+1))).ne'
    field_simp
    ring

theorem delta_add (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    delta n (fun u => f u + g u) x = delta n f x + delta n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [delta,delta,delta,ih,ih];ring

theorem delta_scale (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    delta n (fun u => c*f u) x = c*delta n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [delta,delta,ih,ih];ring

theorem delta_sum {I : Type} (s : Finset I) (n : ℕ) (f : I → ℝ → ℝ) (x : ℝ) :
    delta n (fun u => ∑ i ∈ s, f i u) x = ∑ i ∈ s, delta n (f i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta,ih,Finset.mul_sum,Finset.sum_sub_distrib]

theorem eigen (n : ℕ) (f : ℝ → ℝ) (a : ℝ) (hf : ∀ x, f (x/2) = a * f x) (x : ℝ) :
    delta n f x = f x * ∏ i ∈ Finset.range n, (a - q^i) := by
  induction n generalizing x with
  | zero => simp [delta]
  | succ n ih => rw [delta,ih,ih,hf,Finset.prod_range_succ];ring

theorem annihilate {k n : ℕ} (hk : k < n) (x : ℝ) :
    delta n (fun t => (t^4)^k) x = 0 := by
  have h (t : ℝ) : ((t/2)^4)^k = q^k*(t^4)^k := by
    rw [← mul_pow]; congr 1
    unfold q; ring
  rw [eigen n _ _ h, Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp), mul_zero]

theorem delta_constant (n : ℕ) (x c : ℝ) : delta (n+1) (fun _ => c) x = 0 := by
  have h := delta_scale (n+1) (fun t => (t^4)^0) c x
  rw [annihilate (Nat.zero_lt_succ n)] at h
  simpa using h

theorem strict_square (n : ℕ) {x : ℝ} (hx : 0 < x) :
    delta (n+1) (fun t => t^2) x < 0 := by
  rw [eigen _ _ (1/4) (by intro u; ring),Finset.prod_range_succ']
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos hx)
  have he : (1:ℝ)/4-q^0 < 0 := by norm_num
  have hp (i : ℕ) (_ : i ∈ Finset.range n) : 0 < (1:ℝ)/4 - q^(i+1) := by
    rw [pow_succ]
    have h := pow_le_one₀ qpos.le qsmall.le (n:=i)
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h qpos.le) (by norm_num [q]))
  exact mul_neg_of_pos_of_neg (Finset.prod_pos hp) he

end Clone2.Geometric
