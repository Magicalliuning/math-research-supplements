import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Outward integer intervals in units 10^-12. -/
namespace Lens
open Real
def D : ℤ := 1000000000000
def Q : ℤ := 4194304
structure B where
  l : ℤ
  h : ℤ
def num (i : ℤ) : B := ⟨i*D,i*D⟩
def plus (a b : B) : B := ⟨a.l+b.l,a.h+b.h⟩
def neg (a : B) : B := ⟨-a.h,-a.l⟩
def minus (a b : B) := plus a (neg b)
def ceilZ (x d : ℤ) := -((-x)/d)
def div (a : B) (d : ℕ) : B := ⟨a.l/d,ceilZ a.h d⟩
def mul (a b : B) : B :=
  ⟨min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)) / D,
    ceilZ (max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h))) D⟩
def pos (a : B) : B := ⟨max 0 a.l,max 0 a.h⟩
def power (a : B) : ℕ → B
  | 0 => num 1
  | k+1 => mul (power a k) a
def upper (a : B) := ceilZ (a.h*Q) D
def piBox : B := ⟨3141592653589,3141592653590⟩
def Has (a : B) (x : ℝ) := (a.l:ℝ) ≤ (D:ℝ)*x ∧ (D:ℝ)*x ≤ a.h
theorem dp : (0:ℝ) < D := by norm_num [D]
theorem qp : (0:ℝ) < Q := by norm_num [Q]
theorem pi_ok : Has piBox π := by
  norm_num [Has,piBox,D]
  constructor <;> linarith only [Real.pi_lt_d20,Real.pi_gt_d20]

theorem floorR (x : ℤ) {d : ℤ} (p : 0 < d) :
    ((x/d:ℤ):ℝ)*d ≤ (x:ℝ) := by exact_mod_cast Int.ediv_mul_le x p.ne'
theorem ceilR (x : ℤ) {d : ℤ} (p : 0 < d) :
    (x:ℝ) ≤ (ceilZ x d:ℝ)*d := by
  have h := floorR (-x) p
  unfold ceilZ
  push_cast at *
  linarith only [h]

theorem lit (i : ℤ) : Has (num i) i := by
  simp [Has,num,mul_comm]
theorem zero : Has (num 0) 0 := by simpa using lit 0
theorem one : Has (num 1) 1 := by simpa using lit 1
theorem two : Has (num 2) 2 := by simpa using lit 2
theorem nat (i : ℕ) : Has (num i) i := by simpa using lit i

variable {a b : B} {x y : ℝ}
theorem Has.add (u : Has a x) (v : Has b y) : Has (plus a b) (x+y) := by
  simp only [Has,plus,Int.cast_add,mul_add] at *
  exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2⟩
theorem Has.neg (u : Has a x) : Has (Lens.neg a) (-x) := by
  simp only [Has,Lens.neg,Int.cast_neg,mul_neg] at *
  exact ⟨neg_le_neg u.2,neg_le_neg u.1⟩
theorem Has.sub (u : Has a x) (v : Has b y) : Has (minus a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg
theorem Has.div (u : Has a x) {n : ℕ} (p : 0 < n) : Has (Lens.div a n) (x/n) := by
  have lo := floorR a.l (show (0:ℤ) < n by exact_mod_cast p)
  have hi := ceilR a.h (show (0:ℤ) < n by exact_mod_cast p)
  have pn : (0:ℝ) < n := by exact_mod_cast p
  push_cast at lo hi
  unfold Has Lens.div
  rw [← mul_div_assoc,le_div_iff₀ pn,div_le_iff₀ pn]
  exact ⟨lo.trans u.1,u.2.trans hi⟩

theorem bilow {l a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hy : c ≤ y ∧ y ≤ d) (h : l ≤ min (min (a*c) (a*d)) (min (b*c) (b*d))) :
    l ≤ x*y := by
  simp only [le_min_iff] at h
  have k (t : ℝ) (w : l ≤ t*c ∧ l ≤ t*d) : l ≤ t*y := by
    rcases le_total 0 t with z|z
    · exact w.1.trans (mul_le_mul_of_nonneg_left hy.1 z)
    · exact w.2.trans (mul_le_mul_of_nonpos_left hy.2 z)
  rcases le_total 0 y with z|z
  · exact (k a h.1).trans (mul_le_mul_of_nonneg_right hx.1 z)
  · exact (k b h.2).trans (mul_le_mul_of_nonpos_right hx.2 z)

theorem Has.mul (u : Has a x) (v : Has b y) : Has (Lens.mul a b) (x*y) := by
  have lo := floorR (min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)))
    (show 0 < D by decide)
  have hi := ceilR (max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h)))
    (show 0 < D by decide)
  push_cast at lo hi
  have L := bilow u v lo
  have H := bilow (l:=-((ceilZ (max (max (a.l*b.l) (a.l*b.h))
    (max (a.h*b.l) (a.h*b.h))) D:ℝ)*D)) u v.neg (by
    simp only [max_le_iff] at hi
    simp only [le_min_iff,Lens.neg,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨⟨hi.1.2,hi.1.1⟩,⟨hi.2.2,hi.2.1⟩⟩)
  unfold Has Lens.mul
  constructor <;> apply le_of_mul_le_mul_right _ dp <;> linarith only [L,H]

theorem Has.pow (u : Has a x) (n : ℕ) : Has (power a n) (x^n) := by
  induction n with
  | zero => simpa [power] using one
  | succ n ih => rw [pow_succ]; exact ih.mul u

theorem Has.pos (u : Has a x) : Has (Lens.pos a) (max 0 x) := by
  simp only [Has,Lens.pos,Int.cast_max,Int.cast_zero,mul_max_of_nonneg _ _ dp.le,mul_zero] at *
  exact ⟨max_le_max le_rfl u.1,max_le_max le_rfl u.2⟩

theorem Has.upper (u : Has a x) : (Q:ℝ)*x ≤ (Lens.upper a:ℝ) := by
  have hi := ceilR (a.h*Q) (show 0<D by decide)
  push_cast at hi
  unfold Lens.upper
  apply le_of_mul_le_mul_right _ dp
  linarith only [hi,mul_le_mul_of_nonneg_left u.2 qp.le]

end Lens
