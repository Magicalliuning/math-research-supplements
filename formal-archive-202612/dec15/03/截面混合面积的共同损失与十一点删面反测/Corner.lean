import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Corner

abbrev Atom := ℝ × ℝ × ℝ
def totalL : List Atom → ℝ
 | [] => 0
 | (_,a,_) :: t => a + totalL t
def totalR : List Atom → ℝ
 | [] => 0
 | (_,_,b) :: t => b + totalR t
def strip (s : ℝ) : List Atom → ℝ
 | [] => 0
 | (x,_,b) :: t => min s x*b + strip s t
def kernel (ys : List Atom) : List Atom → ℝ
 | [] => 0
 | (s,a,_) :: t => a*strip s ys + kernel ys t
def tails (q : ℝ) : List Atom → ℝ
 | [] => 0
 | (s,a,b) :: t => (s-q)*(a+totalL t)*(b+totalR t) + tails s t

theorem leftPart (s : ℝ) (t : List Atom) (h : ∀ x ∈ t, s ≤ x.1) :
    strip s t = s * totalR t := by
  induction t with
  | nil => simp [strip,totalR]
  | cons v t ih =>
    rcases v with ⟨x,a,b⟩
    have h0 : s ≤ x := h (x,a,b) (by simp)
    rw [strip, min_eq_left h0, ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),totalR]
    ring

theorem rightPart (s a b : ℝ) (t u : List Atom) (h : ∀ x ∈ t, s ≤ x.1) :
    kernel ((s,a,b) :: u) t = totalL t*s*b + kernel u t := by
  induction t with
  | nil => simp [kernel,totalL]
  | cons v t ih =>
    rcases v with ⟨x,c,d⟩
    have h0 : s ≤ x := h (x,c,d) (by simp)
    rw [kernel,strip,min_eq_right h0,ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),kernel,totalL]
    ring

theorem triangular (t : List Atom) (q : ℝ) (h : t.Pairwise (fun x y => x.1 ≤ y.1)) :
    kernel t t = q*totalL t*totalR t + tails q t := by
  induction t generalizing q with
  | nil => simp [kernel,totalL,tails]
  | cons v t ih =>
    rcases v with ⟨s,a,b⟩
    rw [List.pairwise_cons] at h
    have h1 : ∀ x ∈ t, s ≤ x.1 := h.1
    rw [kernel,strip,min_self,leftPart s t h1,rightPart s a b t t h1,
        ih s h.2,totalL,totalR,tails]
    ring

theorem polar (d a b s t x y : ℝ) :
    d/2*((a*x+b*y)^2 - (a*x)^2 - (b*y)^2)
    + (s+t)^2-s^2-t^2 = d*a*b*x*y+2*s*t := by ring

theorem area (u v : ℝ) :
    ((2*u+v)*u + (u+2*v)*v)/2=u^2+u*v+v^2 ∧
    u^2+u*v+v^2-(u+2*v)^2/4=3*u^2/4 ∧
    u^2+u*v+v^2-(2*u+v)^2/4=3*v^2/4 ∧
    (2*u+v)^2/4 + (3:ℝ)/4*v^2=u^2+u*v+v^2 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem after (u v : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v+u/2) :
    (v+u/2)^2-(max 0 (2*u+v))^2/4 ≥ 3*(v+u/2)^2/4 := by
  rcases le_total 0 (2*u+v) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (v+u/2)]

theorem fan (a b s t z w : ℝ) (ha : 0<a) (hb : 0<b)
    (hs : a*s = z) (ht : b*t = w) :
    a*b*min s t = min (b*z) (a*w) := by
  rw [← hs, ← ht]
  by_cases h : s ≤ t
  · rw [min_eq_left h, min_eq_left (by nlinarith [mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr h)] : b*(a*s) ≤ a*(b*t))]
    ring
  · have h' : t ≤ s := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by nlinarith [mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr h')] : a*(b*t) ≤ b*(a*s))]
    ring

theorem split (p q a b c d : ℝ) (h : p ≤ q) :
    min p p*a*c+min p q*a*d+min q p*b*c+min q q*b*d =
    p*(a+b)*(c+d)+(q-p)*b*d := by
  rw [min_self,min_self,min_eq_left h,min_eq_right h]
  ring

theorem quadrature (l r a b c : ℝ) :
    let F := fun x : ℝ => a*x^4/4+b*x^3/3+c*x^2/2
    let f := fun x : ℝ => a*x^2+b*x+c
    F r-F l=(r-l)*(l*f l+2*(l+r)*f ((l+r)/2)+r*f r)/6 := by
  dsimp; ring

theorem tent (l m r : ℝ) :
    (m-l)*(l+3*m)/12 + (r-m)*(3*m+r)/12 = (r-l)*(l+2*m+r)/12 := by ring

theorem compareRatio (l m r a b c x y : ℝ)
    (hl : l ≤ a) (hr : r ≤ c) (hx : a ≤ x) (hy : y ≤ r)
    (h : x ≤ y) (hm : m ≤ b) :
    (x-l)*(y-a) ≥ (y-l)*(x-a) ∧ (r-x)*(c-y) ≥ (r-y)*(c-x) ∧
    (x ≤ m → x ≤ b) ∧ (y ≥ b → y ≥ m) ∧
    (r-x)*(y-a) ≥ (r-y)*(x-a) := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]
  exact ⟨fun p => le_trans p hm,fun p => le_trans hm p,by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hx (le_trans h hy))) (sub_nonneg.mpr h)]⟩

theorem crossing (s t a b A B : ℝ) (h : s ≤ t) (hh : a*B ≥ b*A) :
    0 ≤ (t-s)*(a*B-b*A) := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)
#print axioms triangular
#print axioms polar
#print axioms area
#print axioms after
#print axioms fan
#print axioms split
#print axioms quadrature
#print axioms tent
#print axioms compareRatio
#print axioms crossing
end Corner
