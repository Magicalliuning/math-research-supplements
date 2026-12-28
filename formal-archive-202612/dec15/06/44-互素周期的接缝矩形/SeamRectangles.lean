import Mathlib

/-! Local real and integer checks for the seam rectangles. -/
namespace A402459.SeamRectangles

def Inner (x : ℝ) : Prop := (0 < x ∧ x < 1/6) ∨ (1/3 < x ∧ x < 1/2)
def Align (x p y : ℝ) : Prop := ∃ n : ℤ, x=p+y+n

theorem inner_bounds {x : ℝ} (h : Inner x) : 0 < x ∧ x < 1/2 := by
  rcases h with h|h <;> constructor <;> linarith

theorem rect (x y z : ℝ) :
    z*x+z*y-z-z*x*y = -z*(x-1)*(y-1) := by ring

theorem seam (z : ℝ) (hlo : 33/100 < z) (hhi : z < 1/2) :
    3/4 < (2+z)/3 ∧ (2+z)/3 < 5/6 ∧ (5+z)/9 < 11/18 ∧
      9/25 < (2+z)/3+(5+z)/9-1 ∧ (2+z)/3+(5+z)/9-1 < 4/9 := by
  refine ⟨by linarith,?_⟩
  refine ⟨by linarith,?_⟩
  refine ⟨by linarith,?_⟩
  constructor <;> linarith

theorem integer_between (n : ℤ) (l : (-1:ℝ) < n) (u : (n:ℝ) < 1) : n=0 := by
  have hl : (-1:ℤ) < n := by exact_mod_cast l
  have hu : n < 1 := by exact_mod_cast u
  omega

theorem upper {x p y : ℝ} (a : Align x p y) (lo : 1/3 ≤ x) (hi : x ≤ 1)
    (hp : 3/4 < p) (hu : p < 5/6) (hy : Inner y) : x=p+y := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨hl,hh⟩ := inner_bounds hy
  have he : n=0 := integer_between n (by linarith) (by linarith)
  rw [he,Int.cast_zero] at hn
  linarith

theorem lower {x p y : ℝ} (a : Align x p y) (lo : -1/10 ≤ x) (hi : x ≤ 3/4)
    (hp : 3/4 < p) (hu : p < 5/6) (hy : Inner y) : x=p+y-1 := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨hl,hh⟩ := inner_bounds hy
  have he : n+1=0 := integer_between (n+1) (by push_cast; linarith) (by push_cast; linarith)
  have hm : n= -1 := by omega
  rw [hm,Int.cast_neg,Int.cast_one] at hn
  linarith

theorem low_borrow (A B X Y E F G P : ℝ)
    (ha : 1/3 ≤ A) (hb : -1/100 ≤ B)
    (hs : A+B ≤ P+11/18-1) (hp : 3/4 < P) (hP : P < 5/6)
    (hx : Inner X) (hy : Inner Y) (he : Inner E) (hf : Inner F) (hg : Inner G)
    (e : Align (A+X) P E) (f : Align (B+Y) P F) (g : Align (X+Y) P G) :
    B < 0 ∧ 0 < 1/2-X ∧ 1/2-X < -B ∧ 0 < Y-1/3 ∧ Y-1/3 < -B := by
  have bx := inner_bounds hx
  have by' := inner_bounds hy
  have be := inner_bounds he
  have bf := inner_bounds hf
  have bg := inner_bounds hg
  have ae := upper e (by linarith) (by linarith) hp hP he
  have ag := upper g (by linarith) (by linarith) hp hP hg
  have af := lower f (by linarith) (by linarith) hp hP hf
  rcases hy with hy|hy
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem high_borrow (A B X Y E F G P : ℝ)
    (ha : A < 1/3) (hl : 0 < A) (hb : 0 ≤ B) (hv : B ≤ 9/50)
    (hp : 3/4 < P) (hP : P < 5/6)
    (hx : Inner X) (hy : Inner Y) (he : Inner E) (hf : Inner F) (hg : Inner G)
    (e : Align (A+X) P E) (f : Align (B+Y) P F) (g : Align (X+Y) P G) :
    0 < X ∧ X < 1/3-A ∧ 0 < 1/6-Y ∧ 1/6-Y < 1/3-A := by
  have bx := inner_bounds hx
  have by' := inner_bounds hy
  have be := inner_bounds he
  have bf := inner_bounds hf
  have af := lower f (by linarith) (by linarith) hp hP hf
  have hy' : Y < 1/6 := by rcases hy with hy|hy <;> linarith
  have ag := lower g (by linarith) (by linarith) hp hP hg
  have hx' : X < 1/6 := by
    have bg := inner_bounds hg
    rcases hx with hx|hx <;> linarith
  have ae := lower e (by linarith) (by linarith) hp hP he
  rcases hg with hg|hg
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem lift_budget (c d : ℝ) (hc : c < 3/2) (hd : 0 < d) :
    c/(3*d) < 1/(2*d) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem step_size (h t a : ℤ) (ht : t+1 < h)
    (h₁ : a ∣ h) (h₂ : a ∣ t ∨ a ∣ -1-t) : a ≤ h-t := by
  rcases h₂ with h₂|h₂
  · exact Int.le_of_dvd (by omega) (dvd_sub h₁ h₂)
  · have hd : a ∣ h-t-1 := by
      rw [show h-t-1=h+(-1-t) by ring]
      exact dvd_add h₁ h₂
    have he : a ≤ h-t-1 := Int.le_of_dvd (by omega) hd
    omega

theorem small_chain (x : ℕ → ℝ) (m : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (h : ∀ j ≤ m, |x j| * b < 1/2)
    (hs : ∀ j < m, ∃ n : ℤ, x (j+1)=b*x j+n) : x m=b^m*x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨n,hn⟩ := hs m (by omega)
    have h₁ := h m (by omega)
    have h₂ := h (m+1) le_rfl
    have h₃ : |x (m+1)| < 1/2 := by nlinarith [abs_nonneg (x (m+1))]
    rw [mul_comm,← abs_of_nonneg (show 0 ≤ b by linarith),← abs_mul] at h₁
    obtain ⟨l,u⟩ := abs_lt.mp h₁
    obtain ⟨l',u'⟩ := abs_lt.mp h₃
    have hz := integer_between n (by linarith) (by linarith)
    rw [hn,hz,Int.cast_zero,ih (fun j hj => h j (by omega))
      (fun j hj => hs j (by omega)),pow_succ]
    ring

theorem strict_margin_needed : ∃ x y : ℚ, |x|=1/6 ∧ |y|=1/2 ∧ 3*x=y+1 ∧ 3*x≠y := by
  refine ⟨1/6,-1/2,?_⟩
  norm_num

theorem two_part (v : ℕ) (h : 1 ≤ v) : 2*(3-v) ≤ 1+3 := by omega

#print axioms inner_bounds
#print axioms rect
#print axioms seam
#print axioms integer_between
#print axioms upper
#print axioms lower
#print axioms low_borrow
#print axioms high_borrow
#print axioms lift_budget
#print axioms step_size
#print axioms small_chain
#print axioms strict_margin_needed
#print axioms two_part
end A402459.SeamRectangles
