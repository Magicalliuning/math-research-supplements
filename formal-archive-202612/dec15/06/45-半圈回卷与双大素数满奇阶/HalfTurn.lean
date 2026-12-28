import Mathlib

/-! Local checks for the half-turn obstruction and the high-order phase argument. -/
namespace A402459.HalfTurn

def Allowed (x : ℝ) : Prop := (0 < x ∧ x < 1/6) ∨ (1/3 < x ∧ x < 1/2)
def Same (x y : ℝ) : Prop := (x < 1/6 ↔ y < 1/6)
def Plain (u : ℝ) : Prop := ∃ z : ℝ, 0 < z ∧ z < 1/2 ∧ ∃ n : ℤ, u=z+n
def Wrapped (u : ℝ) : Prop := Plain (u-1/2)

theorem center (z : ℝ) (h : 1/4 < z) (h' : z < 1/2) :
    3/4 < (2+z)/3 ∧ (2+z)/3 < 5/6 := by constructor <;> linarith

theorem plain_sign (u : ℝ) (hu : Plain u) (l : -1 < u) (r : u < 1) :
    u < -1/2 ∨ 0 < u := by
  obtain ⟨z,hz,hz',n,hn⟩ := hu
  have h₁ : (-2:ℤ) < n := by exact_mod_cast (show (-2:ℝ) < n by linarith)
  have h₂ : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  rcases (show n= -1 ∨ n=0 by omega) with h|h
  · rw [h,Int.cast_neg,Int.cast_one] at hn
    exact Or.inl (by linarith)
  · rw [h,Int.cast_zero] at hn
    exact Or.inr (by linarith)

theorem wrap_sign (u : ℝ) (hu : Wrapped u) (l : -1 < u) (r : u < 1/2) :
    -1/2 < u ∧ u < 0 := by
  obtain ⟨z,hz,hz',n,hn⟩ := hu
  have h₁ : (-2:ℤ) < n := by exact_mod_cast (show (-2:ℝ) < n by linarith)
  have h₂ : n < (0:ℤ) := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
  have h : n= -1 := by omega
  rw [h,Int.cast_neg,Int.cast_one] at hn
  constructor <;> linarith

theorem bridge (P x y : ℝ) (hp : 3/4 < P) (hP : P < 5/6)
    (hx : Allowed x) (hy : Allowed y) (h : Plain (x+y-P)) : Same x y := by
  unfold Same
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact iff_of_true hx.2 hy.2
  · rcases plain_sign _ h (by linarith) (by linarith) with h | h <;> linarith
  · rcases plain_sign _ h (by linarith) (by linarith) with h | h <;> linarith
  · exact iff_of_false (by linarith) (by linarith)

theorem in_range (P x y : ℝ) (hp : 3/4 < P) (hP : P < 5/6)
    (hx : Allowed x) (hy : Allowed y) : -1 < x+y-P ∧ x+y-P < 1/2 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> constructor <;> linarith

theorem four_rectangles (P a b c d v : ℝ) (hp : 3/4 < P) (hP : P < 5/6)
    (ha : Allowed a) (hb : Allowed b) (hc : Allowed c) (hd : Allowed d)
    (hv : Allowed v) (h₁ : Plain (a+v-P)) (h₂ : Plain (b+v-P))
    (h₃ : Plain (a+d-P)) (h₄ : Plain (b+c-P))
    (h₅ : Wrapped (a+c-P)) (h₆ : Wrapped (b+d-P)) : False := by
  have ab : a < 1/6 ↔ b < 1/6 :=
    Iff.trans (bridge P a v hp hP ha hv h₁) (Iff.symm (bridge P b v hp hP hb hv h₂))
  have ad : a < 1/6 ↔ d < 1/6 := bridge P a d hp hP ha hd h₃
  have bc : b < 1/6 ↔ c < 1/6 := bridge P b c hp hP hb hc h₄
  have r₁ := in_range _ _ _ hp hP ha hd
  have r₂ := in_range _ _ _ hp hP hb hc
  have r₃ := in_range _ _ _ hp hP ha hc
  have r₄ := in_range _ _ _ hp hP hb hd
  have w₁ := wrap_sign _ h₅ r₃.1 r₃.2
  have w₂ := wrap_sign _ h₆ r₄.1 r₄.2
  have n₁ := plain_sign _ h₃ r₁.1 (by linarith)
  have n₂ := plain_sign _ h₄ r₂.1 (by linarith)
  by_cases h : a < 1/6
  · have h' := ab.mp h
    have := ad.mp h
    have h'' := bc.mp h'
    rcases n₁ with h₇|h₇ <;> rcases n₂ with h₈|h₈ <;> linarith
  · have h' := mt ab.mpr h
    have h₉ := mt ad.mpr h
    have h₁₀ := mt bc.mpr h'
    have A : 1/3 < a := (ha.resolve_left (fun t => h t.2)).1
    have B : 1/3 < b := (hb.resolve_left (fun t => h' t.2)).1
    have C : 1/3 < c := (hc.resolve_left (fun t => h₁₀ t.2)).1
    have D : 1/3 < d := (hd.resolve_left (fun t => h₉ t.2)).1
    rcases n₁ with h₇|h₇ <;> rcases n₂ with h₈|h₈ <;> linarith

theorem half_negation : (-1/2:ℚ) = 1/2-1 := by norm_num

theorem coincident_no_wrap : ∃ u : ℝ, Plain u ∧ 0 < u := by
  exact ⟨1/8,⟨1/8,by norm_num,by norm_num,0,by norm_num⟩,by norm_num⟩

def cubic (c₀ c₁ c₂ c₃ j : ℚ) :=
  c₀+c₁*j+c₂*j*(j-1)/2+c₃*j*(j-1)*(j-2)/6

theorem second_difference (c₀ c₁ c₂ c₃ u v j : ℚ) :
    cubic c₀ c₁ c₂ c₃ (j+u+v)-cubic c₀ c₁ c₂ c₃ (j+u)-cubic c₀ c₁ c₂ c₃ (j+v)
      +cubic c₀ c₁ c₂ c₃ j =
    u*v*(c₂+c₃*(j+(u+v-2)/2)) := by unfold cubic; ring

theorem quadratic_step (c₀ c₁ c₂ u j : ℚ) :
    cubic c₀ c₁ c₂ 0 (j+u)-cubic c₀ c₁ c₂ 0 j =
      u*c₂*j+u*(c₁+c₂*(u-1)/2) := by unfold cubic; ring

theorem close_steps (a x t n₁ n₂ m i j : ℝ) (h : m*x=t+a)
    (h' : j-i=m) (l : |i*x-n₁| ≤ 1) (r : |j*x-n₂| ≤ 1)
    (e : n₂-n₁=t) : |a| ≤ 2 := by
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  rw [← h'] at h
  rw [abs_le]
  constructor <;> nlinarith

theorem distinct_quotient (M u v N : ℤ) (h : N ∣ u-M*v)
    (hs : |u-M*v| < N) (h₁ : |u| < M) (h₂ : 0 < |v|) : False := by
  have e : u-M*v=0 := by
    by_contra ne
    have hdiv : N ∣ |u-M*v| := by
      rcases le_total 0 (u-M*v) with he|he
      · rw [abs_of_nonneg he]; exact h
      · rw [abs_of_nonpos he]; exact dvd_neg.mpr h
    have hd := Int.le_of_dvd (abs_pos.mpr ne) hdiv
    omega
  have hu : u=M*v := by linarith
  rw [hu,abs_mul] at h₁
  have hp : (1:ℤ) ≤ |v| := by omega
  have hi := mul_le_mul_of_nonneg_left hp (abs_nonneg M)
  linarith [le_abs_self M]

theorem exponent_loss (e t : ℕ) (he : 0 < e) (ht : 2*t=2*e+2) :
    2*t-2*e=2 ∧ 2*t-4*e=0 ∧ (2*t-3*e=1 ↔ e=1) := by omega

theorem even_roots (x y : ℤ) (h : (y^2-x^2)%8=4) :
    (x%4=0 ∧ y%4=2) ∨ (x%4=2 ∧ y%4=0) := by
  have h₁ : x^2%8 = (x%8)^2%8 := by simp only [pow_two]; exact Int.mul_emod x x 8
  have h₂ : y^2%8 = (y%8)^2%8 := by simp only [pow_two]; exact Int.mul_emod y y 8
  rw [Int.sub_emod,h₁,h₂] at h
  have hx := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (8:ℤ) ≠ 0)
  have hx' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  have hy' := Int.emod_lt_of_pos y (by decide : (0:ℤ) < 8)
  interval_cases ex : x%8 <;> interval_cases ey : y%8 <;> norm_num [ex,ey] at h <;> omega

#print axioms center
#print axioms plain_sign
#print axioms wrap_sign
#print axioms bridge
#print axioms in_range
#print axioms four_rectangles
#print axioms half_negation
#print axioms coincident_no_wrap
#print axioms second_difference
#print axioms quadratic_step
#print axioms close_steps
#print axioms distinct_quotient
#print axioms exponent_loss
#print axioms even_roots
end A402459.HalfTurn
