import Mathlib

/-! Local checks for simultaneous projection and the two valuation transfers. -/
namespace A402459.SixColumns

theorem six_ratio (m : ℕ) :
    (2:ℝ)^(6*m)*(2/3^m)^4 = 16*(64/81:ℝ)^m := by
  rw [pow_mul,div_pow,← pow_mul (3:ℝ) m 4,mul_comm m 4,pow_mul (3:ℝ),div_pow]
  norm_num
  ring

theorem threshold : (2:ℕ)^5 > 3^3 ∧ (2:ℕ)^6 < 3^4 := by norm_num

theorem row_budget (k jv iv N : ℕ) (h₁ : 4*k ≤ N) (h₂ : 4*jv < N)
    (h₃ : 512*iv ≤ 5*N) : k+iv+jv < N := by omega

theorem positive_step (z u v : ℝ) :
    (z*v^2*u-2*z*v*u+z*u) - (z*v^2-2*z*v+z) = z*(u-1)*(v-1)^2 := by ring

theorem constant_stride (z u v : ℝ) :
    (z*u^2-2*z*u+z)*(v-1)^2 = z*(u-1)^2*(v-1)^2 := by ring

theorem poly_reverse (x y a b c d : ℤ) :
    x^3*(a+b*y+c*y^2+d*y^3)-(d+c*x+b*x^2+a*x^3) =
      (x*y-1)*(b*x^2+c*x*(x*y+1)+d*((x*y)^2+x*y+1)) := by ring

theorem negative_stride (x y a b c d q : ℤ) (h : q ∣ x*y-1) :
    q ∣ x^3*(a+b*y+c*y^2+d*y^3)-(d+c*x+b*x^2+a*x^3) := by
  rw [poly_reverse]
  exact dvd_mul_of_dvd_left h _

theorem phase_lift (z z' : ℝ) (h : |z| < 1/8) (h' : |z'| < 1/8)
    (k : ℤ) (hk : 3*z-z'=k) : z'=3*z := by
  have hh := abs_lt.mp h
  have hh' := abs_lt.mp h'
  have hl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have hu : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  have hs : k=0 := by omega
  rw [hs, Int.cast_zero] at hk
  linarith

theorem phase_chain (z : ℕ → ℝ) (N : ℕ) (h : ∀ k ≤ N, |z k| < 1/8)
    (hn : ∀ k < N, ∃ a : ℤ, 3*z k - z (k+1) = a) :
    z N = 3^N * z 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨a,ha⟩ := hn N (by omega)
    rw [phase_lift (z N) (z (N+1)) (h N (by omega)) (h _ le_rfl) a ha,
      ih (fun k hk => h k (by omega)) (fun k hk => hn k (by omega)),pow_succ]
    ring

theorem residual_bound (q a b r v : ℕ) (hq : q ≤ 2*a+2*b)
    (h : q ≤ r+a+2*b+2*v) : q-(a+2*b) ≤ r+2*min a v := by omega

theorem joint_reduction (q a b e f : ℕ) (h : q ≤ e+a+2*b) (h' : q ≤ f+2*a+b) :
    q-(a+b) ≤ e+f+min a b := by omega

theorem gcd_loss (e h r : ℕ) (h₁ : h ≤ e) (h₂ : 2*h ≤ e+r) :
    h ≤ r + min h (e-h) := by omega

theorem non_wieferich (h x r : ℕ) (hp : 0 < h) (hu : 2*h ≤ 1+x+r) :
    h ≤ x+r := by omega

theorem both_sides (h u r : ℕ) (hh : 2*h ≤ u+r) :
    h ≤ min h (u-h) + r := by omega

theorem fourfold (x : ℤ) (h : 2 ∣ x-1) : 4 ∣ x^3+x^2+x+1 := by
  obtain ⟨a,ha⟩ := h
  have hx : x=2*a+1 := by linarith
  rw [hx]
  exact ⟨2*a^3+4*a^2+3*a+1,by ring⟩

theorem sign_location (T x y : ℤ) :
    T*x-y=(T-1)*x-(y-x) ∧ T*x+y=(T+1)*x+(y-x) ∧
    T*x+y=(T-1)*x+(y+x) ∧ T*x-y=(T+1)*x-(y+x) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

#print axioms six_ratio
#print axioms threshold
#print axioms row_budget
#print axioms positive_step
#print axioms constant_stride
#print axioms poly_reverse
#print axioms negative_stride
#print axioms phase_lift
#print axioms phase_chain
#print axioms residual_bound
#print axioms joint_reduction
#print axioms gcd_loss
#print axioms non_wieferich
#print axioms both_sides
#print axioms fourfold
#print axioms sign_location
end A402459.SixColumns
