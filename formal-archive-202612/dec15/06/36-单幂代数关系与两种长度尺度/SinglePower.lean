import Mathlib

/-! Local implications for the missing-order descent and single-power restriction. -/
namespace A402459.SinglePower

theorem missing_up (L r s : ℕ) (I : Set ℕ) (hs : s ∣ L) (hr : r ∣ s)
    (h : ∀ i ∈ I, ¬ r ∣ i) : s ∣ L ∧ ∀ i ∈ I, ¬ s ∣ i :=
  ⟨hs, fun i hi hd => h i hi (hr.trans hd)⟩

theorem missing_descent (L : ℕ) (M good : ℕ → Prop)
    (h : ∀ r, M r → r ≤ L ∧ (¬ good r → ∃ j, r < j ∧ M j ∧ ¬ good j))
    (r : ℕ) (hr : M r) : good r := by
  by_contra hn
  obtain ⟨j,hj,hm,hb⟩ := (h r hr).2 hn
  have hbound := (h j hm).1
  exact hb (missing_descent L M good h j hm)
termination_by L-r
decreasing_by omega

theorem parity_transport (a b c : ℕ) (h : a = b + 2*c) :
    a % 2 = b % 2 := by omega

theorem group_four (p r a b c d L : ℕ) (hp : p ≤ a) (hr : r ≤ b)
    (hc : a ≤ c) (hd : b ≤ d) (h : a*b*c*d ≤ L) : p^2*r^2 ≤ L := by
  calc
    p^2*r^2 = p*r*p*r := by ring
    _ ≤ a*b*c*d := by gcongr <;> omega
    _ ≤ L := h

theorem group_two (p r a b L : ℕ) (hp : p^2 ≤ a) (hr : r^2 ≤ b)
    (h : a*b ≤ L) : p^2*r^2 ≤ L := (Nat.mul_le_mul hp hr).trans h

theorem bound_strict (p r α β : ℝ) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (ha : 0 ≤ α) (he : β < (1-α)*p*r) :
    p*r*(α*(p-1)*(r-1)+β) < p^2*r^2 := by
  have h0 : 0 < p*r := by positivity
  have h1 : α*(p-1)*(r-1) ≤ α*p*r := by gcongr <;> linarith
  calc
    _ < p*r*(p*r) := mul_lt_mul_of_pos_left (by linarith) h0
    _ = _ := by ring

theorem product_square (g u h q : ℚ) (hu : u ≠ 0) (hq : q ≠ 0)
    (he : q*g^2 = u^2*h) : h/q = (g/u)^2 := by
  field_simp
  linear_combination -he

theorem normalized (x y : ℚ) (hd : y-x ≠ 0) (he : y+x ≠ 0) :
    let s := (y+x)/(y-x)
    (s-1)^2/(8*s) = x^2/(2*((y-x)*(y+x))) := by
  dsimp
  field_simp
  ring

theorem limiting_interval (c : ℝ) (hc : 1 ≤ c)
    (h1 : 1/3 ≤ (c-1)^2/(8*c)) (h2 : (c-1)^2/(8*c) ≤ 1/2) :
    4 < c ∧ c < 6 := by
  have hp : 0 < 8*c := by linarith
  rw [le_div_iff₀ hp] at h1
  rw [div_le_iff₀ hp] at h2
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ c by linarith)]

theorem odd_three (h a b : ℤ) (he : a + 3*h = h-1+2*b) : a ≠ 0 := by omega

theorem offset_cancel (A B X Y : Polynomial ℚ)
    (he : (Polynomial.X-3)*A*X = (Polynomial.X-3)*B*Y) : A*X = B*Y := by
  have hn : (Polynomial.X - 3 : Polynomial ℚ) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num at hv
  apply mul_left_cancel₀ hn
  simpa only [mul_assoc] using he

theorem balanced_exponents (d e h a b n z w j : ℤ)
    (hm : h*(a+b) = 2*d*n+e)
    (ho : a+b = 2*z) (hj : j = e + 2*w) : Even j := by
  refine ⟨h*z - d*n + w, ?_⟩
  linear_combination hj - hm + h*ho

theorem small_factor (a b g : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (g*a + g*b)^2/4 - (g*a-g*b)^2/4 = g^2*a*b ∧
    (a/b-1)^2/(8*(a/b))*(2*g^2*a*b) = (g*a-g*b)^2/4 := by
  constructor
  · ring
  · field_simp
    ring

theorem low_end (x h M : ℤ)
    (hm : h ∣ (h-1)*M + x^2) : h ∣ (M-x^2) := by
  obtain ⟨z,hz⟩ := hm
  refine ⟨M-z, ?_⟩
  linear_combination -hz

#print axioms missing_up
#print axioms missing_descent
#print axioms parity_transport
#print axioms group_four
#print axioms group_two
#print axioms bound_strict
#print axioms product_square
#print axioms normalized
#print axioms limiting_interval
#print axioms odd_three
#print axioms offset_cancel
#print axioms balanced_exponents
#print axioms small_factor
#print axioms low_end
end A402459.SinglePower
