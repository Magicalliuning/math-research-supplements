import Mathlib.Tactic

/- Local implications for entropy-weighted templates.
   Natural logs in the first four lemmas. A positive common change of base cancels. -/
namespace ForkEntropy

noncomputable def weight (x y : ℝ) :=
  (x+y)*Real.log (x+y) - x*Real.log x - y*Real.log y

theorem telescoping (x y : ℝ) :
    weight x y + x*Real.log x + y*Real.log y = (x+y)*Real.log (x+y) := by
  unfold weight
  ring

theorem branch_log {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    weight x y + x*Real.log u + y*Real.log v ≤ (x+y)*Real.log (u+v) := by
  have hs := add_pos hx hy
  have ht := add_pos hu hv
  have h₁ := Real.log_le_sub_one_of_pos
    (show 0 < ((x+y)*u)/((u+v)*x) by positivity)
  have h₂ := Real.log_le_sub_one_of_pos
    (show 0 < ((x+y)*v)/((u+v)*y) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hs.ne' hu.ne',
    Real.log_mul ht.ne' hx.ne'] at h₁
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hs.ne' hv.ne',
    Real.log_mul ht.ne' hy.ne'] at h₂
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h₁ hx.le)
    (mul_le_mul_of_nonneg_left h₂ hy.le)
  have hz : x * ((x+y)*u/((u+v)*x)-1) + y * ((x+y)*v/((u+v)*y)-1) = 0 := by
    field_simp
    ring
  unfold weight
  linarith only [hsum, hz]

theorem split_mass {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    weight a b + weight c d ≤ weight (a+c) (b+d) := by
  have h := branch_log ha hb (add_pos ha hc) (add_pos hb hd)
  have k := branch_log hc hd (add_pos ha hc) (add_pos hb hd)
  unfold weight at *
  linarith only [h,k]

theorem unary_mass (x : ℝ) : weight x 0 = 0 ∧ weight 0 x = 0 := by
  simp [weight]

theorem marginal {s t a d q : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hs : 0 ≤ s) (ha : a ≤ s) (h : d ≤ 2*q*t) :
    a/t ≤ (2*q/d)*s := by
  have u := mul_le_mul_of_nonneg_right h hs
  rw [div_le_iff₀ ht, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith only [u, mul_le_mul_of_nonneg_right ha hd.le]

theorem restriction {p l e d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 ≤ d) (hl : 1-d ≤ l) (he : e ≤ d) :
    p - 3*d ≤ p*l - d - e := by
  nlinarith [mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_right hp' hd]

theorem mass_floor {z r d : ℝ} (hr : 0 < r) (hd : 128*d = r)
    (h : 1-z-3*d ≤ 1-r) : r/4 ≤ z-4*d := by linarith

theorem common_colour (a b : ℝ) : 1 ≤ a+b ∨ 1 ≤ (1-a)+(1-b) := by
  by_cases h : 1 ≤ a+b
  · exact Or.inl h
  · right
    linarith

theorem endpoint {t d : ℝ} (ht : 0 < t) (h : 32*d = t) :
    1 < 2*t+(1-8*d-t) := by linarith

theorem capacity_merge {a u v r s : ℝ} (ha : 0 < a) (h : 1 < u+v)
    (hr : a*u ≤ r) (hs : a*v ≤ s) : a < r+s := by
  nlinarith [mul_lt_mul_of_pos_left h ha]

theorem bad_probability {q : ℝ} (hq : 0 < q) :
    4 * (1/(2^28*q^4)) * (2*q/(1/(128*q)))^2 < 1 := by
  have heq : 4 * (1/(2^28*q^4)) * (2*q/(1/(128*q)))^2 = 1/1024 := by
    field_simp
    ring
  rw [heq]
  norm_num

theorem packing {z a : ℝ} (hz : 0 < z)
    (h : z ≤ a * Real.sqrt z) : z ≤ a^2 := by
  have hs := Real.sq_sqrt hz.le
  have hsq := pow_le_pow_left₀ hz.le h 2
  rw [mul_pow, hs] at hsq
  apply (mul_le_mul_iff_left₀ hz).mp
  nlinarith

theorem median (m b : ℕ) (hb : b ≤ m) : m ≤ 2 * max b (m-b) := by omega

theorem path_step {m k t x : ℕ} (hk : 0 < k) (h : 1+k*t ≤ m)
    (hx : m-1 ≤ k*x) : t ≤ x := by
  by_contra! ht
  have hlt := Nat.mul_lt_mul_of_pos_left ht hk
  omega

theorem earliest (parity inner outer : Bool) (before : Fin 3) :
    (parity ^^ (if before = 2 then inner else outer)) =
      (if before = 2 then parity ^^ inner else parity ^^ outer) := by
  split <;> rfl

theorem gallai_size {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^3 + 7*y^3 ≤ (x+y)^3 := by
  have hx := hy.trans h
  have hh : 0 ≤ 3*y*(x-y)*(x+2*y) := by
    have := sub_nonneg.mpr h
    positivity
  linarith

theorem rainbow_count {m M e : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : (2*M/m)*m - (2*M/m)^3*e ≤ M) :
    m^3/(8*M^2) ≤ e := by
  field_simp at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end ForkEntropy

#print axioms ForkEntropy.telescoping
#print axioms ForkEntropy.branch_log
#print axioms ForkEntropy.split_mass
#print axioms ForkEntropy.unary_mass
#print axioms ForkEntropy.marginal
#print axioms ForkEntropy.restriction
#print axioms ForkEntropy.mass_floor
#print axioms ForkEntropy.common_colour
#print axioms ForkEntropy.endpoint
#print axioms ForkEntropy.capacity_merge
#print axioms ForkEntropy.bad_probability
#print axioms ForkEntropy.packing
#print axioms ForkEntropy.median
#print axioms ForkEntropy.path_step
#print axioms ForkEntropy.earliest
#print axioms ForkEntropy.gallai_size
#print axioms ForkEntropy.rainbow_count
