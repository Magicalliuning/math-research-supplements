import Mathlib.Tactic

/- Local implications for the random block and one-layer deletion arguments. -/
namespace Suffix

theorem moment_step {m a p z : ℝ}
    (h : m * (a*p*z)^2 ≤ 1) : m * (2*(a*p*z)^2) ≤ 2 := by
  nlinarith

theorem union_power {N m d a : ℕ} (h : N ≤ m ^ d) :
    N ^ (2*a) ≤ m ^ (2*d*a) := by
  rw [show 2*d*a = d*(2*a) by ring, pow_mul m d (2*a)]
  exact Nat.pow_le_pow_left h _

theorem split_count {m lost witnessed : ℕ} (h : lost + witnessed = m) :
    m ≤ 2*lost + witnessed := by omega

theorem partition_loss {m j : ℕ} (h : m ≤ 4*j) :
    4*m ≤ 19*j := by omega

theorem conflict_bound {K eta : ℝ} (hK : 2 ≤ K) (he : 0 ≤ eta)
    (h : K^2*eta ≤ 1/1048576) :
    1/1048576 + K*(K-1)/2*eta ≤ 1/524288 := by
  nlinarith [show 0 ≤ K*eta by positivity]

/-- From a lower bound on repeated participation to pair density. -/
theorem thinning {u p v x : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (h : p * (u*v/(1+u*v)) ≤ x) : p*v ≤ (1/u+v)*x := by
  rw [← mul_div_assoc] at h
  have pos : 0 < 1+u*v := by positivity
  have hx := (div_le_iff₀ pos).mp h
  apply (mul_le_mul_iff_right₀ hu).mp
  calc u * (p*v) = p*(u*v) := by ring
       _ ≤ x*(1+u*v) := hx
       _ = u*((1/u+v)*x) := by field_simp

theorem density_sum {d x t e r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : x ≤ t) (h : r ≤ 16*d) (he : 32*d*t = e) :
    (x+t)*r ≤ e := by
  have h1 := mul_le_mul_of_nonneg_right hx hr
  have h2 := mul_le_mul_of_nonneg_left h ht
  linarith

theorem pair_slots {d b : ℕ} (h : 2*b ≤ 16*d*2) :
    b < 16*d+1 := by omega

theorem retention {y z t K : ℝ} (hK : 0 < K) (h : t*y ≤ K*z) :
    (t/K)*y ≤ z := by
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hK).mpr (by linarith)

/-- Two different survivors would have to match one type on their separating block. -/
theorem one_survivor {α ι β : Type*} (live : ι → α → Prop)
    (word : ι → α → β) (picked : ι → β)
    (sep : ∀ x y : α, x ≠ y → ∃ i, live i x ∧ live i y ∧ word i x ≠ word i y)
    {x y : α} (hx : ∀ i, live i x → word i x = picked i)
    (hy : ∀ i, live i y → word i y = picked i) : x = y := by
  by_contra h
  obtain ⟨i, hix, hiy, hne⟩ := sep x y h
  exact hne ((hx i hix).trans (hy i hiy).symm)

theorem capacity {a r D t : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (h : a^a ≤ r^t) (ht : t ≤ D*a) : a ≤ r^D := by
  have hpow : a^a ≤ (r^D)^a := by
    rw [← pow_mul]
    exact h.trans (Nat.pow_le_pow_right hr ht)
  by_contra! hn
  have gt := Nat.pow_lt_pow_left hn (show a ≠ 0 by omega)
  exact (not_lt_of_ge hpow) gt

def differences (prev : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (prev ^^ b) :: differences b bs

def parity (prev : Bool) : List Bool → Bool
  | [] => prev
  | b :: bs => parity (prev ^^ b) bs

theorem integrated (a : Bool) (xs : List Bool) :
    parity a (differences a xs) = xs.foldl (fun _ b => b) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hb : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> decide
    simp only [differences, parity, hb, List.foldl_cons, ih]

theorem activated_first_difference (p : Bool) :
    (true ^^ (p ^^ (p ^^ true))) = false := by cases p <;> decide

theorem output_bound {u R a b q : ℕ} (ha : a+1 ≤ u+R)
    (hb : b ≤ u+1) (hq : q+1 ≤ a+b) :
    q ≤ 2*u+R-1 := by omega

theorem target_bound {n J k R s : ℕ} (h : 2*J*(k-2) + 2 + s ≤ n)
    (hr : R ≤ s) :
    2*(J*(k-2)+1)+R-1 < n := by
  rw [mul_assoc] at h
  omega

end Suffix

#print axioms Suffix.moment_step
#print axioms Suffix.union_power
#print axioms Suffix.split_count
#print axioms Suffix.partition_loss
#print axioms Suffix.conflict_bound
#print axioms Suffix.thinning
#print axioms Suffix.density_sum
#print axioms Suffix.pair_slots
#print axioms Suffix.retention
#print axioms Suffix.one_survivor
#print axioms Suffix.capacity
#print axioms Suffix.integrated
#print axioms Suffix.activated_first_difference
#print axioms Suffix.output_bound
#print axioms Suffix.target_bound
