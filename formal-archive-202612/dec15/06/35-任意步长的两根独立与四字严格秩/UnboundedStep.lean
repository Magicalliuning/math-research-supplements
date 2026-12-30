import Mathlib

/-! Local algebra for the two-root theorem and the four-word rank deduction. -/
namespace A402459.UnboundedStep

theorem root_difference {R : Type*} [CommRing R] (x y a b : R) :
    (a+b)*(y-x) - (a-b)*(y+x) = -2*(a*x-b*y) := by ring

theorem gcd_lift (g h q u v a b : ℤ) (hg : g ≠ 0)
    (hq : q = g^2*h) (hm : q ∣ a*(g*u)-b*(g*v)) :
    g ∣ a*u-b*v := by
  obtain ⟨w,hw⟩ := hm
  refine ⟨h*w, ?_⟩
  apply mul_left_cancel₀ hg
  rw [hq] at hw
  linear_combination hw

theorem ratios (m q : ℝ) (hs : q < 3*m)
    (hl : 2*m < q) :
    2/5 ≤ m/(m+q/2) ∧ m/(m+q/2) < 1/2 := by
  have hp : 0 < m+q/2 := by linarith
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem leading_digits (a b : ℕ) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
    ¬ (2/5 ≤ ((a:ℝ)/b)^2 ∧ ((a:ℝ)/b)^2 ≤ 1/2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem aligned (u v a b c d : ℚ) (hu : u ≠ 0)
    (h : u*a = v*b) (k : u*c = v*d) : a*d = b*c := by
  apply mul_left_cancel₀ hu
  linear_combination d*h - b*k

theorem coprime_grid (p r i j : ℕ) (h : p.Coprime r)
    (hi : i < r) (hj : j < r) (he : p*i % r = p*j % r) : i = j := by
  have hv : Nat.ModEq r (p*i) (p*j) := he
  have hr : Nat.ModEq r i j := Nat.ModEq.cancel_left_of_coprime h.symm hv
  exact hr.eq_of_lt_of_lt hi hj

theorem short_period_zero {α : Type*} [Zero α] (f : ℕ → α) (a p : ℕ)
    (hp : 0 < p) (hper : ∀ i j, i % p = j % p → f i = f j)
    (hz : ∀ j, a ≤ j → j < a+p → f j = 0) (i : ℕ) : f i = 0 := by
  let t := (i + p - a%p)%p
  have h1 : a%p < p := Nat.mod_lt _ hp
  have ht : t < p := Nat.mod_lt _ hp
  have h2 : (a + t)%p = i%p := by
    dsimp [t]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    rw [show a%p + (i+p-a%p) = i+p by omega, Nat.add_mod_right]
  rw [hper i (a+t) h2.symm]
  exact hz _ (by omega) (by omega)

theorem four_terms {R : Type*} [CommRing R] (x y a b c f : R) :
    let d := y-x
    let q := 2*(y-x)*(y+x)
    16*d^2*(a*x+b*y+c*x^2+f*x*y) =
     4*d*((a+b)*q+2*(b-a)*d^2) + (q-2*d^2)*((c+f)*q+2*(f-c)*d^2) := by
  dsimp
  ring

theorem rank_count (J r : ℕ) (hp : 0 < J) (hr : r ≤ 2*(J-1)) :
    2*J+2 ≤ 4*J-r := by omega

#print axioms root_difference
#print axioms gcd_lift
#print axioms ratios
#print axioms leading_digits
#print axioms aligned
#print axioms coprime_grid
#print axioms short_period_zero
#print axioms four_terms
#print axioms rank_count
end A402459.UnboundedStep
