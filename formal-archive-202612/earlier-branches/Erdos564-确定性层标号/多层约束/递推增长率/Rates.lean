import Mathlib.Tactic

/- Local lemmas for the two clique budgets and the rate bound. -/
namespace RuleRates

theorem opposed_no_double {c a b : Bool} (h : a ≠ b)
    (ha : a = c) (hb : b = c) : False :=
  h (ha.trans hb.symm)

theorem expand_selected {a r : ℕ} (ha : 1 ≤ a) :
    (r+1)+(a-1) = a+r := by omega

theorem cost_drop {a b a' b' u v : ℕ} (h : 1 ≤ u+v)
    (h₁ : a'+u ≤ a) (h₂ : b'+v ≤ b) : a'+b' < a+b := by omega

theorem agreement {a b x y u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u ≤ b) (hv : v ≤ b)
    (hs : x+y ≤ a) : x*u/(a*b) + y*v/(a*b) ≤ 1 := by
  rw [← add_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hx, mul_le_mul_of_nonneg_left hv hy,
    mul_le_mul_of_nonneg_right hs hb.le]

theorem half_round_edge {z x y : ℝ} (hs : x+y ≤ 1) (hx : 1-z < x) : y < z := by
  linarith

theorem half_means (x : ℝ) :
    2*x*(1/2) = x ∧ (2*x-1) + (2-2*x)*(1/2) = x := by
  constructor <;> ring

theorem rounded_sum {B k p c : ℝ} (hB : 0 < B) (hk : k ≤ B) (hp : p ≤ 1)
    (hc : c ≤ k*(1-p)) : p + c/B ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hp)
  rw [← le_sub_iff_add_le', div_le_iff₀ hB]
  linarith

theorem induction_sum {ι : Type} (I : Finset ι) {W : ℝ} (hW : 0 ≤ W)
    (u p : ι → ℝ) (h : ∀ i ∈ I, u i ≤ p i * W) (hp : ∑ i ∈ I, p i ≤ 1) :
    ∑ i ∈ I, u i ≤ W := by
  calc ∑ i ∈ I, u i ≤ ∑ i ∈ I, p i * W := Finset.sum_le_sum h
       _ = (∑ i ∈ I, p i) * W := (Finset.sum_mul I p W).symm
       _ ≤ W := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hW

theorem active_mix {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ*a+(1-θ)*b = 0 := by
  have h : 0 < b-a := by linarith
  refine ⟨b/(b-a), by positivity, (div_le_iff₀ h).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem supporting_cost {s t x y a b k : ℝ}
    (ha : x = 0 ∨ a = k*s) (hb : y = 0 ∨ b = k*t) :
    x*a+y*b = k*(s*x+t*y) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb] <;> ring

theorem direction_preserved (s t x y z : ℝ) :
    s*(x+t*z) + t*(y-s*z) = s*x + t*y := by ring

theorem room {n h s D k a : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ h)
    (hD : 0 ≤ D) (ha : a ≤ k*s) (hcost : D*k ≤ n-h) :
    D*a + h ≤ s*n := by
  have hp : 0 ≤ s := by linarith
  linarith only [mul_le_mul_of_nonneg_left ha hD,
    mul_le_mul_of_nonneg_right hcost hp, mul_le_mul_of_nonneg_right hs hh]

theorem stopping {q k a u : ℕ} (hak : a+q ≤ k) (hu : u < q) :
    a+u+1 ≤ k := by omega

theorem threshold {a b k q : ℕ} (h : k-q < a ∨ k-q < b) :
    k-q+1 ≤ a+b := by omega

theorem probabilities {n m : ℝ} (hm : 0 < m) (h : 1 ≤ n*(1/m)) : m ≤ n := by
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hm] at h
  simpa only [one_mul] using h

theorem clique_cost {s j k : ℕ} (hs : 1 ≤ s) (h : s-1 ≤ 2*k) (hk : k ≤ j) :
    s ≤ 2*j+1 := by omega

theorem growth_bound {x y q d L : ℝ} (hq : 1 ≤ q)
    (h : x+y ≤ 4*d+2) :
    x*(q-1)+y*(q-1)+L ≤ (4*d+2)*(q-1)+L := by
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hq)]

theorem power_step (j h : ℕ) :
    1+j*(h-1)+(h-1) = 1+(j+1)*(h-1) := by
  rw [Nat.add_mul]
  omega

end RuleRates

#print axioms RuleRates.opposed_no_double
#print axioms RuleRates.expand_selected
#print axioms RuleRates.cost_drop
#print axioms RuleRates.agreement
#print axioms RuleRates.half_round_edge
#print axioms RuleRates.half_means
#print axioms RuleRates.rounded_sum
#print axioms RuleRates.induction_sum
#print axioms RuleRates.active_mix
#print axioms RuleRates.supporting_cost
#print axioms RuleRates.direction_preserved
#print axioms RuleRates.room
#print axioms RuleRates.stopping
#print axioms RuleRates.threshold
#print axioms RuleRates.probabilities
#print axioms RuleRates.clique_cost
#print axioms RuleRates.growth_bound
#print axioms RuleRates.power_step
