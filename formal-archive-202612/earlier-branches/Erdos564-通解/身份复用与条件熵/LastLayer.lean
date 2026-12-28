import Mathlib.Tactic

namespace LastLayer

/-- Contribution of a pure root in the half admitting an arbitrary
outside singleton. The numerator counts ordered compatible pairs. -/
theorem pure (n d m : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hdn : d ≤ n)
    (hm : 0 ≤ m) (hm' : m ≤ d^2) :
    d ≤ (2*n*d+m)/(n+d) ∧ (2*n*d+m)/(n+d) ≤ 2*d := by
  rw [le_div_iff₀ (by positivity : 0 < n+d), div_le_iff₀ (by positivity : 0 < n+d)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hdn hd]
  · nlinarith

/-- The two normalized inequalities derived by counting in the doubled host.
The layer index s is the size of the clique *before* erasing a point. -/
structure Step (s : ℕ) (u r v t : ℝ) : Prop where
  size : 2 ≤ s
  nonneg : 0 ≤ r
  nextRate : 0 ≤ t
  nextProb : 0 ≤ v
  low : (s : ℝ)*u + r ≤ (s + 1 + 2*r)*v
  high : ((s : ℝ) + 1 + 2*r)*v ≤ s*u + 3*r
  drop : 2*((s : ℝ) + 1 + 2*r)*t ≤ (s+4)*r

/-- Contracting ratio, including both small initial layers. -/
theorem contraction {s : ℕ} {u r v t : ℝ} (h : Step s u r v t) :
    t ≤ r ∧ (5 ≤ s → 4*t ≤ 3*r) := by
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast h.size
  have h0 : 2*((s : ℝ)+1)*t ≤ (s+4)*r := by
    nlinarith [h.drop, mul_nonneg h.nonneg h.nextRate]
  constructor
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2*(s+1) by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hs h.nonneg]
  · intro h5
    have hs' : (5 : ℝ) ≤ s := by exact_mod_cast h5
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s+1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hs' h.nonneg]

def cost (s : ℕ) : ℝ := 12 + 3 * ((5 - s : ℕ) : ℝ)

theorem potential {s : ℕ} {u r v t : ℝ} (h : Step s u r v t) :
    ((s : ℝ)+1)*v + cost (s+1)*t ≤ s*u + cost s*r := by
  have h0 : ((s : ℝ)+1)*v ≤ s*u + 3*r := by
    nlinarith [h.high, mul_nonneg h.nonneg h.nextProb]
  rcases contraction h with ⟨h1, h2⟩
  by_cases h5 : 5 ≤ s
  · have e : 5 - s = 0 := by omega
    have e' : 5 - (s+1) = 0 := by omega
    simp only [cost, e, e', Nat.cast_zero, mul_zero, add_zero]
    linarith [h2 h5]
  · have e : 5 - s = 5 - (s+1) + 1 := by omega
    unfold cost
    rw [e, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg (α := ℝ) (5 - (s+1)))]

/-- An invariant in the reverse direction for all iterations. -/
theorem lower {s : ℕ} {u r v t a : ℝ} (h : Step s u r v t)
    (ha : a ≤ s*u) (hb : 2*a ≤ (s : ℝ)+1) :
    a ≤ ((s : ℝ)+1)*v := by
  have hr := h.nonneg
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (s : ℝ)+1+2*r by positivity)
  have n := mul_le_mul_of_nonneg_left h.low (by positivity : (0 : ℝ) ≤ s+1)
  nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ s+1),
    mul_le_mul_of_nonneg_right hb hr]

/-- Iteration, conditional only on the two counting inequalities at each step. -/
theorem iterate (u r : ℕ → ℝ) (s q : ℕ) (hs : 2 ≤ s) (hsq : s ≤ q)
    (hn : 0 ≤ r s) (hru : r s ≤ u s)
    (step : ∀ j, s ≤ j → j < q → Step j (u j) (r j) (u (j+1)) (r (j+1))) :
    (q : ℝ)*u q ≤ ((s : ℝ)+21)*u s ∧
    (2*u s ≤ 1 → (s : ℝ)*u s ≤ (q : ℝ)*u q) := by
  have key (j : ℕ) (hj : s ≤ j) (hq : j ≤ q) :
      (0 ≤ r j) ∧
      ((j : ℝ)*u j + cost j*r j ≤ s*u s + cost s*r s) ∧
      (2*u s ≤ 1 → (s : ℝ)*u s ≤ (j : ℝ)*u j) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hn, le_rfl, fun _ => le_rfl⟩
    | succ j hj ih =>
      have h := step j hj hq
      obtain ⟨_, hi, hl⟩ := ih (by omega)
      rw [Nat.cast_succ]
      refine ⟨h.nextRate, (potential h).trans hi, ?_⟩
      intro hu
      apply lower h (hl hu)
      have hsj : (s : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) s)]
  obtain ⟨hnq, hi, hl⟩ := key q hsq le_rfl
  refine ⟨?_, hl⟩
  have h2 : (5-s : ℕ) ≤ 3 := by omega
  have h3 : (((5-s : ℕ) : ℝ)) ≤ 3 := by exact_mod_cast h2
  have hc : cost s ≤ 21 := by unfold cost; linarith
  have hnn : 0 ≤ cost q := by unfold cost; positivity
  nlinarith [mul_nonneg hnn hnq, mul_le_mul_of_nonneg_right hc hn]

#print axioms pure
#print axioms contraction
#print axioms potential
#print axioms lower
#print axioms iterate
end LastLayer
