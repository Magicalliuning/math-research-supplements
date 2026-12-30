import Mathlib

/-!
Partial algebra and rigidity checks. No continuum or Gibbs hypotheses are
postulated here. The reduction from the cell complex and the integration
arguments are in the accompanying written proof.
-/
namespace LocalFlux
open Finset

/-- The Wilson charge estimate uses absolute values, not a quadratic
lower bound for one minus cosine. A single negative coefficient costs two. -/
theorem cost_jump {I : Type*} (s : Finset I) (z : I → ℤ)
    (bad : ∃ j ∈ s, z j < 0) :
    (∑ i ∈ s, z i) + 2 ≤ ∑ i ∈ s, |z i| := by
  obtain ⟨j,hj,h0⟩ := bad
  have hjump : 2 ≤ |z j| - z j := by
    rw [abs_of_neg h0]; omega
  have h := single_le_sum (f := fun i => |z i| - z i)
    (fun i _ => sub_nonneg.mpr (le_abs_self (z i))) hj
  rw [sum_sub_distrib] at h
  linarith

/-- In a column with signed sum one and nonnegative integral coefficients the lift is unique. -/
theorem one_lift {I : Type*} (s : Finset I) (z : I → ℤ)
    (hn : ∀ i ∈ s, 0 ≤ z i) (hs : ∑ i ∈ s, z i = 1) :
    ∃! i, i ∈ s ∧ z i = 1 := by
  classical
  have hb : ∀ i ∈ s, z i = 0 ∨ z i = 1 := by
    intro i hi
    have h := single_le_sum (f := z) hn hi
    have hip := hn i hi
    omega
  have hz : ∀ i ∈ s, z i = if z i = 1 then (1 : ℤ) else 0 := by
    intro i hi
    rcases hb i hi with h|h <;> simp [h]
  rw [sum_congr rfl hz, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  have hc : (s.filter (fun i => z i = 1)).card = 1 := by exact_mod_cast hs
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  refine ⟨j, mem_filter.mp (show j ∈ s.filter (fun i => z i = 1) by simp [hj]), ?_⟩
  intro i hi
  have hm : i ∈ s.filter (fun k => z k = 1) := mem_filter.mpr hi
  simpa [hj] using hm

/-- A lift in a product grid: vertical adjacency holds its first edge fixed,
horizontal adjacency holds its second edge fixed. Matching the outer row and
column then determines all cells. -/
theorem rigid_grid {X Y : Type*} (u : ℤ → ℤ → X) (v : ℤ → ℤ → Y)
    (a : ℤ → X) (b : ℤ → Y)
    (hu : ∀ i j, u i (j+1) = u i j) (hv : ∀ i j, v (i+1) j = v i j)
    (outside : ∀ i j, ∃ n : ℕ,
      u i (j+n) = a i ∧ v (i+n) j = b j) (i j : ℤ) :
    (u i j, v i j) = (a i, b j) := by
  have h (n : ℕ) : u i (j+n) = u i j ∧ v (i+n) j = v i j := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Int.natCast_succ, ← add_assoc, hu, hv]
      exact ih
  obtain ⟨n,hn,hn'⟩ := outside i j
  exact Prod.ext ((h n).1.symm.trans hn) ((h n).2.symm.trans hn')

/-- Budget after removing central flux, with a small error on the new energy. -/
theorem untilt {u v c q : ℝ}
    (h : u ≥ c*q + v - v/12) (β : ℝ) (hb : 0 ≤ β) :
    Real.exp (-β*(u-v)) ≤ Real.exp (-β*c*q) * Real.exp (β*v/12) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h hb]

/-- A contact correction written as the difference of a bump and its
change-of-variables partner has zero pairing against every exterior test. -/
theorem exterior_pairing {X : Type*} (I : (X → ℝ) → ℝ)
    (T : X → X) (ρ F G : X → ℝ)
    (linear : I (fun x => F x * G x - ρ x * (F (T x) * G (T x))) =
      I (fun x => F x * G x) - I (fun x => ρ x * (F (T x) * G (T x))))
    (transport : I (fun x => ρ x * (F (T x) * G (T x))) = I (fun x => F x * G x))
    (fix : ∀ x, G (T x) = G x) :
    I (fun x => (F x - ρ x * F (T x)) * G x) = 0 := by
  have p : (fun x => (F x - ρ x * F (T x)) * G x) =
      fun x => F x * G x - ρ x * (F (T x) * G (T x)) := by
    funext x
    rw [fix]; ring
  rw [p,linear,transport, sub_self]

/-- Dyadic positive-time ratio cost after a perturbation, using an absolute
bound at time one. -/
theorem dyadic_increment {x y a b : ℝ}
    (hx : x ≤ a + b) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (x-y) ≤ Real.sqrt a + Real.sqrt b := by
  exact (Real.sqrt_le_sqrt (show x-y ≤ a+b by linarith)).trans
    (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb),
      Real.sqrt_nonneg (a+b), Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)])

/-- Energy comparison when f and its transported partner are disjoint.
Here e and d are their update energies, z the squared norm of f. -/
theorem pair_bound {d e cross t z a b : ℝ}
    (hc : 0 ≤ e+2*cross+d) (he : e ≤ a*z) (hd : d ≤ b*z)
    (ht : z ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    e-2*cross+d ≤ 2*(a+b)*t := by
  nlinarith [mul_le_mul_of_nonneg_left ht (add_nonneg ha hb)]

/-- On auxiliary heat orbits, it suffices to arrange the sign at time one.
x, y are the test and slow-mode contributions to a scalar product. -/
theorem heat_overlap {x y err : ℝ} (hx : -err ≤ x) (hy : 1-err ≤ y) :
    1 - 2*err ≤ x+y := by linarith

/-- The local scalar lower bound against any link-exterior predictor,
when the function takes values one and zero on a pair of configurations. -/
theorem corner_pair (p r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r/2 ≤ (1-p)^2 + r*p^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (1-p)),
    mul_nonneg hr (sq_nonneg (p-1/2))]

/-- The coefficient lost in shifting the flux can be paid by the
one-twelfth exponential moment of the shifted background. -/
theorem flux_budget {c q u v d : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) (hs : d ≤ 1/20)
    (h : c*q + (1 - d^2/2)*v - d*(d*v) ≤ u) :
    c*q + v - v/12 ≤ u := by
  have hc : 0 ≤ 1/12 - 3*d^2/2 := by nlinarith
  linarith [mul_nonneg hc hv]

/-- If the cost tends to zero for a unit vector, the spectral weight
outside a fixed low window goes to zero by this scalar estimate. -/
theorem spectral_test {ε μ low high k : ℝ}
    (he : 0 < ε) (hk : 0 ≤ k)
    (ha : ε * high^2 ≤ μ)
    (hp : 1 ≤ low + k * high) :
    1 - k * Real.sqrt (μ/ε) ≤ low := by
  have hs : high ≤ Real.sqrt (μ/ε) :=
    le_trans (le_abs_self high) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ he).2 (by linarith)))
  linarith [mul_le_mul_of_nonneg_left hs hk]

end LocalFlux

#print axioms LocalFlux.cost_jump
#print axioms LocalFlux.one_lift
#print axioms LocalFlux.rigid_grid
#print axioms LocalFlux.untilt
#print axioms LocalFlux.exterior_pairing
#print axioms LocalFlux.dyadic_increment
#print axioms LocalFlux.pair_bound
#print axioms LocalFlux.heat_overlap
#print axioms LocalFlux.corner_pair
#print axioms LocalFlux.flux_budget
#print axioms LocalFlux.spectral_test
