import Mathlib

/-!
The finite, unweighted gradient lift is valid even at zero update rates.
Analytic propagation, equilibrium bounds and limits are in the note.
-/
namespace OneBox

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

def lift (D : I → V →ₗ[ℝ] V) (near : I → I → Prop) [DecidableRel near]
    (w : I → ℝ) (u : I → V) (i : I) : V :=
  ∑ j, w j • (if near i j then D i (D j (u j)) else D j (u i))

theorem intertwine (D : I → V →ₗ[ℝ] V) (near : I → I → Prop) [DecidableRel near]
    (hp : ∀ i x, D i (D i x) = D i x)
    (hc : ∀ i j, ¬near i j → ∀ x, D i (D j x) = D j (D i x))
    (w : I → ℝ) (x : V) (i : I) :
    lift D near w (fun j => D j x) i = D i (∑ j, w j • D j x) := by
  rw [lift, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul]
  by_cases h : near i j
  · simp only [if_pos h, hp]
  · simp only [if_neg h, hc i j h x]

theorem symmetric_defect (a b x y : ℝ) (h : x * y = 1) :
    (b^2*x^2 + a^2*y^2)/2 - a*b = (b*x-a*y)^2/2 := by
  linear_combination a*b*h

theorem row_cost {a b x y h t : ℝ} (hxy : x*y = 1)
    (ha : |a| ≤ 1) (hab : |b-a| ≤ h) (hx : |x| ≤ 2)
    (hd : |x-y| ≤ 2*t*h) :
    (b^2*x^2+a^2*y^2)/2-a*b ≤ 4*h^2*(1+t^2) := by
  rw [symmetric_defect a b x y hxy]
  have h0 : 0 ≤ h := (abs_nonneg _).trans hab
  have h1 : |b*x-a*y| ≤ h*2 + 2*t*h := by
    calc
      _ = |(b-a)*x+a*(x-y)| := by ring_nf
      _ ≤ |(b-a)*x| + |a*(x-y)| := abs_add_le _ _
      _ ≤ h*2 + 1*(2*t*h) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hab hx (abs_nonneg _) h0)
          (mul_le_mul ha hd (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  nlinarith only [h2, sq_nonneg (h - t*h)]

theorem energy_comparison (d f : ℝ) :
    -2*d^2 + 2*d*f ≤ f^2 := by
  nlinarith [sq_nonneg (d-f), sq_nonneg d]

theorem cutoff_rate_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1-b^2)^2 ≤ 1 := by
  have h1 : b^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg b]

theorem first_contact {u v err : ℝ} (hu : 0 ≤ u)
    (h : v = 2 * (1 + u)) (he : v ≤ u + err) (hs : err ≤ 1) :
    False := by linarith

theorem static_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P K : E →ₗ[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hK : ∀ x, ‖P (K x)‖ ≤ ‖x‖) (f u : E) :
    ‖P f‖ ≤ ‖f-K u‖ + ‖u‖ := by
  calc
    ‖P f‖ = ‖P (f-K u) + P (K u)‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖P (f-K u)‖ + ‖P (K u)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hP _) (hK _)

end OneBox
#print axioms OneBox.intertwine
#print axioms OneBox.symmetric_defect
#print axioms OneBox.row_cost
#print axioms OneBox.energy_comparison
#print axioms OneBox.cutoff_rate_bound
#print axioms OneBox.first_contact
#print axioms OneBox.static_witness
