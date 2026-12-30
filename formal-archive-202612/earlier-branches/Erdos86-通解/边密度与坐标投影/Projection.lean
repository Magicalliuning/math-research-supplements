import Mathlib.Tactic

/- Finite projection identities for a weighted active set of directions.
The cube interpretation and the Parseval summation are in the note. -/
namespace E86Projection
open Finset
noncomputable section

/-- Cross-energy of the alternating square differences. -/
theorem cross_energy {ι : Type*} [Fintype ι] (p f g : ι → ℝ) :
    (∑ i, ∑ k, p i * p k * (f i - f k) * (g i - g k)) / 2 =
      (∑ i, p i) * (∑ i, p i*f i*g i) - (∑ i, p i*f i) * (∑ i, p i*g i) := by
  have row (i : ι) :
      (∑ k, p i * p k * (f i - f k) * (g i - g k)) =
      p i*f i*g i * (∑ k, p k) + p i * (∑ k, p k*f k*g k) -
        p i*f i * (∑ k, p k*g k) - p i*g i * (∑ k, p k*f k) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intros; ring
  simp_rw [row]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib]
  simp only [← sum_mul]
  ring

/-- Weighted Cauchy in the unnormalized active directions. -/
theorem active_cauchy {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i*f i)^2 ≤ (∑ i, p i) * (∑ i, p i*(f i)^2) := by
  have h := cross_energy p f f
  have t : 0 ≤ ∑ i, ∑ k, p i * p k * (f i - f k) * (f i - f k) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    rw [mul_assoc, ← sq]
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  simp_rw [mul_assoc (p _) (f _) (f _), ← sq] at h
  nlinarith

/-- The auxiliary direction supplies a second factor of active mass. -/
theorem double_projection (q z j d : ℝ) (hq : 0 < q)
    (h : d^2 ≤ q*(q*z-j)) :
    (d/q)^2 + j/q ≤ z := by
  rw [div_pow, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < q^2)]
  have e : (z-j/q)*q^2 = q*(q*z-j) := by field_simp
  rwa [e]

/-- Centered first moment in terms of complete and two-opposite squares. -/
theorem score (p β b δ V c a o R G : ℝ)
    (hb : β = 2*p-1) (hδ : δ = 2*(p-b))
    (hR : R = a+c-o) (hG : G = β+β^2+V-2*R-β*δ) :
    G = 2*β*b + V + 2*o - 2*(a+c) := by
  rw [hG,hδ,hR,hb]; ring

/-- Interpolating the signed and unsigned overlap energies. -/
theorem signed_budget {ι : Type*} [Fintype ι] (q J K : ι → ℝ)
    (hq : ∀ s, 0 < q s) (hK : ∀ s, 0 ≤ K s)
    (h : ∀ s, K s ≤ q s * J s) :
    (∑ s, K s / q s)^2 ≤ (∑ s, K s) * (∑ s, J s / q s) := by
  have e : ∀ s, K s / q s = K s * (q s)⁻¹ := fun s => div_eq_mul_inv _ _
  simp_rw [e]
  refine (active_cauchy K (fun s => (q s)⁻¹) hK).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => hK i)
  refine sum_le_sum fun s _ => ?_
  have hqs := hq s
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hqs]
  nlinarith [mul_le_mul_of_nonneg_left (h s) hqs.le]

/-- The endpoint weights on a projected face telescope. -/
theorem project_sum (r : ℕ) (q b d c : ℝ) (h : d+c=q*b) :
    (∑ k ∈ range r, (1-q)^k*(d+c)) = (1-(1-q)^r)*b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, h, pow_succ]
    ring

/-- Uniform tail despite arbitrarily small active mass. -/
theorem tail (r : ℕ) (q : ℝ) (hq : 0 ≤ q) (hp : q ≤ 1) :
    (2*(r:ℝ)+1)*q*((1-q)^r)^2 ≤ 1 := by
  let k := 2*r
  have h1 : 0 ≤ 1-q := sub_nonneg.mpr hp
  have h2 : 1-q ≤ 1 := sub_le_self _ hq
  have step (i : ℕ) (hi : i ∈ range (k+1)) :
      (1-q)^k*q ≤ (1-q)^i*q :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h1 h2 (Nat.le_of_lt_succ (mem_range.mp hi))) hq
  have h := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul] at h
  have s := project_sum (k+1) q 1 q 0 (by ring)
  simp only [add_zero,mul_one] at s
  rw [s] at h
  have eq : (1-q)^k = ((1-q)^r)^2 := by rw [← pow_mul, Nat.mul_comm r 2]
  rw [eq] at h
  dsimp [k] at h
  push_cast at h
  nlinarith [pow_nonneg h1 (2*r+1)]

/-- Optimization after adding a multiple of the endpoint projection. -/
theorem projected_budget (δ β a h : ℝ) (hh : h = 1-δ-β^2) (hp : 0 < h)
    (ha : a = δ*β/h) :
    δ*(1-δ)-2*a*δ*β+a^2*h = δ*((1-δ)^2-β^2)/h := by
  rw [ha]
  field_simp
  rw [hh]
  ring

end
end E86Projection

#print axioms E86Projection.cross_energy
#print axioms E86Projection.active_cauchy
#print axioms E86Projection.double_projection
#print axioms E86Projection.score
#print axioms E86Projection.signed_budget
#print axioms E86Projection.project_sum
#print axioms E86Projection.tail
#print axioms E86Projection.projected_budget
