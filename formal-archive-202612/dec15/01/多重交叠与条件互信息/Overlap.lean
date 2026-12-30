import Mathlib

/- Local proofs for the overlap inequalities. No graph-theoretic assumptions
   beyond the explicitly supplied scalar bounds are introduced here. -/
namespace E86Overlap
open Finset
variable {ι : Type*}

theorem parallel_hinges (a b : ℝ) :
    max (2*a-1) 0 * max (2*b-1) 0 ≤ max (a+b-1) 0 ^ 2 := by
  by_cases h : 2*a-1 ≤ 0
  · rw [max_eq_right h, zero_mul]
    exact sq_nonneg _
  by_cases g : 2*b-1 ≤ 0
  · rw [max_eq_right g, mul_zero]
    exact sq_nonneg _
  rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge g),
    max_eq_left (show 0 ≤ a+b-1 by linarith)]
  nlinarith [sq_nonneg (a-b)]

theorem square_budget (u w q r e₁ e₂ : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 0 ≤ r) (ha : u^2*q ≤ 2*e₁) (hb : w ≤ q+r) (hc : r^2 ≤ 2*e₂) :
    u^2*w^2 ≤ 4*(e₁+e₂) := by
  have h : u*w ≤ u*q+r := by
    nlinarith [mul_le_mul_of_nonneg_left hb hu, mul_le_mul_of_nonneg_right hu1 hr]
  have h' := pow_le_pow_left₀ (mul_nonneg hu hw) h 2
  have hq' : q^2 ≤ q := by nlinarith
  have huq := mul_le_mul_of_nonneg_left hq' (sq_nonneg u)
  nlinarith [sq_nonneg (u*q-r)]

theorem log_cell (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    (Real.sqrt q - Real.sqrt p)^2 ≤ p * Real.log (p/q) + q - p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [Real.sq_sqrt hq]
  have hq' := hs h
  have a := Real.sqrt_pos.mpr h
  have b := Real.sqrt_pos.mpr hq'
  have hl := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne', Real.log_sqrt hq, Real.log_sqrt hp] at hl
  have hmul : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    rw [← mul_div_assoc, div_eq_iff a.ne']
    nlinarith [congrArg (fun t => t * Real.sqrt q) (Real.sq_sqrt hp)]
  rw [Real.log_div h.ne' hq'.ne']
  have hmain := mul_le_mul_of_nonneg_left hl hp
  rw [mul_sub p (Real.sqrt q / Real.sqrt p), hmul] at hmain
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem norm_shift (s : Finset ι) (x y : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i + y i)^2) ≤
      Real.sqrt (∑ i ∈ s, x i^2) + Real.sqrt (∑ i ∈ s, y i^2) := by
  have a : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have b : 0 ≤ ∑ i ∈ s, y i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have h := Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s x y)
  rw [Real.sqrt_mul a] at h
  have hh : (∑ i ∈ s, (x i + y i)^2) =
      (∑ i ∈ s, x i^2) + 2 * (∑ i ∈ s, x i*y i) + ∑ i ∈ s, y i^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [hh,add_sq, Real.sq_sqrt a, Real.sq_sqrt b]
  linarith

/-- For any finite probability tables P << Q, bounded test h in [0,1].
    The law Q may be a constructed comparison law. -/
theorem comparison (s : Finset ι) (p q h : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hm : (∑ i ∈ s, p i) = ∑ i ∈ s, q i)
    (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1) :
    Real.sqrt (∑ i ∈ s, h i * q i) ≤ Real.sqrt (∑ i ∈ s, h i * p i) +
      Real.sqrt (∑ i ∈ s, p i * Real.log (p i / q i)) := by
  let x := fun i => Real.sqrt (h i) * Real.sqrt (p i)
  let y := fun i => Real.sqrt (h i) * (Real.sqrt (q i) - Real.sqrt (p i))
  have ha : (∑ i ∈ s, (x i + y i)^2) = ∑ i ∈ s, h i * q i := by
    refine sum_congr rfl ?_
    intro i hi
    have hxy : x i + y i = Real.sqrt (h i) * Real.sqrt (q i) := by dsimp [x,y]; ring
    rw [hxy, mul_pow, Real.sq_sqrt (hh i hi).1, Real.sq_sqrt (hq i hi)]
  have hb : (∑ i ∈ s, x i^2) = ∑ i ∈ s, h i * p i := by
    refine sum_congr rfl ?_
    intro i hi
    dsimp [x]
    rw [mul_pow,Real.sq_sqrt (hh i hi).1, Real.sq_sqrt (hp i hi)]
  have hc : (∑ i ∈ s, y i^2) ≤
      ∑ i ∈ s, (p i * Real.log (p i/q i) + q i - p i) := by
    refine sum_le_sum ?_
    intro i hi
    dsimp [y]
    rw [mul_pow,Real.sq_sqrt (hh i hi).1]
    exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (hh i hi).2)
      (log_cell _ _ (hp i hi) (hq i hi) (hs i hi))
  rw [sum_sub_distrib,sum_add_distrib,hm,add_sub_cancel_right] at hc
  have hh' := norm_shift s x y
  rw [ha,hb] at hh'
  exact hh'.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hc))

theorem bridge_cost (t d e info : ℝ) (hi : 0 ≤ info)
    (h : t^2 - d ≤ 4*Real.sqrt e + Real.sqrt info) :
    max (t^2 - d - 4*Real.sqrt e) 0 ^ 2 ≤ info := by
  have hx : max (t^2 - d - 4*Real.sqrt e) 0 ≤ Real.sqrt info :=
    max_le (by linarith) (Real.sqrt_nonneg _)
  simpa only [Real.sq_sqrt hi] using pow_le_pow_left₀ (le_max_right _ 0) hx 2

theorem history_cost (t d e l : ℝ) (hd : d ≤ t^2/8)
    (he : e ≤ t^4/256) (hl : l ≤ t^4/8) :
    t^4/4 ≤ max (t^2 - d - 4*Real.sqrt e) 0 ^ 2 - l := by
  have h : Real.sqrt e ≤ t^2/16 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  have h1 : 5*t^2/8 ≤ max (t^2 - d - 4*Real.sqrt e) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  linarith [show 0 ≤ t^4 by positivity]

/-- The measurable pivot is shared on both paths. The conditional product
    under the comparison law averages the square of the same quantity. -/
theorem common_bridge (s : Finset ι) (weight u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i) (hm : ∑ i ∈ s, weight i = 1) :
    (∑ i ∈ s, weight i * u i)^2 ≤ ∑ i ∈ s, weight i * u i^2 := by
  let a := ∑ i ∈ s, weight i * u i
  have h : 0 ≤ ∑ i ∈ s, (weight i * u i^2 -
      2*a*(weight i*u i) + a^2*weight i) := by
    apply sum_nonneg
    intro i hi
    have hz := mul_nonneg (hw i hi) (sq_nonneg (u i - a))
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm] at h
  dsimp [a] at h
  linarith

/-- Remove the diagonal when averaging two distinct neighbours. -/
theorem distinct_star (n u m : ℝ) (hn : 1 < n) (hm : m ≤ 1) :
    u^2 - 1/(n-1) ≤ (n*u^2 - m)/(n-1) := by
  have hp : 0 < n-1 := by linarith
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith [sq_nonneg u]

/-- The interval version of the energy argument, for arbitrary finite arrays. -/
theorem aggregate (s : Finset ι) (u d v : ι → ℝ) (t : ℝ)
    (hh : ∀ i ∈ s, t^2 ≤ u i + (d i + v i))
    (hv : ∑ i ∈ s, v i ^ 2 ≤ 4) :
    t^2 * Real.sqrt s.card ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) +
      Real.sqrt (∑ i ∈ s, d i ^ 2) + 2 := by
  have ha : ∑ _i ∈ s, (t^2)^2 ≤ ∑ i ∈ s, (u i + (d i + v i))^2 :=
    sum_le_sum (fun i hi => pow_le_pow_left₀ (sq_nonneg t) (hh i hi) 2)
  have hb := Real.sqrt_le_sqrt ha
  rw [sum_const, nsmul_eq_mul, Real.sqrt_mul (by positivity : (0:ℝ) ≤ s.card),
    Real.sqrt_sq (sq_nonneg t)] at hb
  have hc := norm_shift s u (fun i => d i + v i)
  have hd := norm_shift s d v
  have he : Real.sqrt (∑ i ∈ s, v i ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  linarith

theorem witness_constants :
    let b : ℝ := 1/2
    let l : ℝ := 1 / 2^22
    (1-b^8)/64 > 1/80 ∧
    1/80 - 1/1024 - 4*Real.sqrt l ≥ 1/128 ∧
    1/48 - (1/1024)^2 - 4*Real.sqrt l ≥ 1/128 ∧
    1/32 - 16*l ≥ 1/40 ∧ 64*l/b^4 < 1/100 ∧ (1/80:ℝ)^2 / 4 = 1/25600 := by
  have hr : Real.sqrt (1 / 2^22) = 1/2048 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  dsimp only
  rw [hr]
  norm_num

#print axioms parallel_hinges
#print axioms square_budget
#print axioms log_cell
#print axioms norm_shift
#print axioms comparison
#print axioms bridge_cost
#print axioms history_cost
#print axioms common_bridge
#print axioms distinct_star
#print axioms aggregate
#print axioms witness_constants
end E86Overlap
