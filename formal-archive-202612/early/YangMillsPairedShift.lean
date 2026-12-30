import YangMillsCycleConditional

namespace YangMillsPairedShift
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink
open MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius

private theorem real_conj_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.conjTranspose.trace.re = A.trace.re := by
  simp [Matrix.trace_conjTranspose]

open scoped ComplexOrder in
private theorem trace_contraction {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℂ)
    (ha : A.conjTranspose * A = 1) :
    (A * (D * D.conjTranspose)).trace.re ≤ (D * D.conjTranspose).trace.re := by
  let B := D.conjTranspose * (A * D)
  have hr := (Matrix.posSemidef_conjTranspose_mul_self (D - A * D)).trace_nonneg
  have hp : 0 ≤ ((D - A * D).conjTranspose * (D - A * D)).trace.re := hr.1
  have cancel : (A * D).conjTranspose * (A * D) = D.conjTranspose * D := by
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc A.conjTranspose, ha, one_mul]
  have eqn : (D - A * D).conjTranspose * (D - A * D) =
      D.conjTranspose * D - B - B.conjTranspose + D.conjTranspose * D := by
    dsimp only [B]
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub]
    rw [cancel]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    abel
  rw [eqn, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re,
    Complex.sub_re, Complex.sub_re, real_conj_trace] at hp
  have eqB : B.trace = (A * (D * D.conjTranspose)).trace := by
    dsimp only [B]
    rw [Matrix.trace_mul_comm D.conjTranspose, mul_assoc]
  rw [eqB, Matrix.trace_mul_comm D.conjTranspose] at hp
  linarith

/-- Paired left translations of a single normalized trace. -/
theorem penalty_pair {g : GaugeGroup} (h u : g.image) :
    penalty (h*u) + penalty (h⁻¹*u) - 2*penalty u ≤ 2*penalty h := by
  let A := u.val.val
  let H := h.val.val
  have hu : A.conjTranspose * A = 1 := Matrix.mem_unitaryGroup_iff'.mp u.val.property
  have hh : H * H.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp h.val.property
  have hp := trace_contraction A (1-H) hu
  have expand : (1-H) * (1-H).conjTranspose = 1-H-H.conjTranspose+1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, sub_mul, one_mul, mul_one, hh]
    abel
  rw [expand, mul_add, mul_sub, mul_sub, mul_one] at hp
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
    real_conj_trace, Matrix.trace_one, Complex.natCast_re] at hp
  rw [Matrix.trace_mul_comm A H, Matrix.trace_mul_comm A H.conjTranspose] at hp
  have hd : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  change (1 - (H*A).trace.re / _) + (1 - (H.conjTranspose*A).trace.re / _) -
      2*(1-A.trace.re / _) ≤ 2*(1-H.trace.re / _)
  field_simp [hd.ne']
  simp at hp
  push_cast at *
  linarith

/-- Positive and negative pivot orientations have the same paired bound. -/
theorem staple_pair {g : GaugeGroup} (a b h u : g.image) (forward : Bool) :
    let S := fun x : g.image => penalty (a * (if forward then x else x⁻¹) * b)
    S (h*u) + S (h⁻¹*u) - 2*S u ≤ 2*penalty h := by
  have cyclic (v w : g.image) : penalty (v*w) = penalty (w*v) := by
    unfold penalty
    rw [show (v*w).val.val = v.val.val*w.val.val by rfl, Matrix.trace_mul_comm]
    rfl
  cases forward with
  | true =>
    simp only [↓reduceIte]
    simpa only [mul_assoc] using
      (show penalty (a*(h*u)*b) + penalty (a*(h⁻¹*u)*b) - 2*penalty (a*u*b) ≤ _ from by
        simp only [mul_assoc]
        rw [cyclic a, cyclic a, cyclic a]
        simpa only [mul_assoc] using penalty_pair h (u*b*a))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_inv_rev, inv_inv]
    rw [cyclic (a * (u⁻¹ * h⁻¹)), cyclic (a * (u⁻¹ * h)), cyclic (a * u⁻¹)]
    simp only [← mul_assoc]
    rw [cyclic _ h⁻¹, cyclic _ h]
    simpa only [add_comm, mul_assoc] using penalty_pair h (b*a*u⁻¹)

theorem pair_weight {Splus Sminus S β b : ℝ} (hb : 0 ≤ β) (hs : Splus+Sminus-2*S ≤ b) :
    2*Real.exp (-β*b/2)*Real.exp (-β*S) ≤ Real.exp (-β*Splus)+Real.exp (-β*Sminus) := by
  let x := Real.exp (-β*Splus/2)
  let y := Real.exp (-β*Sminus/2)
  have hxy : Real.exp (-β*b/2)*Real.exp (-β*S) ≤ x*y := by
    dsimp only [x,y]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hb]
  have hx : x*x = Real.exp (-β*Splus) := by
    dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
  have hy : y*y = Real.exp (-β*Sminus) := by
    dsimp only [y]; rw [← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (x-y)]

end YangMillsPairedShift
