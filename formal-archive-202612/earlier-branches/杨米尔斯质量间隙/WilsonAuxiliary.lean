import Mathlib

namespace WilsonAuxiliary

/-- The polynomial is implemented by forward two-unit shifts. -/
noncomputable def trial (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ((1-x)/2)^i / 2

theorem residual (x : ℝ) (k : ℕ) :
    1 - (1+x)*trial x k = ((1-x)/2)^(k+1) := by
  unfold trial
  rw [← Finset.sum_div]
  have h := geom_sum_mul ((1-x)/2) (k+1)
  linarith only [h]

theorem completion (x u : ℝ) (hx : 0 ≤ x) :
    (1-u)^2 + x*u^2 = x/(1+x) + (1-(1+x)*u)^2/(1+x) := by
  field_simp
  ring

theorem remainder (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1-x)^(2*k+2) ≤ (1+x)*(1+x^(2*k+1)) := by
  rcases le_total x 1 with h | h
  · have b := pow_le_one₀ (sub_nonneg.mpr h) (show 1-x ≤ 1 by linarith) (n := 2*k+2)
    exact b.trans (one_le_mul_of_one_le_of_one_le (by linarith) (by simp; positivity))
  · have b := pow_le_pow_left₀ (sub_nonneg.mpr h) (show x-1 ≤ x by linarith) (2*k+2)
    have e : (1-x)^(2*k+2) = (x-1)^(2*k+2) := by
      rw [show 1-x = -(x-1) by ring, show 2*k+2 = 2*(k+1) by omega,
        pow_mul, neg_sq, ← pow_mul]
    rw [e]
    refine b.trans ?_
    rw [show 2*k+2 = 2*k+1+1 by omega, pow_succ]
    nlinarith only [hx,pow_nonneg hx (2*k+1)]

/-- A two-endpoint, finite-period estimate. The ratio x may exceed one. -/
theorem trial_error (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1-trial x k)^2 + x*(trial x k)^2 - x/(1+x) ≤
      (1+x^(2*k+1))/4^(k+1) := by
  rw [completion x _ hx,add_sub_cancel_left,residual,← pow_mul,div_pow,
    show (k+1)*2 = 2*k+2 by omega]
  have eq : (2 : ℝ)^(2*k+2) = 4^(k+1) := by
    rw [show 2*k+2 = 2*(k+1) by omega, pow_mul]
    norm_num
  rw [eq, div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm (1+x^(2*k+1)) (1+x)]; exact remainder x hx k)) (by positivity)

/-- A residual bound against every other admissible block. Only the
single matching Gram pairing for the chosen trial is needed. -/
theorem gram_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A U V W U' V' : E)
    (h : inner ℝ V (V'-V) = inner ℝ W (U'-U)) :
    ‖A-U‖^2 + ‖V‖^2 ≤ ‖A-U'‖^2 + ‖V'‖^2 + ‖A-U-W‖^2 := by
  have h' : ‖A-U'‖^2 = ‖(A-U) - (U'-U)‖^2 := by
    congr 2
    abel
  have h'' : ‖V'‖^2 = ‖V + (V'-V)‖^2 := by
    congr 2
    abel
  rw [h', h'', norm_sub_sq_real (A-U) (U'-U), norm_add_sq_real, h]
  have aux := norm_sub_sq_real (A-U-W) (U'-U)
  rw [inner_sub_left] at aux
  nlinarith only [aux, sq_nonneg ‖(A-U-W)-(U'-U)‖, sq_nonneg ‖V'-V‖]

/-- Polynomial positivity by induction, leaving a term controlled by
convexity of the shifted diagonal. -/
theorem gram_polynomial (x : ℝ) (n : ℕ) :
    1 + x^(n+4) - (1-x)^(n+4) =
    (1+x^(n+2)-(1-x)^(n+2))*(1-x)^2 + 2*x + 2*x^(n+3) - x^2 - x^(n+2) := by
  simp only [pow_add]
  ring

/-- The start of a row after n two-step differences is bounded by the
two outer entries of the original row. All hypotheses have finite range. -/
theorem grid (n : ℕ) (D : ℕ → ℕ → ℝ) (hpos : ∀ k j, 0 ≤ D k j)
    (rec : ∀ k j, 2*k+j+2 ≤ 2*n →
      D (k+1) j + 2*D k (j+1) = D k j + D k (j+2)) :
    D n 0 ≤ D 0 0 + D 0 (2*n) := by
  induction n generalizing D with
  | zero => exact le_add_of_nonneg_right (hpos _ _)
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      linarith only [rec 0 0 (by decide), hpos 0 1]
    have inc (i : ℕ) (hi : i ≤ 2*n) :
        D 0 (i+1) - D 0 i ≤ D 0 (i+2) - D 0 (i+1) := by
      linarith only [rec 0 i (by omega), hpos 1 i]
    have step (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ 2*n) :
        D 0 2 - D 0 1 ≤ D 0 (j+1) - D 0 j := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ h => exact (h (by omega)).trans (inc j (by omega))
    have mid := ih (fun k => D (k+1)) (fun k => hpos (k+1))
      (fun k j h => rec (k+1) j (by omega))
    rw [show 2*(n+1)=2*n+2 by omega]
    linarith only [mid,rec 0 0 (by omega),rec 0 (2*n) (by omega),
      step (2*n) (by omega) le_rfl,hpos 0 1,hpos 0 (2*n+1)]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def candidate (v : ℕ → ℕ → E) (n j : ℕ) : E :=
  ∑ k ∈ Finset.range n, ((2:ℝ)⁻¹)^(k+1) • v k j

theorem telescope (n : ℕ) (v : ℕ → ℕ → E)
    (hv : ∀ k < n, v (k+1) 0 = v k 0 - v k 2) :
    v 0 0 - candidate v n 0 - candidate v n 2 = ((2:ℝ)⁻¹)^n • v n 0 := by
  induction n with
  | zero => simp [candidate]
  | succ n ih =>
    have h := ih (fun k hk => hv k (by omega))
    unfold candidate at h ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hv n (by omega)]
    rw [show ∀ a b c d e : E, a - (b + c) - (d + e) = a - b - d - c - e
      from fun a b c d e => by abel, h, pow_succ]
    module

/-- Finite-period comparison with any competitor. The rows consist of
Gram vectors of successive unscaled second differences of the source.
Only one mixed pairing with the competitor is required. -/
theorem auxiliary_block (n : ℕ) (v : ℕ → ℕ → E) (U' V' : E)
    (row : ∀ k j, 2*k+j+2 ≤ 2*n → v (k+1) j = v k j - v k (j+2))
    (gram : ∀ k j, 2*k+j+2 ≤ 2*n → inner ℝ (v k j) (v k (j+2)) = ‖v k (j+1)‖^2)
    (matchUV : inner ℝ (candidate v n 1) (V'-candidate v n 1) =
      inner ℝ (candidate v n 2) (U'-candidate v n 0)) :
    ‖v 0 0-candidate v n 0‖^2 + ‖candidate v n 1‖^2 ≤
      ‖v 0 0-U'‖^2 + ‖V'‖^2 + (‖v 0 0‖^2 + ‖v 0 (2*n)‖^2)/4^n := by
  refine (gram_residual (v 0 0) _ _ _ _ _ matchUV).trans ?_
  apply add_le_add_right
  have hg := grid n (fun k j => ‖v k j‖^2) (fun _ _ => sq_nonneg _) (by
    intro k j hj
    rw [row k j hj, norm_sub_sq_real, gram k j hj]
    ring)
  rw [telescope n v (fun k hk => row k 0 (by omega)), norm_smul, norm_pow,
    norm_inv, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_pow, ← pow_mul,
    Nat.mul_comm n 2, pow_mul, inv_pow, inv_pow, inv_mul_eq_div]
  norm_num
  exact div_le_div_of_nonneg_right hg (by positivity)

end

end WilsonAuxiliary

#print axioms WilsonAuxiliary.residual
#print axioms WilsonAuxiliary.completion
#print axioms WilsonAuxiliary.remainder
#print axioms WilsonAuxiliary.trial_error
#print axioms WilsonAuxiliary.gram_residual
#print axioms WilsonAuxiliary.gram_polynomial
#print axioms WilsonAuxiliary.grid
#print axioms WilsonAuxiliary.telescope
#print axioms WilsonAuxiliary.auxiliary_block
