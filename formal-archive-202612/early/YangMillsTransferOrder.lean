import YangMillsKineticTensor

/-! Tests of two operator-order inferences in a proposed RG route
(arXiv:2606.19362v1, equations (5.9)-(5.10) and (11.3)-(11.5)).
They concern the inferences from positivity or order alone. A genuine
orthogonal block pinching does preserve an upper bound on a sector. -/
namespace YangMillsTransferOrder
open scoped BigOperators
noncomputable section

/-- Positive normalized two-level transfer quadratic forms with identity
compression and zero defect can obey the lower comparison while the upper
comparison fails on the vacuum complement. -/
theorem lower_order_witness {ε : ℝ} (he : 0 < ε) (hsmall : ε < 1/2) :
    (∀ x y : ℝ, 0 ≤ x^2+(1/2:ℝ)*y^2 ∧
      x^2+(1/2:ℝ)*y^2 ≤ x^2+(1-ε)*y^2 ∧ x^2+(1-ε)*y^2 ≤ x^2+y^2) ∧
      (1/2:ℝ) < 1-ε ∧ 1-(1-ε)=ε := by
  refine ⟨?_,by linarith,by ring⟩
  intro x y
  constructor
  · positivity
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1/2-ε by linarith) (sq_nonneg y)]
  · nlinarith [mul_nonneg he.le (sq_nonneg y)]

/-- Append an independent vacuum coordinate x to two correlated fluctuations.
Both forms are positive contractions fixing the vacuum. Deleting their mixed
entries subtracts a form with opposite signs at (1,1) and (1,-1). -/
theorem deleted_cross_indefinite :
    let Q := fun x y z : ℝ => x^2 + (y^2+y*z+z^2)/2
    let B := fun x y z : ℝ => x^2 + (y^2+z^2)/2
    (∀ x y z, 0 ≤ Q x y z ∧ Q x y z ≤ x^2+y^2+z^2 ∧
      0 ≤ B x y z ∧ B x y z ≤ x^2+y^2+z^2) ∧
    Q 1 0 0 = 1 ∧ B 1 0 0 = 1 ∧ Q 0 1 (-1) < B 0 1 (-1) ∧ B 0 1 1 < Q 0 1 1 := by
  dsimp only
  refine ⟨?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  intro x y z
  constructor
  · nlinarith [sq_nonneg x,sq_nonneg (y+z),sq_nonneg y,sq_nonneg z]
  constructor
  · nlinarith [sq_nonneg (y-z),sq_nonneg y,sq_nonneg z]
  constructor
  · positivity
  · nlinarith [sq_nonneg y,sq_nonneg z]

/-- If blocks are genuinely norm-square orthogonal and preserve the
sector, the pinched Rayleigh upper bound is inherited by summation. -/
theorem pinched_upper {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
    (T S : H →L[ℝ] H) (P : I → H →L[ℝ] H) (V : Submodule ℝ H) (r : ℝ)
    (stable : ∀ i x, x ∈ V → P i x ∈ V)
    (split : ∀ x ∈ V, ∑ i, ‖P i x‖^2 = ‖x‖^2)
    (pinch : ∀ x ∈ V, inner ℝ x (S x) = ∑ i, inner ℝ (P i x) (T (P i x)))
    (bound : ∀ x ∈ V, inner ℝ x (T x) ≤ r*‖x‖^2) :
    ∀ x ∈ V, inner ℝ x (S x) ≤ r*‖x‖^2 := by
  intro x hx
  rw [pinch x hx,← split x hx,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bound _ (stable i x hx)

end
end YangMillsTransferOrder
