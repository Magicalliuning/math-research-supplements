import GaussFrame
/-! Scalar part of the checker. Every comparison here uses rationals. -/
namespace Qutrit.Exact

def minorsQ (a b c d e f : ℚ) : Prop :=
  0 < a ∧ 0 < a*b-d^2 ∧ 0 < a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2

def passQ (x : QSpec) (i j : Fin 9) : Prop :=
  minorsQ (2*x 8) (2*x j) (2*x 3) (x 7-x 0) (x i-x 1) (x 4-x 2)

def StrictQ (x : QSpec) : Prop :=
  (∀ i : Fin 8, x i.succ < x i.castSucc) ∧ 0 < x 8 ∧ passQ x 5 6 ∧ passQ x 6 5

def priceQ (x w : QSpec) : ℚ := ∑ i, x i * w i

def BaseQ (q : Data) : Prop :=
  (∀ i, 0 < sizeQ (projectQ q.1) i) ∧ StrictQ (valuesQ q) ∧
    priceQ (valuesQ q) (readingsQ q) < 0

instance (q : Data) : Decidable (BaseQ q) := by
  unfold BaseQ StrictQ passQ minorsQ
  infer_instance

theorem test_cast (x : QSpec) (i j : Fin 9) : passQ x i j ↔ pass (cast x) i j := by
  unfold passQ pass minorsQ minors cast
  norm_cast

theorem strict_cast (x : QSpec) : StrictQ x ↔ StrictSpec (cast x) := by
  rw [StrictQ,StrictSpec,← test_cast,← test_cast]
  unfold cast
  norm_cast

theorem price_cast (x w : QSpec) : (priceQ x w : ℝ) = price (cast x) (cast w) := by
  simp [priceQ,price,cast]

theorem base_cast (q : Data) : BaseQ q ↔ BasePass (lift q) := by
  rw [BaseQ,BasePass,strict_cast,cast_values]
  have he : cast (sizeQ (projectQ q.1)) = size (project (lift q).1) := by
    rw [embed_size,embed_project]; rfl
  have hp := price_cast (valuesQ q) (readingsQ q)
  rw [cast_values,cast_readings] at hp
  rw [← he,← hp]
  unfold cast
  norm_cast

#print axioms base_cast
end Qutrit.Exact
