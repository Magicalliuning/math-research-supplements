import Std

def StrictMinimumAmongThree (a b c : Int) : Prop :=
  (a < b ∧ a < c) ∨ (b < a ∧ b < c) ∨ (c < a ∧ c < b)

/-- The values at two reflected non-breakpoints for a family of three
functions with a common slope, with the first two tied for maximum length. -/
theorem strict_minimum_at_a_point_or_its_reflection
    (a b c a' b' c' : Int) (different : a ≠ b)
    (equalSums : a + a' = b + b') (thirdSum : a + a' ≤ c + c') :
    StrictMinimumAmongThree a b c ∨ StrictMinimumAmongThree a' b' c' := by
  unfold StrictMinimumAmongThree
  omega

#print axioms strict_minimum_at_a_point_or_its_reflection
