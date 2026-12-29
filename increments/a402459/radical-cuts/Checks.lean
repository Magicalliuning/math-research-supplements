import Uniform

namespace RadicalCut

-- A zero offset could hide arbitrarily many low zeros of just one square.
theorem exact_offset (t : ℕ) : Signed 1 0 (2*t) 1 (3^t) := by
  left
  rw [mul_comm 2 t,pow_mul]
  simp

-- An exact match and a complement, both overlapping.
example : Pair 121 0 1 4 := by left; unfold block; decide
example : Pair 91 0 1 4 := by right; unfold block; decide

-- Both signs occur for a difference of two equal blocks.
example : block (5^2) 1 1 = block (5^2) 2 1 ∧
    3^3*2 = (3^1-1)*5^2+4 := by unfold block; decide

example : block (26^2) 1 1 = block (26^2) 2 1 ∧
    3^3*50+2 = (3^1-1)*26^2 := by unfold block; decide

-- The arithmetic constraints alone need not imply the digit condition.
theorem sample : Window 16 4611 6541 ∧ ¬Clean 16 (4611^2) := by
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_⟩
  intro h
  exact (by decide : ¬ 2*(4611^2%3^7)<3^7) (h 7 (by decide))

end RadicalCut
