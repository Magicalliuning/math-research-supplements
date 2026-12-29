import OrbitGaps

namespace OddOrbit

/-- A genuine arithmetic window with valid low digits and a later 2.
It rules out removing the final digit of precision in the local inequality. -/
theorem boundary :
    let x := 184090135881
    let y := 271610750279
    2*y^2+1 = 2*x^2+3^48 ∧ 2*x^2 < 3^48 ∧ 3^48 ≤ 3*x^2 ∧
    9 ∣ x^2 ∧ ¬27 ∣ x^2 ∧ x^2%27=9 ∧ x^2%3^8=3195 ∧
    2*((5*y)^2%3^7)+25=99 ∧ 3^3+2*25*(x^2%3^3)=477 ∧
    (5*y)^2%3^8=4411 ∧ x^2/3^9%3=2 := by decide

example : ∀ i<9, 184090135881^2/3^i%3≤1 := by
  intro i hi
  interval_cases i <;> decide

-- Both signs of the square-difference factors have full order 48.
example : ∀ m∈[271610750279-184090135881,271610750279+184090135881],
    3^48%m=1 ∧ 3^24%m≠1 ∧ 3^16%m≠1 := by
  intro m hm
  simp at hm
  rcases hm with rfl|rfl <;> decide

-- A single ternary step less can also fail at the orbit level.
example : ∀ i≤4, 25 < 2*point 25 24 i := by
  intro i hi
  interval_cases i <;> unfold point <;> decide
example : 2*point 25 24 5 ≤ 25 := by unfold point; decide
-- Even D=10 gives a period-four orbit entirely in the upper half.
example : ∀ i<4, 100 < 2*point 100 55 i := by
  intro i hi
  interval_cases i <;> unfold point <;> decide
example : point 100 55 4 = 55 := by unfold point; decide

end OddOrbit
