import SlopeResult

open TwoPowers

-- At t=1, u=2 the local exception occurs in simultaneous square congruences.
example : (2*169^2+1)%3^5=(2*3^2)%3^5 ∧ form 1 2 3 169 (-1)%3^4=0 ∧
    8*(3^2%3^5)=3^2*(3*3-1) := by unfold form; decide
example : ∀ i<5, 3^2/3^i%3≤1 := by intro i hi; interval_cases i <;> decide
-- The local exception persists at t=3, u=6, at the stated precision.
example : (2*344563^2+1)%3^13=(2*12177^2)%3^13 ∧
    form 3 6 12177 344563 (-1)%3^10=0 ∧ 12177^2%3^13=7290 := by unfold form;decide
example : ∀ i<13, 12177^2/3^i%3≤1 := by intro i hi; interval_cases i <;> decide
-- One less input digit can be insufficient at a nonexceptional pair.
example : (2*40003^2+1)%3^10=(2*5598^2)%3^10 ∧ form 2 5 5598 40003 (-1)%3^8=0 ∧
    5598^2/3^9%3=2 := by unfold form;decide
example : ∀ i<9, 5598^2/3^i%3≤1 := by intro i hi;interval_cases i <;> decide
