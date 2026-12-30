import Separation
import Mathlib.Data.Nat.Digits.Lemmas

namespace TernaryGap

/-- Three copies of the same low block give the negative-sign instance. -/
theorem triple {t y a : ℕ} (ha : a < 3^t)
    (he : y % (3^t)^3 = a*(1+3^t+(3^t)^2)) :
    Near y t ((3:ℤ)^t-1) (-(a:ℤ)) := by
  refine ⟨Or.inl rfl,?_,?_⟩
  · rw [abs_neg, abs_of_nonneg (by omega : 0≤(a:ℤ))]
    exact_mod_cast ha
  · have hm := Nat.mod_add_div y ((3^t)^3)
    rw [he] at hm
    let q := y / (3^t)^3
    have hq : (y:ℤ) = a*(1+3^t+(3^t)^2)+ (3^t)^3*(q:ℤ) := by exact_mod_cast hm.symm
    exact ⟨a+((3:ℤ)^t-1)*q, by rw [hq];ring⟩

/-- Two consecutive complementary blocks, followed by the first again. -/
theorem alternating {t y a : ℕ} (hpos : 0<a) (ha : a < 3^t)
    (he : y % (3^t)^3 = a+3^t*(3^t-1-a)+(3^t)^2*a) :
    Near y t ((3:ℤ)^t+1) ((a:ℤ)-3^t) := by
  refine ⟨Or.inr rfl,?_,?_⟩
  · have : (a:ℤ)<3^t := by exact_mod_cast ha
    rw [abs_lt]
    omega
  · have hm := Nat.mod_add_div y ((3^t)^3)
    rw [he] at hm
    let q := y / (3^t)^3
    have hq : (y:ℤ) = a+3^t*((3:ℤ)^t-1-a)+(3^t)^2*a+(3^t)^3*(q:ℤ) := by
      have hh := congrArg (fun x : ℕ => (x:ℤ)) hm.symm
      dsimp at hh
      push_cast [Nat.cast_sub (show a≤3^t-1 by omega),Nat.cast_sub (show 1≤3^t by omega)] at hh
      exact hh
    exact ⟨a+1+((3:ℤ)^t+1)*q, by rw [hq];ring⟩

end TernaryGap
