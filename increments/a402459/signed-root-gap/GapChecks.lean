import Shortening
open TernaryGap

-- A single short approximation is compatible with the tested 3t digits.
example : (8:ℤ)*92-7 = 9^3 ∧
    ((92:ℕ)^2 % 3^6) = Nat.ofDigits 3 [1,1,1,1,2,1] := by decide
-- Positive signed remainder at t=1.
example : Near 7 1 4 1 := by
  exact ⟨Or.inr rfl,by decide,1,by decide⟩
-- A simultaneous pair when the digit condition is absent.
example : Near 1 2 8 8 ∧ Near 1 4 80 80 := by
  exact ⟨⟨Or.inl rfl,by decide,0,by decide⟩,⟨Or.inl rfl,by decide,0,by decide⟩⟩
example : (1:ℕ)%27 = 1 ∧ (1:ℕ)^2/3%3=0 := by decide
-- u=2t+1 may still occur in local tests when t=1.
example : Near 4543 1 4 1 ∧ Near 4543 3 26 20 := by
  exact ⟨⟨Or.inr rfl,by decide,673,by decide⟩,⟨Or.inl rfl,by decide,6,by decide⟩⟩
-- The middle block is the digitwise complement in low-first order.
example : Near 13 1 4 (-2) := by
  exact alternating (a:=1) (by decide) (by decide) (by decide)
