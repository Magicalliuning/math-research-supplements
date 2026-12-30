import Classify

namespace TernaryGap

-- The t=1 signed return can land in the exceptional C=1 clause.
theorem first_special : Near 7 1 4 1 ∧ Profile 1 0 0 1 4 1 := by
  refine ⟨⟨.inr rfl,by decide,1,by decide⟩,.inr ⟨rfl,rfl,.inr ?_⟩⟩
  decide

-- Both signs allow nonzero first blocks in local tests.
theorem small_minus : Profile 6 333 333 334 728 155 ∧
    ((728:ℕ)^2*(333+729*333+729^2*334))%729^3=155^2+728^2/2 := by
  refine ⟨.inl ⟨⟨0,by decide,.inl ⟨rfl,by decide⟩⟩,by decide,.inl ?_⟩,by decide⟩
  decide

theorem small_plus : Profile 6 9 355 10 730 74 ∧
    ((730:ℕ)^2*(9+729*355+729^2*10))%729^3=74^2+730^2/2 := by
  refine ⟨.inl ⟨⟨0,by decide,.inl ⟨rfl,by decide⟩⟩,by decide,.inr ?_⟩,by decide⟩
  decide

-- A gap equal to a power of 3 need not represent one changed digit
-- among arbitrary integers. The divisibility in Diff matters.
example : ¬Diff 3 2 3 := by
  rintro ⟨k,hk,h⟩
  interval_cases k <;> revert h <;> decide

end TernaryGap
