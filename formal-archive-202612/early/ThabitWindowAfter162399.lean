import ThabitTwoFactors393216
import ThabitPrefix162399
import ThabitWindowSmoothSieve

/-! Combine the new continuous lower bound with the proper-divisor table. -/
namespace ThabitWindowAfter162399
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
open ThabitSmallSmoothFactors (small)

def remaining := ThabitTwoFactors393216.remaining.filter fun n => decide (162399 < n)

theorem candidates {n : ℕ} (lo : 7 < n) (hi : n ≤ 393216) (hp : Triple n) : n ∈ remaining :=
  List.mem_filter.mpr ⟨ThabitTwoFactors393216.candidates lo hi hp,decide_eq_true (ThabitPrefix162399.witness_gt_162399 lo hp)⟩

theorem count : remaining.length = 115 ∧ remaining.Nodup := by decide +kernel

theorem first_six : remaining.filter (fun n => decide (n ≤ 196608)) =
    [162400,169588,172540,177871,179207,179860] := by decide +kernel

#print axioms candidates
#print axioms count
#print axioms first_six
end ThabitWindowAfter162399
