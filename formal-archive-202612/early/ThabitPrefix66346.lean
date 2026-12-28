import ThabitIntervalSieve
import ThabitPrefix65536

/-! Extends the earlier continuous exclusion by a row of explicit proper divisors. -/
namespace ThabitPrefix66346
open ThabitIntervalSieve

private def data : ℕ × List ℕ := (642544972714799251664008450687846004522174781651677603245052507362913564853848173735239739995976274354401153095203199818551703975288475815, [])

set_option exponentiation.threshold 140000
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

private theorem checked : rowTest 65537 810 data = true := by decide +kernel

theorem witness_gt_66346 {n : ℕ} (hn : 7 < n) (hp : Triple n) : 66346 < n := by
  have first := ThabitPrefix65536.witness_gt_65536 hn hp
  by_contra! upper
  have mem := row_sound (data:=data) checked (by decide) (n:=n) (by omega) (by omega) hp
  exact List.not_mem_nil mem

#print axioms witness_gt_66346
end ThabitPrefix66346
