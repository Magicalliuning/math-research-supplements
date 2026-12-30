import ThabitProductSmooth

/-! Kernel evaluation of the finite smooth-divisor tests at this exponent. -/
namespace ThabitSmoothAt26140324
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)
open ThabitFiniteSmoothTest (check)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem r0_3 : ((List.range 10234).all (check 3 26140323 3))=true := by decide +kernel

private theorem entry0 : (3*2^26140323-1).Prime ↔ Smooth (sigma 1 (3*2^26140323-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=10234) (c:=14472) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r0_3 t (List.mem_range.mpr ht)
  · decide

private theorem r1_3 : ((List.range 10234).all (check 3 26140324 3))=true := by decide +kernel

private theorem entry1 : (3*2^26140324-1).Prime ↔ Smooth (sigma 1 (3*2^26140324-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=10234) (c:=14472) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r1_3 t (List.mem_range.mpr ht)
  · decide

private theorem r2_3 : ((List.range 14470).all (check 9 52280647 3))=true := by decide +kernel

private theorem r2_9 : ((List.range 20462).all (check 9 52280647 9))=true := by decide +kernel

private theorem entry2 : (9*2^52280647-1).Prime ↔ Smooth (sigma 1 (9*2^52280647-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=14470) (c:=20462) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r2_3 t (List.mem_range.mpr ht)
  · intro _; exact ⟨by decide,by decide,fun t ht => List.all_eq_true.mp r2_9 t (List.mem_range.mpr ht)⟩

theorem criterion : Triple 26140324 ↔ Smooth (sigma 1 (product 26140324)) := by
  exact ThabitProductSmooth.at_exponents (n:=26140324) (e:=26140323) (f:=52280647) (by decide) (by decide) (by decide) entry0 entry1 entry2

#print axioms criterion
end ThabitSmoothAt26140324
