import ThabitProductSmooth

/-! Kernel evaluation of the finite smooth-divisor tests at this exponent. -/
namespace ThabitSmoothAt26139959
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)
open ThabitFiniteSmoothTest (check)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem r0_3 : ((List.range 10234).all (check 3 26139958 3))=true := by decide +kernel

private theorem entry0 : (3*2^26139958-1).Prime ↔ Smooth (sigma 1 (3*2^26139958-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=10234) (c:=14471) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r0_3 t (List.mem_range.mpr ht)
  · decide

private theorem r1_3 : ((List.range 10234).all (check 3 26139959 3))=true := by decide +kernel

private theorem entry1 : (3*2^26139959-1).Prime ↔ Smooth (sigma 1 (3*2^26139959-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=10234) (c:=14471) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r1_3 t (List.mem_range.mpr ht)
  · decide

private theorem r2_3 : ((List.range 14469).all (check 9 52279917 3))=true := by decide +kernel

private theorem r2_9 : ((List.range 20461).all (check 9 52279917 9))=true := by decide +kernel

private theorem entry2 : (9*2^52279917-1).Prime ↔ Smooth (sigma 1 (9*2^52279917-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=14469) (c:=20461) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r2_3 t (List.mem_range.mpr ht)
  · intro _; exact ⟨by decide,by decide,fun t ht => List.all_eq_true.mp r2_9 t (List.mem_range.mpr ht)⟩

theorem criterion : Triple 26139959 ↔ Smooth (sigma 1 (product 26139959)) := by
  exact ThabitProductSmooth.at_exponents (n:=26139959) (e:=26139958) (f:=52279917) (by decide) (by decide) (by decide) entry0 entry1 entry2

#print axioms criterion
end ThabitSmoothAt26139959
