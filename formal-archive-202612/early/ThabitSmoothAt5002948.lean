import ThabitProductSmooth

/-! Kernel evaluation of the finite smooth-divisor tests at this exponent. -/
namespace ThabitSmoothAt5002948
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)
open ThabitFiniteSmoothTest (check)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem r0_3 : ((List.range 4482).all (check 3 5002947 3))=true := by decide +kernel

private theorem entry0 : (3*2^5002947-1).Prime ↔ Smooth (sigma 1 (3*2^5002947-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=4482) (c:=6337) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r0_3 t (List.mem_range.mpr ht)
  · decide

private theorem r1_3 : ((List.range 4482).all (check 3 5002948 3))=true := by decide +kernel

private theorem entry1 : (3*2^5002948-1).Prime ↔ Smooth (sigma 1 (3*2^5002948-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=4482) (c:=6337) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r1_3 t (List.mem_range.mpr ht)
  · decide

private theorem r2_3 : ((List.range 6335).all (check 9 10005895 3))=true := by decide +kernel

private theorem r2_9 : ((List.range 8957).all (check 9 10005895 9))=true := by decide +kernel

private theorem entry2 : (9*2^10005895-1).Prime ↔ Smooth (sigma 1 (9*2^10005895-1)) := by
  apply ThabitFiniteSmoothTest.prime_iff (b:=6335) (c:=8957) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · intro t ht; exact List.all_eq_true.mp r2_3 t (List.mem_range.mpr ht)
  · intro _; exact ⟨by decide,by decide,fun t ht => List.all_eq_true.mp r2_9 t (List.mem_range.mpr ht)⟩

theorem criterion : Triple 5002948 ↔ Smooth (sigma 1 (product 5002948)) := by
  exact ThabitProductSmooth.at_exponents (n:=5002948) (e:=5002947) (f:=10005895) (by decide) (by decide) (by decide) entry0 entry1 entry2

#print axioms criterion
end ThabitSmoothAt5002948
