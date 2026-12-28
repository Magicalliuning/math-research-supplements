import FinishCap
import Cover6
open Wave.Edge
namespace Wave.SOS
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem valid61 : rows61.all (checkRow 3 band61) = true := by decide +native
theorem excludes61 : Excludes 3 band61 rows61 := all_rows valid61
#print axioms excludes61

theorem valid62 : rows62.all (checkRow 3 band62) = true := by decide +native
theorem excludes62 : Excludes 3 band62 rows62 := all_rows valid62
#print axioms excludes62

theorem valid63 : rows63.all (checkRow 3 band63) = true := by decide +native
theorem excludes63 : Excludes 3 band63 rows63 := all_rows valid63
#print axioms excludes63

theorem valid64 : rows64.all (checkRow 3 band64) = true := by decide +native
theorem excludes64 : Excludes 3 band64 rows64 := all_rows valid64
#print axioms excludes64

end Wave.SOS
