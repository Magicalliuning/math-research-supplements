import FinishCap
import Cover4
open Wave.Edge
namespace Wave.SOS
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem valid41 : rows41.all (checkRow 5 band41) = true := by decide +native
theorem excludes41 : Excludes 5 band41 rows41 := all_rows valid41
#print axioms excludes41

theorem valid42 : rows42.all (checkRow 5 band42) = true := by decide +native
theorem excludes42 : Excludes 5 band42 rows42 := all_rows valid42
#print axioms excludes42

end Wave.SOS
