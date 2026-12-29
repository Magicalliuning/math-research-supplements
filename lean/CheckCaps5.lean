import FinishCap
import Cover5
open Wave.Edge
namespace Wave.SOS
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem valid50 : rows50.all (checkRow 4 band50) = true := by decide +native
theorem excludes50 : Excludes 4 band50 rows50 := all_rows valid50
#print axioms excludes50

theorem valid51 : rows51.all (checkRow 4 band51) = true := by decide +native
theorem excludes51 : Excludes 4 band51 rows51 := all_rows valid51
#print axioms excludes51

theorem valid52 : rows52.all (checkRow 4 band52) = true := by decide +native
theorem excludes52 : Excludes 4 band52 rows52 := all_rows valid52
#print axioms excludes52

theorem valid53 : rows53.all (checkRow 4 band53) = true := by decide +native
theorem excludes53 : Excludes 4 band53 rows53 := all_rows valid53
#print axioms excludes53

theorem valid54 : rows54.all (checkRow 4 band54) = true := by decide +native
theorem excludes54 : Excludes 4 band54 rows54 := all_rows valid54
#print axioms excludes54

theorem valid55 : rows55.all (checkRow 4 band55) = true := by decide +native
theorem excludes55 : Excludes 4 band55 rows55 := all_rows valid55
#print axioms excludes55

theorem valid56 : rows56.all (checkRow 4 band56) = true := by decide +native
theorem excludes56 : Excludes 4 band56 rows56 := all_rows valid56
#print axioms excludes56

theorem valid57 : rows57.all (checkRow 4 band57) = true := by decide +native
theorem excludes57 : Excludes 4 band57 rows57 := all_rows valid57
#print axioms excludes57

theorem valid58 : rows58.all (checkRow 4 band58) = true := by decide +native
theorem excludes58 : Excludes 4 band58 rows58 := all_rows valid58
#print axioms excludes58

end Wave.SOS
