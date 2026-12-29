import Rapid
namespace Wave.Edge
set_option maxRecDepth 20000
set_option maxHeartbeats 0
opaque rows50 : List CapRow := capData (include_str "input/c50.txt")
opaque hints50 : Hints := hintData (include_str "input/h50.txt")
theorem tested50 : fastConfirm 4 band50 rows50 hints50 = true := by decide +native
theorem covered50 : capCover 4 band50 rows50 = true := fast_ok tested50
#print axioms covered50

opaque rows51 : List CapRow := capData (include_str "input/c51.txt")
opaque hints51 : Hints := hintData (include_str "input/h51.txt")
theorem tested51 : fastConfirm 4 band51 rows51 hints51 = true := by decide +native
theorem covered51 : capCover 4 band51 rows51 = true := fast_ok tested51
#print axioms covered51

opaque rows52 : List CapRow := capData (include_str "input/c52.txt")
opaque hints52 : Hints := hintData (include_str "input/h52.txt")
theorem tested52 : fastConfirm 4 band52 rows52 hints52 = true := by decide +native
theorem covered52 : capCover 4 band52 rows52 = true := fast_ok tested52
#print axioms covered52

opaque rows53 : List CapRow := capData (include_str "input/c53.txt")
opaque hints53 : Hints := hintData (include_str "input/h53.txt")
theorem tested53 : fastConfirm 4 band53 rows53 hints53 = true := by decide +native
theorem covered53 : capCover 4 band53 rows53 = true := fast_ok tested53
#print axioms covered53

opaque rows54 : List CapRow := capData (include_str "input/c54.txt")
opaque hints54 : Hints := hintData (include_str "input/h54.txt")
theorem tested54 : fastConfirm 4 band54 rows54 hints54 = true := by decide +native
theorem covered54 : capCover 4 band54 rows54 = true := fast_ok tested54
#print axioms covered54

opaque rows55 : List CapRow := capData (include_str "input/c55.txt")
opaque hints55 : Hints := hintData (include_str "input/h55.txt")
theorem tested55 : fastConfirm 4 band55 rows55 hints55 = true := by decide +native
theorem covered55 : capCover 4 band55 rows55 = true := fast_ok tested55
#print axioms covered55

opaque rows56 : List CapRow := capData (include_str "input/c56.txt")
opaque hints56 : Hints := hintData (include_str "input/h56.txt")
theorem tested56 : fastConfirm 4 band56 rows56 hints56 = true := by decide +native
theorem covered56 : capCover 4 band56 rows56 = true := fast_ok tested56
#print axioms covered56

opaque rows57 : List CapRow := capData (include_str "input/c57.txt")
opaque hints57 : Hints := hintData (include_str "input/h57.txt")
theorem tested57 : fastConfirm 4 band57 rows57 hints57 = true := by decide +native
theorem covered57 : capCover 4 band57 rows57 = true := fast_ok tested57
#print axioms covered57

opaque rows58 : List CapRow := capData (include_str "input/c58.txt")
opaque hints58 : Hints := hintData (include_str "input/h58.txt")
theorem tested58 : fastConfirm 4 band58 rows58 hints58 = true := by decide +native
theorem covered58 : capCover 4 band58 rows58 = true := fast_ok tested58
#print axioms covered58

end Wave.Edge
