import Rapid
import BandSix
namespace Wave.Edge
set_option maxRecDepth 20000
set_option maxHeartbeats 0


opaque rows61 : List CapRow := capData (include_str "input/c61.txt")
opaque hints61 : Hints := hintData (include_str "input/h61.txt")
theorem tested61 : fastConfirm 3 band61 rows61 hints61 = true := by decide +native
theorem covered61 : capCover 3 band61 rows61 = true := fast_ok tested61
#print axioms covered61

opaque rows62 : List CapRow := capData (include_str "input/c62.txt")
opaque hints62 : Hints := hintData (include_str "input/h62.txt")
theorem tested62 : fastConfirm 3 band62 rows62 hints62 = true := by decide +native
theorem covered62 : capCover 3 band62 rows62 = true := fast_ok tested62
#print axioms covered62

opaque rows63 : List CapRow := capData (include_str "input/c63.txt")
opaque hints63 : Hints := hintData (include_str "input/h63.txt")
theorem tested63 : fastConfirm 3 band63 rows63 hints63 = true := by decide +native
theorem covered63 : capCover 3 band63 rows63 = true := fast_ok tested63
#print axioms covered63

opaque rows64 : List CapRow := capData (include_str "input/c64.txt")
opaque hints64 : Hints := hintData (include_str "input/h64.txt")
theorem tested64 : fastConfirm 3 band64 rows64 hints64 = true := by decide +native
theorem covered64 : capCover 3 band64 rows64 = true := fast_ok tested64
#print axioms covered64

end Wave.Edge
