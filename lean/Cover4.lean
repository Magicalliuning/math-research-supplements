import Rapid
namespace Wave.Edge
set_option maxRecDepth 20000
set_option maxHeartbeats 0
opaque rows41 : List CapRow := capData (include_str "input/c41.txt")
opaque hints41 : Hints := hintData (include_str "input/h41.txt")
theorem tested41 : fastConfirm 5 band41 rows41 hints41 = true := by decide +native
theorem covered41 : capCover 5 band41 rows41 = true := fast_ok tested41
#print axioms covered41

opaque rows42 : List CapRow := capData (include_str "input/c42.txt")
opaque hints42 : Hints := hintData (include_str "input/h42.txt")
theorem tested42 : fastConfirm 5 band42 rows42 hints42 = true := by decide +native
theorem covered42 : capCover 5 band42 rows42 = true := fast_ok tested42
#print axioms covered42

end Wave.Edge
