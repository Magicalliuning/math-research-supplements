import MeshProof
namespace Wave.SOS
set_option maxRecDepth 40000
set_option maxHeartbeats 0
opaque sites5 : Array Site := sitesOf (include_str "input/f5.txt")
opaque guide5 : Guide := guideOf (include_str "input/mesh5.txt")
theorem passed5 : coverInner 4 sites5 guide5 = true := by decide +native
theorem noInterior5 : Wave.Edge.InnerExcludes 4 := inner_excludes passed5
#print axioms Wave.SOS.noInterior5
end Wave.SOS
