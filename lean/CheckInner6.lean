import MeshProof
namespace Wave.SOS
set_option maxRecDepth 40000
set_option maxHeartbeats 0
opaque sites6 : Array Site := sitesOf (include_str "input/f6.txt")
opaque guide6 : Guide := guideOf (include_str "input/mesh6.txt")
theorem passed6 : coverInner 3 sites6 guide6 = true := by decide +native
theorem noInterior6 : Wave.Edge.InnerExcludes 3 := inner_excludes passed6
#print axioms Wave.SOS.noInterior6
end Wave.SOS
