import MeshProof
namespace Wave.SOS
set_option maxRecDepth 40000
set_option maxHeartbeats 0
opaque sites4 : Array Site := sitesOf (include_str "input/f4.txt")
opaque guide4 : Guide := guideOf (include_str "input/mesh4.txt")
theorem passed4 : coverInner 5 sites4 guide4 = true := by decide +native
theorem noInterior4 : Wave.Edge.InnerExcludes 5 := inner_excludes passed4
#print axioms Wave.SOS.noInterior4
end Wave.SOS
