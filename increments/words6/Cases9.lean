import Split
namespace Words6
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem leaf160 : walk (pool.drop 25) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) := by decide +kernel
theorem leaf161 : walk (pool.drop 22) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 56) := by decide +kernel
theorem leaf162 : walk (pool.drop 24) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 52) &&& tab5 50) := by decide +kernel
theorem leaf163 : walk (pool.drop 25) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 52) &&& tab5 49) := by decide +kernel
theorem leaf164 : walk (pool.drop 26) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 52) &&& tab5 44) := by decide +kernel
theorem leaf165 : walk (pool.drop 27) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 52) &&& tab5 42) := by decide +kernel
theorem leaf166 : walk (pool.drop 27) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) := by decide +kernel
theorem leaf167 : walk (pool.drop 25) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 50) &&& tab5 49) := by decide +kernel
theorem leaf168 : walk (pool.drop 26) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 50) &&& tab5 44) := by decide +kernel
theorem leaf169 : walk (pool.drop 27) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 50) &&& tab5 42) := by decide +kernel
theorem leaf170 : walk (pool.drop 27) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) := by decide +kernel
theorem leaf171 : walk (pool.drop 26) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 49) &&& tab5 44) := by decide +kernel
theorem leaf172 : walk (pool.drop 27) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 49) &&& tab5 42) := by decide +kernel
theorem leaf173 : walk (pool.drop 27) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 49) := by decide +kernel
theorem leaf174 : walk (pool.drop 29) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 38) := by decide +kernel
theorem leaf175 : walk (pool.drop 30) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 37) := by decide +kernel

end Words6
