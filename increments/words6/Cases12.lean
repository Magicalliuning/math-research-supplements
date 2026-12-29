import Split
namespace Words6
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem leaf213 : walk (pool.drop 27) 4 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) := by decide +kernel
theorem leaf214 : walk (pool.drop 29) 4 4096 (((full &&& tab5 60) &&& tab5 56) &&& tab5 38) := by decide +kernel
theorem leaf215 : walk (pool.drop 29) 5 28673 ((full &&& tab5 60) &&& tab5 56) := by decide +kernel
theorem leaf216 : walk (pool.drop 25) 4 16896 (((full &&& tab5 60) &&& tab5 50) &&& tab5 49) := by decide +kernel
theorem leaf217 : walk (pool.drop 27) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 44) &&& tab5 42) := by decide +kernel
theorem leaf218 : walk (pool.drop 27) 4 512 (((full &&& tab5 60) &&& tab5 50) &&& tab5 44) := by decide +kernel
theorem leaf219 : walk (pool.drop 28) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 42) &&& tab5 41) := by decide +kernel
theorem leaf220 : walk (pool.drop 29) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 42) &&& tab5 38) := by decide +kernel
theorem leaf221 : walk (pool.drop 30) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 42) &&& tab5 37) := by decide +kernel
theorem leaf222 : walk (pool.drop 30) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) := by decide +kernel
theorem leaf223 : walk (pool.drop 29) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 41) &&& tab5 38) := by decide +kernel
theorem leaf224 : walk (pool.drop 30) 3 0 ((((full &&& tab5 60) &&& tab5 50) &&& tab5 41) &&& tab5 37) := by decide +kernel
theorem leaf225 : walk (pool.drop 30) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 41) := by decide +kernel
theorem leaf226 : walk (pool.drop 28) 5 16896 ((full &&& tab5 60) &&& tab5 50) := by decide +kernel
theorem leaf227 : walk (pool.drop 24) 6 32257 (full &&& tab5 60) := by decide +kernel

end Words6
