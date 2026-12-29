import Split
namespace Words6
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem leaf228 : walk (pool.drop 25) 3 16384 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 50) &&& tab5 49) := by decide +kernel
theorem leaf229 : walk (pool.drop 26) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 50) &&& tab5 44) := by decide +kernel
theorem leaf230 : walk (pool.drop 27) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 50) &&& tab5 42) := by decide +kernel
theorem leaf231 : walk (pool.drop 27) 4 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) := by decide +kernel
theorem leaf232 : walk (pool.drop 26) 4 1 (((full &&& tab5 56) &&& tab5 52) &&& tab5 44) := by decide +kernel
theorem leaf233 : walk (pool.drop 28) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 42) &&& tab5 41) := by decide +kernel
theorem leaf234 : walk (pool.drop 29) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 42) &&& tab5 38) := by decide +kernel
theorem leaf235 : walk (pool.drop 30) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 42) &&& tab5 37) := by decide +kernel
theorem leaf236 : walk (pool.drop 30) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) := by decide +kernel
theorem leaf237 : walk (pool.drop 30) 3 0 ((((full &&& tab5 56) &&& tab5 52) &&& tab5 38) &&& tab5 37) := by decide +kernel
theorem leaf238 : walk (pool.drop 30) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 38) := by decide +kernel
theorem leaf239 : walk (pool.drop 29) 5 16385 ((full &&& tab5 56) &&& tab5 52) := by decide +kernel
theorem leaf240 : walk (pool.drop 30) 4 4096 (((full &&& tab5 56) &&& tab5 38) &&& tab5 37) := by decide +kernel
theorem leaf241 : walk (pool.drop 32) 4 4096 (((full &&& tab5 56) &&& tab5 38) &&& tab5 28) := by decide +kernel
theorem leaf242 : walk (pool.drop 32) 5 4128 ((full &&& tab5 56) &&& tab5 38) := by decide +kernel
theorem leaf243 : walk (pool.drop 29) 6 28707 (full &&& tab5 56) := by decide +kernel
theorem leaf244 : walk (pool.drop 22) 7 32767 full := by decide +kernel

end Words6
