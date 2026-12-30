import Split
namespace Words6
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem leaf104 : walk (pool.drop 27) 4 512 (((full &&& tab5 62) &&& tab5 49) &&& tab5 44) := by decide +kernel
theorem leaf105 : walk (pool.drop 26) 5 16992 ((full &&& tab5 62) &&& tab5 49) := by decide +kernel
theorem leaf106 : walk (pool.drop 25) 6 32736 (full &&& tab5 62) := by decide +kernel
theorem leaf107 : walk (pool.drop 10) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 57) &&& tab5 54) := by decide +kernel
theorem leaf108 : walk (pool.drop 11) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 57) &&& tab5 53) := by decide +kernel
theorem leaf109 : walk (pool.drop 12) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 57) &&& tab5 51) := by decide +kernel
theorem leaf110 : walk (pool.drop 16) 3 4096 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 57) &&& tab5 39) := by decide +kernel
theorem leaf111 : walk (pool.drop 22) 3 28672 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 57) &&& tab5 56) := by decide +kernel
theorem leaf112 : walk (pool.drop 22) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) := by decide +kernel
theorem leaf113 : walk (pool.drop 11) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 53) := by decide +kernel
theorem leaf114 : walk (pool.drop 12) 3 16384 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 51) := by decide +kernel
theorem leaf115 : walk (pool.drop 13) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 46) := by decide +kernel
theorem leaf116 : walk (pool.drop 14) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 45) := by decide +kernel
theorem leaf117 : walk (pool.drop 15) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 43) := by decide +kernel
theorem leaf118 : walk (pool.drop 16) 3 0 ((((full &&& tab5 60) &&& tab5 58) &&& tab5 54) &&& tab5 39) := by decide +kernel

end Words6
