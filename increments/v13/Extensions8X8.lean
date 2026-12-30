import Terminal0
import Terminal1
import Terminal2
import Terminal3
import Terminal4
import Terminal5
import Terminal6
import Terminal7

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not8_112 (h : pending) : reject t8_112 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_112) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_112 h)
  · exact transfer (q:=t9_208) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_208 h)
  · exact transfer (q:=t9_252) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_252 h)
  · exact transfer (q:=t9_271) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_271 h)
  · exact transfer (q:=t9_278) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_278 h)
  · exact transfer (q:=t9_281) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_281 h)
  · exact transfer (q:=t9_279) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_279 h)
  · exact transfer (q:=t9_280) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_280 h)

theorem not8_113 (h : pending) : reject t8_113 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_113) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_113 h)
  · exact transfer (q:=t9_209) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_209 h)
  · exact transfer (q:=t9_253) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_253 h)
  · exact transfer (q:=t9_272) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_272 h)
  · exact transfer (q:=t9_279) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_279 h)
  · exact transfer (q:=t9_282) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_282 h)
  · exact transfer (q:=t9_283) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_283 h)
  · exact transfer (q:=t9_283) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_283 h)

theorem not8_114 (h : pending) : reject t8_114 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_114) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_114 h)
  · exact transfer (q:=t9_210) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_210 h)
  · exact transfer (q:=t9_254) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_254 h)
  · exact transfer (q:=t9_273) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_273 h)
  · exact transfer (q:=t9_280) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_280 h)
  · exact transfer (q:=t9_283) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_283 h)
  · exact transfer (q:=t9_284) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_284 h)
  · exact transfer (q:=t9_285) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_285 h)

end V13.Registry
