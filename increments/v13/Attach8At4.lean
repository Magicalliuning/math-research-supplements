import Attach9At0
import Attach9At1
import Attach9At2
import Attach9At3
import Attach9At4
import Attach9At5
import Attach9At6
import Attach9At7
import Attach9At8
import Attach9At9
import Attach9At10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no8_108 (h : pending) : Family.reject 9 Registry.t8_108 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_108) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_108 h)
  · exact Family.transfer (q:=Registry.t9_204) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_204 h)
  · exact Family.transfer (q:=Registry.t9_248) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_248 h)
  · exact Family.transfer (q:=Registry.t9_267) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_267 h)
  · exact Family.transfer (q:=Registry.t9_275) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_275 h)
  · exact Family.transfer (q:=Registry.t9_270) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_270 h)
  · exact Family.transfer (q:=Registry.t9_271) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_271 h)
  · exact Family.transfer (q:=Registry.t9_271) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_271 h)

theorem no8_109 (h : pending) : Family.reject 9 Registry.t8_109 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_109) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_109 h)
  · exact Family.transfer (q:=Registry.t9_205) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_205 h)
  · exact Family.transfer (q:=Registry.t9_249) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_249 h)
  · exact Family.transfer (q:=Registry.t9_268) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_268 h)
  · exact Family.transfer (q:=Registry.t9_276) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_276 h)
  · exact Family.transfer (q:=Registry.t9_271) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_271 h)
  · exact Family.transfer (q:=Registry.t9_272) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_272 h)
  · exact Family.transfer (q:=Registry.t9_273) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_273 h)

theorem no8_110 (h : pending) : Family.reject 9 Registry.t8_110 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_110) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_110 h)
  · exact Family.transfer (q:=Registry.t9_206) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_206 h)
  · exact Family.transfer (q:=Registry.t9_250) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_250 h)
  · exact Family.transfer (q:=Registry.t9_269) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_269 h)
  · exact Family.transfer (q:=Registry.t9_275) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_275 h)
  · exact Family.transfer (q:=Registry.t9_276) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_276 h)
  · exact Family.transfer (q:=Registry.t9_275) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_275 h)
  · exact Family.transfer (q:=Registry.t9_276) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_276 h)

theorem no8_111 (h : pending) : Family.reject 9 Registry.t8_111 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_111) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_111 h)
  · exact Family.transfer (q:=Registry.t9_207) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_207 h)
  · exact Family.transfer (q:=Registry.t9_251) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_251 h)
  · exact Family.transfer (q:=Registry.t9_270) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_270 h)
  · exact Family.transfer (q:=Registry.t9_277) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_277 h)
  · exact Family.transfer (q:=Registry.t9_278) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_278 h)
  · exact Family.transfer (q:=Registry.t9_278) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_278 h)
  · exact Family.transfer (q:=Registry.t9_278) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_278 h)

theorem no8_112 (h : pending) : Family.reject 9 Registry.t8_112 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_112) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_112 h)
  · exact Family.transfer (q:=Registry.t9_208) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_208 h)
  · exact Family.transfer (q:=Registry.t9_252) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_252 h)
  · exact Family.transfer (q:=Registry.t9_271) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_271 h)
  · exact Family.transfer (q:=Registry.t9_278) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_278 h)
  · exact Family.transfer (q:=Registry.t9_281) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_281 h)
  · exact Family.transfer (q:=Registry.t9_279) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_279 h)
  · exact Family.transfer (q:=Registry.t9_280) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_280 h)

theorem no8_113 (h : pending) : Family.reject 9 Registry.t8_113 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_113) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_113 h)
  · exact Family.transfer (q:=Registry.t9_209) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_209 h)
  · exact Family.transfer (q:=Registry.t9_253) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_253 h)
  · exact Family.transfer (q:=Registry.t9_272) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_272 h)
  · exact Family.transfer (q:=Registry.t9_279) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_279 h)
  · exact Family.transfer (q:=Registry.t9_282) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_282 h)
  · exact Family.transfer (q:=Registry.t9_283) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_283 h)
  · exact Family.transfer (q:=Registry.t9_283) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_283 h)

theorem no8_114 (h : pending) : Family.reject 9 Registry.t8_114 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_114) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_114 h)
  · exact Family.transfer (q:=Registry.t9_210) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_210 h)
  · exact Family.transfer (q:=Registry.t9_254) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_254 h)
  · exact Family.transfer (q:=Registry.t9_273) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_273 h)
  · exact Family.transfer (q:=Registry.t9_280) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_280 h)
  · exact Family.transfer (q:=Registry.t9_283) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_283 h)
  · exact Family.transfer (q:=Registry.t9_284) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_284 h)
  · exact Family.transfer (q:=Registry.t9_285) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_285 h)

end V13.BranchTen
