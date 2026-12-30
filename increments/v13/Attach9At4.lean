import TenTips0
import TenTips1
import TenTips2
import TenTips3
import TenTips4
import TenTips5
import TenTips6
import TenTips7
import TenTips8
import TenTips9
import TenTips10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no9_108 (h : pending) : Family.reject 9 Registry.t9_108 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_108) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_108 h)
  · exact Family.transfer (q:=t10_346) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_346 h)
  · exact Family.transfer (q:=t10_204) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_204 h)
  · exact Family.transfer (q:=t10_248) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_248 h)
  · exact Family.transfer (q:=t10_267) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_267 h)
  · exact Family.transfer (q:=t10_275) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_275 h)
  · exact Family.transfer (q:=t10_270) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_270 h)
  · exact Family.transfer (q:=t10_271) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_271 h)
  · exact Family.transfer (q:=t10_271) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_271 h)

theorem no9_109 (h : pending) : Family.reject 9 Registry.t9_109 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_109) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_109 h)
  · exact Family.transfer (q:=t10_347) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_347 h)
  · exact Family.transfer (q:=t10_205) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_205 h)
  · exact Family.transfer (q:=t10_249) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_249 h)
  · exact Family.transfer (q:=t10_268) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_268 h)
  · exact Family.transfer (q:=t10_276) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_276 h)
  · exact Family.transfer (q:=t10_271) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_271 h)
  · exact Family.transfer (q:=t10_272) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_272 h)
  · exact Family.transfer (q:=t10_273) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_273 h)

theorem no9_110 (h : pending) : Family.reject 9 Registry.t9_110 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_110) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_110 h)
  · exact Family.transfer (q:=t10_348) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_348 h)
  · exact Family.transfer (q:=t10_206) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_206 h)
  · exact Family.transfer (q:=t10_250) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_250 h)
  · exact Family.transfer (q:=t10_269) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_269 h)
  · exact Family.transfer (q:=t10_275) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_275 h)
  · exact Family.transfer (q:=t10_276) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_276 h)
  · exact Family.transfer (q:=t10_275) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_275 h)
  · exact Family.transfer (q:=t10_276) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_276 h)

theorem no9_111 (h : pending) : Family.reject 9 Registry.t9_111 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_111) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_111 h)
  · exact Family.transfer (q:=t10_349) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_349 h)
  · exact Family.transfer (q:=t10_207) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_207 h)
  · exact Family.transfer (q:=t10_251) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_251 h)
  · exact Family.transfer (q:=t10_270) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_270 h)
  · exact Family.transfer (q:=t10_277) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_277 h)
  · exact Family.transfer (q:=t10_278) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_278 h)
  · exact Family.transfer (q:=t10_278) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_278 h)
  · exact Family.transfer (q:=t10_278) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_278 h)

theorem no9_112 (h : pending) : Family.reject 9 Registry.t9_112 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_112) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_112 h)
  · exact Family.transfer (q:=t10_350) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_350 h)
  · exact Family.transfer (q:=t10_208) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_208 h)
  · exact Family.transfer (q:=t10_252) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_252 h)
  · exact Family.transfer (q:=t10_271) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_271 h)
  · exact Family.transfer (q:=t10_278) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_278 h)
  · exact Family.transfer (q:=t10_281) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_281 h)
  · exact Family.transfer (q:=t10_279) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_279 h)
  · exact Family.transfer (q:=t10_280) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_280 h)

theorem no9_113 (h : pending) : Family.reject 9 Registry.t9_113 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_113) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_113 h)
  · exact Family.transfer (q:=t10_351) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_351 h)
  · exact Family.transfer (q:=t10_209) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_209 h)
  · exact Family.transfer (q:=t10_253) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_253 h)
  · exact Family.transfer (q:=t10_272) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_272 h)
  · exact Family.transfer (q:=t10_279) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_279 h)
  · exact Family.transfer (q:=t10_282) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_282 h)
  · exact Family.transfer (q:=t10_283) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_283 h)
  · exact Family.transfer (q:=t10_283) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_283 h)

theorem no9_114 (h : pending) : Family.reject 9 Registry.t9_114 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_114) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_114 h)
  · exact Family.transfer (q:=t10_352) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_352 h)
  · exact Family.transfer (q:=t10_210) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_210 h)
  · exact Family.transfer (q:=t10_254) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_254 h)
  · exact Family.transfer (q:=t10_273) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_273 h)
  · exact Family.transfer (q:=t10_280) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_280 h)
  · exact Family.transfer (q:=t10_283) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_283 h)
  · exact Family.transfer (q:=t10_284) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_284 h)
  · exact Family.transfer (q:=t10_285) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_285 h)

theorem no9_115 (h : pending) : Family.reject 9 Registry.t9_115 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_115) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_115 h)
  · exact Family.transfer (q:=t10_286) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_286 h)
  · exact Family.transfer (q:=t10_287) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_287 h)
  · exact Family.transfer (q:=t10_286) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_286 h)
  · exact Family.transfer (q:=t10_287) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_287 h)
  · exact Family.transfer (q:=t10_286) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_286 h)
  · exact Family.transfer (q:=t10_287) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_287 h)
  · exact Family.transfer (q:=t10_286) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_286 h)
  · exact Family.transfer (q:=t10_287) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_287 h)

theorem no9_116 (h : pending) : Family.reject 9 Registry.t9_116 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_116) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_116 h)
  · exact Family.transfer (q:=t10_297) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_297 h)
  · exact Family.transfer (q:=t10_301) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_301 h)
  · exact Family.transfer (q:=t10_297) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_297 h)
  · exact Family.transfer (q:=t10_301) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_301 h)
  · exact Family.transfer (q:=t10_288) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_288 h)
  · exact Family.transfer (q:=t10_289) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_289 h)
  · exact Family.transfer (q:=t10_289) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_289 h)
  · exact Family.transfer (q:=t10_289) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_289 h)

theorem no9_117 (h : pending) : Family.reject 9 Registry.t9_117 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_117) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_117 h)
  · exact Family.transfer (q:=t10_298) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_311) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_311) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_289) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_289 h)
  · exact Family.transfer (q:=t10_292) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_292 h)
  · exact Family.transfer (q:=t10_290) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_290 h)
  · exact Family.transfer (q:=t10_291) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_291 h)

theorem no9_118 (h : pending) : Family.reject 9 Registry.t9_118 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_118) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_118 h)
  · exact Family.transfer (q:=t10_299) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_299 h)
  · exact Family.transfer (q:=t10_323) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_323 h)
  · exact Family.transfer (q:=t10_299) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_299 h)
  · exact Family.transfer (q:=t10_323) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_323 h)
  · exact Family.transfer (q:=t10_290) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_290 h)
  · exact Family.transfer (q:=t10_293) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_293 h)
  · exact Family.transfer (q:=t10_294) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_294 h)
  · exact Family.transfer (q:=t10_294) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_294 h)

theorem no9_119 (h : pending) : Family.reject 9 Registry.t9_119 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_119) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_119 h)
  · exact Family.transfer (q:=t10_300) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_300 h)
  · exact Family.transfer (q:=t10_324) ![0,3,4,1,2,9,5,6,7,8] (by decide +kernel) (no10_324 h)
  · exact Family.transfer (q:=t10_300) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_300 h)
  · exact Family.transfer (q:=t10_324) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_324 h)
  · exact Family.transfer (q:=t10_291) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_291 h)
  · exact Family.transfer (q:=t10_294) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_294 h)
  · exact Family.transfer (q:=t10_295) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_295 h)
  · exact Family.transfer (q:=t10_296) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_296 h)

theorem no9_120 (h : pending) : Family.reject 9 Registry.t9_120 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_120) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_120 h)
  · exact Family.transfer (q:=t10_353) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_353 h)
  · exact Family.transfer (q:=t10_354) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_354 h)
  · exact Family.transfer (q:=t10_297) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_297 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,6,7,8,3,5,4,9] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_297) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_297 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_298 h)

theorem no9_121 (h : pending) : Family.reject 9 Registry.t9_121 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_121) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_354) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_354 h)
  · exact Family.transfer (q:=t10_364) ![0,3,4,5,1,2,9,6,7,8] (by decide +kernel) (no10_364 h)
  · exact Family.transfer (q:=t10_301) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_301 h)
  · exact Family.transfer (q:=t10_311) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_311) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_298) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_299) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_299 h)
  · exact Family.transfer (q:=t10_300) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_300 h)

theorem no9_122 (h : pending) : Family.reject 9 Registry.t9_122 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_122) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_122 h)
  · exact Family.transfer (q:=t10_355) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_355 h)
  · exact Family.transfer (q:=t10_388) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_388 h)
  · exact Family.transfer (q:=t10_302) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_302 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_303 h)

theorem no9_123 (h : pending) : Family.reject 9 Registry.t9_123 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_123) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_356 h)
  · exact Family.transfer (q:=t10_398) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_303) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_306) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_306 h)
  · exact Family.transfer (q:=t10_306) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_306 h)
  · exact Family.transfer (q:=t10_306) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_306 h)
  · exact Family.transfer (q:=t10_304) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_304 h)
  · exact Family.transfer (q:=t10_305) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_305 h)

theorem no9_124 (h : pending) : Family.reject 9 Registry.t9_124 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_124) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_124 h)
  · exact Family.transfer (q:=t10_357) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_357 h)
  · exact Family.transfer (q:=t10_418) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_418 h)
  · exact Family.transfer (q:=t10_304) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_304 h)
  · exact Family.transfer (q:=t10_312) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_312) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_307) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_307 h)
  · exact Family.transfer (q:=t10_308) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_308 h)
  · exact Family.transfer (q:=t10_308) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_308 h)

theorem no9_125 (h : pending) : Family.reject 9 Registry.t9_125 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_125) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_125 h)
  · exact Family.transfer (q:=t10_358) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_358 h)
  · exact Family.transfer (q:=t10_430) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_430 h)
  · exact Family.transfer (q:=t10_305) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_305 h)
  · exact Family.transfer (q:=t10_313) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_313 h)
  · exact Family.transfer (q:=t10_313) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_313 h)
  · exact Family.transfer (q:=t10_308) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_308 h)
  · exact Family.transfer (q:=t10_309) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_309 h)
  · exact Family.transfer (q:=t10_310) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_310 h)

theorem no9_126 (h : pending) : Family.reject 9 Registry.t9_126 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_126) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_359) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_359 h)
  · exact Family.transfer (q:=t10_450) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_450 h)
  · exact Family.transfer (q:=t10_306) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_306 h)
  · exact Family.transfer (q:=t10_325) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_325 h)
  · exact Family.transfer (q:=t10_312) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_313) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_313 h)
  · exact Family.transfer (q:=t10_312) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_313) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_313 h)

theorem no9_127 (h : pending) : Family.reject 9 Registry.t9_127 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_127) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_127 h)
  · exact Family.transfer (q:=t10_360) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_360 h)
  · exact Family.transfer (q:=t10_468) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_468 h)
  · exact Family.transfer (q:=t10_307) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_307 h)
  · exact Family.transfer (q:=t10_326) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_326 h)
  · exact Family.transfer (q:=t10_314) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_314 h)
  · exact Family.transfer (q:=t10_315) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_315 h)
  · exact Family.transfer (q:=t10_315) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_315 h)
  · exact Family.transfer (q:=t10_315) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_315 h)

theorem no9_128 (h : pending) : Family.reject 9 Registry.t9_128 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_128) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_361) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_361 h)
  · exact Family.transfer (q:=t10_479) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_479 h)
  · exact Family.transfer (q:=t10_308) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_308 h)
  · exact Family.transfer (q:=t10_327) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_327 h)
  · exact Family.transfer (q:=t10_315) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_315 h)
  · exact Family.transfer (q:=t10_318) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_318 h)
  · exact Family.transfer (q:=t10_316) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_316 h)
  · exact Family.transfer (q:=t10_317) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_317 h)

theorem no9_129 (h : pending) : Family.reject 9 Registry.t9_129 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_129) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_129 h)
  · exact Family.transfer (q:=t10_362) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_362 h)
  · exact Family.transfer (q:=t10_501) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_501 h)
  · exact Family.transfer (q:=t10_309) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_309 h)
  · exact Family.transfer (q:=t10_328) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_328 h)
  · exact Family.transfer (q:=t10_316) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_316 h)
  · exact Family.transfer (q:=t10_319) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_319 h)
  · exact Family.transfer (q:=t10_320) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_320 h)
  · exact Family.transfer (q:=t10_320) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_320 h)

theorem no9_130 (h : pending) : Family.reject 9 Registry.t9_130 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_130) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_130 h)
  · exact Family.transfer (q:=t10_363) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_363 h)
  · exact Family.transfer (q:=t10_513) ![0,3,4,5,6,7,8,1,2,9] (by decide +kernel) (no10_513 h)
  · exact Family.transfer (q:=t10_310) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_310 h)
  · exact Family.transfer (q:=t10_329) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_329 h)
  · exact Family.transfer (q:=t10_317) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_317 h)
  · exact Family.transfer (q:=t10_320) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_320 h)
  · exact Family.transfer (q:=t10_321) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_321 h)
  · exact Family.transfer (q:=t10_322) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_322 h)

theorem no9_131 (h : pending) : Family.reject 9 Registry.t9_131 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_131) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_131 h)
  · exact Family.transfer (q:=t10_364) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_364 h)
  · exact Family.transfer (q:=t10_526) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_526 h)
  · exact Family.transfer (q:=t10_311) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_323) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_323 h)
  · exact Family.transfer (q:=t10_324) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_324 h)
  · exact Family.transfer (q:=t10_311) ![0,1,2,6,9,7,8,3,4,5] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_323) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_323 h)
  · exact Family.transfer (q:=t10_324) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_324 h)

theorem no9_132 (h : pending) : Family.reject 9 Registry.t9_132 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_132) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_365) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_365 h)
  · exact Family.transfer (q:=t10_527) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_527 h)
  · exact Family.transfer (q:=t10_312) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_330) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_330 h)
  · exact Family.transfer (q:=t10_331) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_331 h)
  · exact Family.transfer (q:=t10_326) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_326 h)
  · exact Family.transfer (q:=t10_327) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_327 h)
  · exact Family.transfer (q:=t10_327) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_327 h)

theorem no9_133 (h : pending) : Family.reject 9 Registry.t9_133 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_133) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_133 h)
  · exact Family.transfer (q:=t10_366) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_366 h)
  · exact Family.transfer (q:=t10_528) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_528 h)
  · exact Family.transfer (q:=t10_313) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_313 h)
  · exact Family.transfer (q:=t10_331) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_331 h)
  · exact Family.transfer (q:=t10_341) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_341 h)
  · exact Family.transfer (q:=t10_327) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_327 h)
  · exact Family.transfer (q:=t10_328) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_328 h)
  · exact Family.transfer (q:=t10_329) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_329 h)

theorem no9_134 (h : pending) : Family.reject 9 Registry.t9_134 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_134) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_134 h)
  · exact Family.transfer (q:=t10_367) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_367 h)
  · exact Family.transfer (q:=t10_529) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_529 h)
  · exact Family.transfer (q:=t10_314) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_314 h)
  · exact Family.transfer (q:=t10_332) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_332 h)
  · exact Family.transfer (q:=t10_333) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_333 h)
  · exact Family.transfer (q:=t10_333) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_333 h)
  · exact Family.transfer (q:=t10_333) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_333 h)
  · exact Family.transfer (q:=t10_333) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_333 h)

end V13.BranchTen
