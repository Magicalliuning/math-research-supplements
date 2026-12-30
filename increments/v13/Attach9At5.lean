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

theorem no9_135 (h : pending) : Family.reject 9 Registry.t9_135 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_135) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_368) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_368 h)
  · exact Family.transfer (q:=t10_530) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_530 h)
  · exact Family.transfer (q:=t10_315) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_315 h)
  · exact Family.transfer (q:=t10_333) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_333 h)
  · exact Family.transfer (q:=t10_336) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_336 h)
  · exact Family.transfer (q:=t10_336) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_336 h)
  · exact Family.transfer (q:=t10_334) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_334 h)
  · exact Family.transfer (q:=t10_335) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_335 h)

theorem no9_136 (h : pending) : Family.reject 9 Registry.t9_136 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_136) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_136 h)
  · exact Family.transfer (q:=t10_369) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_369 h)
  · exact Family.transfer (q:=t10_531) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_531 h)
  · exact Family.transfer (q:=t10_316) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_316 h)
  · exact Family.transfer (q:=t10_334) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_334 h)
  · exact Family.transfer (q:=t10_342) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_342 h)
  · exact Family.transfer (q:=t10_337) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_337 h)
  · exact Family.transfer (q:=t10_338) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_338 h)
  · exact Family.transfer (q:=t10_338) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_338 h)

theorem no9_137 (h : pending) : Family.reject 9 Registry.t9_137 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_137) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_137 h)
  · exact Family.transfer (q:=t10_370) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_370 h)
  · exact Family.transfer (q:=t10_532) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_532 h)
  · exact Family.transfer (q:=t10_317) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_317 h)
  · exact Family.transfer (q:=t10_335) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_335 h)
  · exact Family.transfer (q:=t10_343) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_343 h)
  · exact Family.transfer (q:=t10_338) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_338 h)
  · exact Family.transfer (q:=t10_339) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_339 h)
  · exact Family.transfer (q:=t10_340) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_340 h)

theorem no9_138 (h : pending) : Family.reject 9 Registry.t9_138 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_138) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_138 h)
  · exact Family.transfer (q:=t10_371) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_371 h)
  · exact Family.transfer (q:=t10_533) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_533 h)
  · exact Family.transfer (q:=t10_318) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_318 h)
  · exact Family.transfer (q:=t10_336) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_336 h)
  · exact Family.transfer (q:=t10_342) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_342 h)
  · exact Family.transfer (q:=t10_343) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_343 h)
  · exact Family.transfer (q:=t10_342) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_342 h)
  · exact Family.transfer (q:=t10_343) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_343 h)

theorem no9_139 (h : pending) : Family.reject 9 Registry.t9_139 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_139) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_139 h)
  · exact Family.transfer (q:=t10_372) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_372 h)
  · exact Family.transfer (q:=t10_534) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_534 h)
  · exact Family.transfer (q:=t10_319) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_319 h)
  · exact Family.transfer (q:=t10_337) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_337 h)
  · exact Family.transfer (q:=t10_344) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_344 h)
  · exact Family.transfer (q:=t10_345) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_345 h)
  · exact Family.transfer (q:=t10_345) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_345 h)
  · exact Family.transfer (q:=t10_345) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_345 h)

theorem no9_140 (h : pending) : Family.reject 9 Registry.t9_140 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_140) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_140 h)
  · exact Family.transfer (q:=t10_373) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_373 h)
  · exact Family.transfer (q:=t10_535) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_535 h)
  · exact Family.transfer (q:=t10_320) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_320 h)
  · exact Family.transfer (q:=t10_338) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_338 h)
  · exact Family.transfer (q:=t10_345) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_345 h)
  · exact Family.transfer (q:=t10_348) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_348 h)
  · exact Family.transfer (q:=t10_346) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_346 h)
  · exact Family.transfer (q:=t10_347) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_347 h)

theorem no9_141 (h : pending) : Family.reject 9 Registry.t9_141 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_141) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_141 h)
  · exact Family.transfer (q:=t10_374) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_374 h)
  · exact Family.transfer (q:=t10_536) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_536 h)
  · exact Family.transfer (q:=t10_321) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_321 h)
  · exact Family.transfer (q:=t10_339) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_339 h)
  · exact Family.transfer (q:=t10_346) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_346 h)
  · exact Family.transfer (q:=t10_349) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_349 h)
  · exact Family.transfer (q:=t10_350) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_350 h)
  · exact Family.transfer (q:=t10_350) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_350 h)

theorem no9_142 (h : pending) : Family.reject 9 Registry.t9_142 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_142) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_142 h)
  · exact Family.transfer (q:=t10_375) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_375 h)
  · exact Family.transfer (q:=t10_537) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_537 h)
  · exact Family.transfer (q:=t10_322) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_322 h)
  · exact Family.transfer (q:=t10_340) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_340 h)
  · exact Family.transfer (q:=t10_347) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_347 h)
  · exact Family.transfer (q:=t10_350) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_350 h)
  · exact Family.transfer (q:=t10_351) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_351 h)
  · exact Family.transfer (q:=t10_352) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_352 h)

theorem no9_143 (h : pending) : Family.reject 9 Registry.t9_143 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_143) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_143 h)
  · exact Family.transfer (q:=t10_376) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_376 h)
  · exact Family.transfer (q:=t10_385) ![0,4,5,6,7,8,1,3,2,9] (by decide +kernel) (no10_385 h)
  · exact Family.transfer (q:=t10_385) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_385 h)
  · exact Family.transfer (q:=t10_355) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_355 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_356 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_356 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_356 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_356 h)

theorem no9_144 (h : pending) : Family.reject 9 Registry.t9_144 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_144) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_144 h)
  · exact Family.transfer (q:=t10_377) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_410) ![0,4,5,6,7,8,1,3,2,9] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_410) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_356) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_356 h)
  · exact Family.transfer (q:=t10_359) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_359 h)
  · exact Family.transfer (q:=t10_359) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_359 h)
  · exact Family.transfer (q:=t10_357) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_357 h)
  · exact Family.transfer (q:=t10_358) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_358 h)

theorem no9_145 (h : pending) : Family.reject 9 Registry.t9_145 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_145) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_145 h)
  · exact Family.transfer (q:=t10_378) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_378 h)
  · exact Family.transfer (q:=t10_443) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_443) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_357) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_357 h)
  · exact Family.transfer (q:=t10_365) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_365 h)
  · exact Family.transfer (q:=t10_360) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_360 h)
  · exact Family.transfer (q:=t10_361) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_361 h)
  · exact Family.transfer (q:=t10_361) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_361 h)

theorem no9_146 (h : pending) : Family.reject 9 Registry.t9_146 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_146) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_146 h)
  · exact Family.transfer (q:=t10_379) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_379 h)
  · exact Family.transfer (q:=t10_444) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_444 h)
  · exact Family.transfer (q:=t10_444) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_444 h)
  · exact Family.transfer (q:=t10_358) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_358 h)
  · exact Family.transfer (q:=t10_366) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_366 h)
  · exact Family.transfer (q:=t10_361) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_361 h)
  · exact Family.transfer (q:=t10_362) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_362 h)
  · exact Family.transfer (q:=t10_363) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_363 h)

theorem no9_147 (h : pending) : Family.reject 9 Registry.t9_147 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_147) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_147 h)
  · exact Family.transfer (q:=t10_380) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_380 h)
  · exact Family.transfer (q:=t10_445) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_445 h)
  · exact Family.transfer (q:=t10_445) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_445 h)
  · exact Family.transfer (q:=t10_359) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_359 h)
  · exact Family.transfer (q:=t10_365) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_365 h)
  · exact Family.transfer (q:=t10_366) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_366 h)
  · exact Family.transfer (q:=t10_365) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_365 h)
  · exact Family.transfer (q:=t10_366) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_366 h)

theorem no9_148 (h : pending) : Family.reject 9 Registry.t9_148 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_148) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_148 h)
  · exact Family.transfer (q:=t10_381) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_381 h)
  · exact Family.transfer (q:=t10_446) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_446 h)
  · exact Family.transfer (q:=t10_446) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_446 h)
  · exact Family.transfer (q:=t10_360) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_360 h)
  · exact Family.transfer (q:=t10_367) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_367 h)
  · exact Family.transfer (q:=t10_368) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_368 h)
  · exact Family.transfer (q:=t10_368) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_368 h)
  · exact Family.transfer (q:=t10_368) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_368 h)

theorem no9_149 (h : pending) : Family.reject 9 Registry.t9_149 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_149) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_149 h)
  · exact Family.transfer (q:=t10_382) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_382 h)
  · exact Family.transfer (q:=t10_447) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_447 h)
  · exact Family.transfer (q:=t10_447) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_447 h)
  · exact Family.transfer (q:=t10_361) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_361 h)
  · exact Family.transfer (q:=t10_368) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_368 h)
  · exact Family.transfer (q:=t10_371) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_371 h)
  · exact Family.transfer (q:=t10_369) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_369 h)
  · exact Family.transfer (q:=t10_370) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_370 h)

theorem no9_150 (h : pending) : Family.reject 9 Registry.t9_150 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_150) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_150 h)
  · exact Family.transfer (q:=t10_383) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_383 h)
  · exact Family.transfer (q:=t10_448) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_448 h)
  · exact Family.transfer (q:=t10_448) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_448 h)
  · exact Family.transfer (q:=t10_362) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_362 h)
  · exact Family.transfer (q:=t10_369) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_369 h)
  · exact Family.transfer (q:=t10_372) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_372 h)
  · exact Family.transfer (q:=t10_373) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_373 h)
  · exact Family.transfer (q:=t10_373) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_373 h)

theorem no9_151 (h : pending) : Family.reject 9 Registry.t9_151 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_151) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_151 h)
  · exact Family.transfer (q:=t10_384) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_384 h)
  · exact Family.transfer (q:=t10_449) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_449 h)
  · exact Family.transfer (q:=t10_449) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_449 h)
  · exact Family.transfer (q:=t10_363) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_363 h)
  · exact Family.transfer (q:=t10_370) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_370 h)
  · exact Family.transfer (q:=t10_373) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_373 h)
  · exact Family.transfer (q:=t10_374) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_374 h)
  · exact Family.transfer (q:=t10_375) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_375 h)

theorem no9_152 (h : pending) : Family.reject 9 Registry.t9_152 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_152) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_152 h)
  · exact Family.transfer (q:=t10_376) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_376 h)
  · exact Family.transfer (q:=t10_377) ![0,5,6,7,8,1,3,4,2,9] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_377) ![0,5,6,7,8,1,2,4,3,9] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_377) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_376) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_376 h)
  · exact Family.transfer (q:=t10_377) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_377) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_377) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_377 h)

theorem no9_153 (h : pending) : Family.reject 9 Registry.t9_153 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_153) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_153 h)
  · exact Family.transfer (q:=t10_385) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_385 h)
  · exact Family.transfer (q:=t10_410) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_410) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_410) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_377) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_377 h)
  · exact Family.transfer (q:=t10_380) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_380 h)
  · exact Family.transfer (q:=t10_378) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_378 h)
  · exact Family.transfer (q:=t10_379) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_379 h)

theorem no9_154 (h : pending) : Family.reject 9 Registry.t9_154 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_154) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_154 h)
  · exact Family.transfer (q:=t10_386) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_386 h)
  · exact Family.transfer (q:=t10_411) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_411 h)
  · exact Family.transfer (q:=t10_411) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_411 h)
  · exact Family.transfer (q:=t10_411) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_411 h)
  · exact Family.transfer (q:=t10_378) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_378 h)
  · exact Family.transfer (q:=t10_381) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_381 h)
  · exact Family.transfer (q:=t10_382) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_382 h)
  · exact Family.transfer (q:=t10_382) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_382 h)

theorem no9_155 (h : pending) : Family.reject 9 Registry.t9_155 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_155) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_155 h)
  · exact Family.transfer (q:=t10_387) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_387 h)
  · exact Family.transfer (q:=t10_412) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_412 h)
  · exact Family.transfer (q:=t10_412) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_412 h)
  · exact Family.transfer (q:=t10_412) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_412 h)
  · exact Family.transfer (q:=t10_379) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_379 h)
  · exact Family.transfer (q:=t10_382) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_382 h)
  · exact Family.transfer (q:=t10_383) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_383 h)
  · exact Family.transfer (q:=t10_384) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_384 h)

theorem no9_156 (h : pending) : Family.reject 9 Registry.t9_156 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_156) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_156 h)
  · exact Family.transfer (q:=t10_388) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_388 h)
  · exact Family.transfer (q:=t10_398) ![0,1,3,4,5,2,9,6,7,8] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_398) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_398) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_398) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_385) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_385 h)
  · exact Family.transfer (q:=t10_386) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_386 h)
  · exact Family.transfer (q:=t10_387) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_387 h)

theorem no9_157 (h : pending) : Family.reject 9 Registry.t9_157 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_157) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_157 h)
  · exact Family.transfer (q:=t10_389) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_389 h)
  · exact Family.transfer (q:=t10_390) ![0,1,3,4,5,6,7,8,2,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,4,5,6,7,8,3,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_390 h)

theorem no9_158 (h : pending) : Family.reject 9 Registry.t9_158 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_158) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_390) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_390 h)
  · exact Family.transfer (q:=t10_393) ![0,1,3,4,5,6,2,9,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_393) ![0,1,2,4,5,6,3,9,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_393) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_393) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_393) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_391) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_391 h)
  · exact Family.transfer (q:=t10_392) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_392 h)

theorem no9_159 (h : pending) : Family.reject 9 Registry.t9_159 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_159) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_159 h)
  · exact Family.transfer (q:=t10_391) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_391 h)
  · exact Family.transfer (q:=t10_399) ![0,1,3,4,5,2,9,6,7,8] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_394) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_394 h)
  · exact Family.transfer (q:=t10_395) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_395 h)
  · exact Family.transfer (q:=t10_395) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_395 h)

theorem no9_160 (h : pending) : Family.reject 9 Registry.t9_160 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_160) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_160 h)
  · exact Family.transfer (q:=t10_392) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_392 h)
  · exact Family.transfer (q:=t10_400) ![0,1,3,4,5,2,9,6,7,8] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_395) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_395 h)
  · exact Family.transfer (q:=t10_396) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_396 h)
  · exact Family.transfer (q:=t10_397) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_397 h)

theorem no9_161 (h : pending) : Family.reject 9 Registry.t9_161 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_161) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_393) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_393 h)
  · exact Family.transfer (q:=t10_413) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_413 h)
  · exact Family.transfer (q:=t10_413) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_413 h)
  · exact Family.transfer (q:=t10_413) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_413 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_400 h)

end V13.BranchTen
