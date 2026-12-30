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

theorem no9_162 (h : pending) : Family.reject 9 Registry.t9_162 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_162) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_162 h)
  · exact Family.transfer (q:=t10_394) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_394 h)
  · exact Family.transfer (q:=t10_414) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_414 h)
  · exact Family.transfer (q:=t10_414) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_414 h)
  · exact Family.transfer (q:=t10_414) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_414 h)
  · exact Family.transfer (q:=t10_401) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_401 h)
  · exact Family.transfer (q:=t10_402) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_402 h)
  · exact Family.transfer (q:=t10_402) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_402 h)
  · exact Family.transfer (q:=t10_402) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_402 h)

theorem no9_163 (h : pending) : Family.reject 9 Registry.t9_163 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_163) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_163 h)
  · exact Family.transfer (q:=t10_395) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_395 h)
  · exact Family.transfer (q:=t10_415) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_402) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_402 h)
  · exact Family.transfer (q:=t10_405) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_405 h)
  · exact Family.transfer (q:=t10_403) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_403 h)
  · exact Family.transfer (q:=t10_404) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_404 h)

theorem no9_164 (h : pending) : Family.reject 9 Registry.t9_164 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_164) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_164 h)
  · exact Family.transfer (q:=t10_396) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_396 h)
  · exact Family.transfer (q:=t10_416) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_416 h)
  · exact Family.transfer (q:=t10_416) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_416 h)
  · exact Family.transfer (q:=t10_416) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_416 h)
  · exact Family.transfer (q:=t10_403) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_403 h)
  · exact Family.transfer (q:=t10_406) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_406 h)
  · exact Family.transfer (q:=t10_407) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_407 h)
  · exact Family.transfer (q:=t10_407) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_407 h)

theorem no9_165 (h : pending) : Family.reject 9 Registry.t9_165 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_165) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_165 h)
  · exact Family.transfer (q:=t10_397) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_397 h)
  · exact Family.transfer (q:=t10_417) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_417 h)
  · exact Family.transfer (q:=t10_417) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_417 h)
  · exact Family.transfer (q:=t10_417) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_417 h)
  · exact Family.transfer (q:=t10_404) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_404 h)
  · exact Family.transfer (q:=t10_407) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_407 h)
  · exact Family.transfer (q:=t10_408) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_408 h)
  · exact Family.transfer (q:=t10_409) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_409 h)

theorem no9_166 (h : pending) : Family.reject 9 Registry.t9_166 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_166) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_398) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_398 h)
  · exact Family.transfer (q:=t10_450) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_450 h)
  · exact Family.transfer (q:=t10_450) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_450 h)
  · exact Family.transfer (q:=t10_418) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_418 h)
  · exact Family.transfer (q:=t10_430) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_430 h)
  · exact Family.transfer (q:=t10_410) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_411) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_411 h)
  · exact Family.transfer (q:=t10_412) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_412 h)

theorem no9_167 (h : pending) : Family.reject 9 Registry.t9_167 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_167) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_399) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_399 h)
  · exact Family.transfer (q:=t10_451) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_451) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_419) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_419 h)
  · exact Family.transfer (q:=t10_420) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_420 h)
  · exact Family.transfer (q:=t10_414) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_414 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_415 h)

theorem no9_168 (h : pending) : Family.reject 9 Registry.t9_168 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_168) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_400) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_400 h)
  · exact Family.transfer (q:=t10_452) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_452 h)
  · exact Family.transfer (q:=t10_452) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_452 h)
  · exact Family.transfer (q:=t10_420) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_420 h)
  · exact Family.transfer (q:=t10_431) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_431 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_416) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_416 h)
  · exact Family.transfer (q:=t10_417) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_417 h)

theorem no9_169 (h : pending) : Family.reject 9 Registry.t9_169 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_169) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_169 h)
  · exact Family.transfer (q:=t10_401) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_401 h)
  · exact Family.transfer (q:=t10_453) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_453 h)
  · exact Family.transfer (q:=t10_453) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_453 h)
  · exact Family.transfer (q:=t10_421) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_421 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_422 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_422 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_422 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_422 h)

theorem no9_170 (h : pending) : Family.reject 9 Registry.t9_170 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_170) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_170 h)
  · exact Family.transfer (q:=t10_402) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_402 h)
  · exact Family.transfer (q:=t10_454) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_454) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_422 h)
  · exact Family.transfer (q:=t10_425) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_425 h)
  · exact Family.transfer (q:=t10_425) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_425 h)
  · exact Family.transfer (q:=t10_423) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_423 h)
  · exact Family.transfer (q:=t10_424) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_424 h)

theorem no9_171 (h : pending) : Family.reject 9 Registry.t9_171 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_171) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_171 h)
  · exact Family.transfer (q:=t10_403) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_403 h)
  · exact Family.transfer (q:=t10_455) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_455 h)
  · exact Family.transfer (q:=t10_455) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_455 h)
  · exact Family.transfer (q:=t10_423) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_423 h)
  · exact Family.transfer (q:=t10_432) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_432 h)
  · exact Family.transfer (q:=t10_426) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_426 h)
  · exact Family.transfer (q:=t10_427) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_427 h)
  · exact Family.transfer (q:=t10_427) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_427 h)

theorem no9_172 (h : pending) : Family.reject 9 Registry.t9_172 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_172) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_172 h)
  · exact Family.transfer (q:=t10_404) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_404 h)
  · exact Family.transfer (q:=t10_456) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_456 h)
  · exact Family.transfer (q:=t10_456) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_456 h)
  · exact Family.transfer (q:=t10_424) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_424 h)
  · exact Family.transfer (q:=t10_433) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_433 h)
  · exact Family.transfer (q:=t10_427) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_427 h)
  · exact Family.transfer (q:=t10_428) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_428 h)
  · exact Family.transfer (q:=t10_429) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_429 h)

theorem no9_173 (h : pending) : Family.reject 9 Registry.t9_173 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_173) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_173 h)
  · exact Family.transfer (q:=t10_405) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_405 h)
  · exact Family.transfer (q:=t10_457) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_457 h)
  · exact Family.transfer (q:=t10_457) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_457 h)
  · exact Family.transfer (q:=t10_425) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_425 h)
  · exact Family.transfer (q:=t10_432) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_432 h)
  · exact Family.transfer (q:=t10_433) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_433 h)
  · exact Family.transfer (q:=t10_432) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_432 h)
  · exact Family.transfer (q:=t10_433) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_433 h)

theorem no9_174 (h : pending) : Family.reject 9 Registry.t9_174 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_174) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_174 h)
  · exact Family.transfer (q:=t10_406) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_406 h)
  · exact Family.transfer (q:=t10_458) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_458 h)
  · exact Family.transfer (q:=t10_458) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_458 h)
  · exact Family.transfer (q:=t10_426) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_426 h)
  · exact Family.transfer (q:=t10_434) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_434 h)
  · exact Family.transfer (q:=t10_435) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_435 h)
  · exact Family.transfer (q:=t10_435) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_435 h)
  · exact Family.transfer (q:=t10_435) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_435 h)

theorem no9_175 (h : pending) : Family.reject 9 Registry.t9_175 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_175) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_175 h)
  · exact Family.transfer (q:=t10_407) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_407 h)
  · exact Family.transfer (q:=t10_459) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_459 h)
  · exact Family.transfer (q:=t10_459) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_459 h)
  · exact Family.transfer (q:=t10_427) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_427 h)
  · exact Family.transfer (q:=t10_435) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_435 h)
  · exact Family.transfer (q:=t10_438) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_438 h)
  · exact Family.transfer (q:=t10_436) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_436 h)
  · exact Family.transfer (q:=t10_437) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_437 h)

theorem no9_176 (h : pending) : Family.reject 9 Registry.t9_176 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_176) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_176 h)
  · exact Family.transfer (q:=t10_408) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_408 h)
  · exact Family.transfer (q:=t10_460) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_460 h)
  · exact Family.transfer (q:=t10_460) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_460 h)
  · exact Family.transfer (q:=t10_428) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_428 h)
  · exact Family.transfer (q:=t10_436) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_436 h)
  · exact Family.transfer (q:=t10_439) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_439 h)
  · exact Family.transfer (q:=t10_440) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_440 h)
  · exact Family.transfer (q:=t10_440) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_440 h)

theorem no9_177 (h : pending) : Family.reject 9 Registry.t9_177 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_177) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_177 h)
  · exact Family.transfer (q:=t10_409) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_409 h)
  · exact Family.transfer (q:=t10_461) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_461 h)
  · exact Family.transfer (q:=t10_461) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_461 h)
  · exact Family.transfer (q:=t10_429) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_429 h)
  · exact Family.transfer (q:=t10_437) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_437 h)
  · exact Family.transfer (q:=t10_440) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_440 h)
  · exact Family.transfer (q:=t10_441) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_441 h)
  · exact Family.transfer (q:=t10_442) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_442 h)

theorem no9_178 (h : pending) : Family.reject 9 Registry.t9_178 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_178) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_178 h)
  · exact Family.transfer (q:=t10_410) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_445) ![0,5,6,7,8,1,2,9,3,4] (by decide +kernel) (no10_445 h)
  · exact Family.transfer (q:=t10_443) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_444) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_444 h)
  · exact Family.transfer (q:=t10_410) ![0,5,6,9,7,8,1,2,3,4] (by decide +kernel) (no10_410 h)
  · exact Family.transfer (q:=t10_445) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_445 h)
  · exact Family.transfer (q:=t10_443) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_444) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_444 h)

theorem no9_179 (h : pending) : Family.reject 9 Registry.t9_179 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_179) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_179 h)
  · exact Family.transfer (q:=t10_411) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_411 h)
  · exact Family.transfer (q:=t10_538) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_538 h)
  · exact Family.transfer (q:=t10_462) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_462 h)
  · exact Family.transfer (q:=t10_492) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_492 h)
  · exact Family.transfer (q:=t10_443) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_446) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_446 h)
  · exact Family.transfer (q:=t10_447) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_447 h)
  · exact Family.transfer (q:=t10_447) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_447 h)

theorem no9_180 (h : pending) : Family.reject 9 Registry.t9_180 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_180) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_180 h)
  · exact Family.transfer (q:=t10_412) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_412 h)
  · exact Family.transfer (q:=t10_539) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_539 h)
  · exact Family.transfer (q:=t10_463) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_463 h)
  · exact Family.transfer (q:=t10_493) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_493 h)
  · exact Family.transfer (q:=t10_444) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_444 h)
  · exact Family.transfer (q:=t10_447) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_447 h)
  · exact Family.transfer (q:=t10_448) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_448 h)
  · exact Family.transfer (q:=t10_449) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_449 h)

theorem no9_181 (h : pending) : Family.reject 9 Registry.t9_181 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_181) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_181 h)
  · exact Family.transfer (q:=t10_413) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_413 h)
  · exact Family.transfer (q:=t10_540) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_540 h)
  · exact Family.transfer (q:=t10_451) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_452) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_452 h)
  · exact Family.transfer (q:=t10_451) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_452) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_452 h)
  · exact Family.transfer (q:=t10_451) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_452) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_452 h)

theorem no9_182 (h : pending) : Family.reject 9 Registry.t9_182 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_182) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_182 h)
  · exact Family.transfer (q:=t10_414) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_414 h)
  · exact Family.transfer (q:=t10_541) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_541 h)
  · exact Family.transfer (q:=t10_464) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_464 h)
  · exact Family.transfer (q:=t10_469) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_469 h)
  · exact Family.transfer (q:=t10_453) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_453 h)
  · exact Family.transfer (q:=t10_454) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_454) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_454) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_454 h)

theorem no9_183 (h : pending) : Family.reject 9 Registry.t9_183 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_183) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_415) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_415 h)
  · exact Family.transfer (q:=t10_542) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_542 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_480) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_454) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_457) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_457 h)
  · exact Family.transfer (q:=t10_455) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_455 h)
  · exact Family.transfer (q:=t10_456) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_456 h)

theorem no9_184 (h : pending) : Family.reject 9 Registry.t9_184 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_184) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_184 h)
  · exact Family.transfer (q:=t10_416) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_416 h)
  · exact Family.transfer (q:=t10_543) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_543 h)
  · exact Family.transfer (q:=t10_466) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_466 h)
  · exact Family.transfer (q:=t10_494) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_494 h)
  · exact Family.transfer (q:=t10_455) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_455 h)
  · exact Family.transfer (q:=t10_458) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_458 h)
  · exact Family.transfer (q:=t10_459) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_459 h)
  · exact Family.transfer (q:=t10_459) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_459 h)

theorem no9_185 (h : pending) : Family.reject 9 Registry.t9_185 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_185) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_185 h)
  · exact Family.transfer (q:=t10_417) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_417 h)
  · exact Family.transfer (q:=t10_544) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_544 h)
  · exact Family.transfer (q:=t10_467) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_467 h)
  · exact Family.transfer (q:=t10_495) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_495 h)
  · exact Family.transfer (q:=t10_456) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_456 h)
  · exact Family.transfer (q:=t10_459) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_459 h)
  · exact Family.transfer (q:=t10_460) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_460 h)
  · exact Family.transfer (q:=t10_461) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_461 h)

theorem no9_186 (h : pending) : Family.reject 9 Registry.t9_186 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_186) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_186 h)
  · exact Family.transfer (q:=t10_418) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_418 h)
  · exact Family.transfer (q:=t10_527) ![0,6,7,8,1,2,9,3,4,5] (by decide +kernel) (no10_527 h)
  · exact Family.transfer (q:=t10_468) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_468 h)
  · exact Family.transfer (q:=t10_479) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_479 h)
  · exact Family.transfer (q:=t10_479) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_479 h)
  · exact Family.transfer (q:=t10_443) ![0,6,9,7,8,1,2,3,4,5] (by decide +kernel) (no10_443 h)
  · exact Family.transfer (q:=t10_462) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_462 h)
  · exact Family.transfer (q:=t10_463) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_463 h)

theorem no9_187 (h : pending) : Family.reject 9 Registry.t9_187 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_187) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_187 h)
  · exact Family.transfer (q:=t10_419) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_419 h)
  · exact Family.transfer (q:=t10_545) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_545 h)
  · exact Family.transfer (q:=t10_464) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_464 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,6,7,8,3,5,4,9] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_464) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_464 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_465 h)

theorem no9_188 (h : pending) : Family.reject 9 Registry.t9_188 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_188) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_188 h)
  · exact Family.transfer (q:=t10_420) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_420 h)
  · exact Family.transfer (q:=t10_546) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_546 h)
  · exact Family.transfer (q:=t10_469) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_469 h)
  · exact Family.transfer (q:=t10_480) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_480) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_465) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_466) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_466 h)
  · exact Family.transfer (q:=t10_467) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_467 h)

end V13.BranchTen
