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

theorem no9_189 (h : pending) : Family.reject 9 Registry.t9_189 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_189) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_189 h)
  · exact Family.transfer (q:=t10_421) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_421 h)
  · exact Family.transfer (q:=t10_547) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_547 h)
  · exact Family.transfer (q:=t10_470) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_470 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_471 h)

theorem no9_190 (h : pending) : Family.reject 9 Registry.t9_190 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_190) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_422) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_422 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_548 h)
  · exact Family.transfer (q:=t10_471) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_474) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_474 h)
  · exact Family.transfer (q:=t10_474) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_474 h)
  · exact Family.transfer (q:=t10_474) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_474 h)
  · exact Family.transfer (q:=t10_472) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_472 h)
  · exact Family.transfer (q:=t10_473) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_473 h)

theorem no9_191 (h : pending) : Family.reject 9 Registry.t9_191 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_191) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_191 h)
  · exact Family.transfer (q:=t10_423) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_423 h)
  · exact Family.transfer (q:=t10_549) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_549 h)
  · exact Family.transfer (q:=t10_472) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_472 h)
  · exact Family.transfer (q:=t10_481) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_481) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_475) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_475 h)
  · exact Family.transfer (q:=t10_476) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_476 h)
  · exact Family.transfer (q:=t10_476) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_476 h)

theorem no9_192 (h : pending) : Family.reject 9 Registry.t9_192 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_192) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_192 h)
  · exact Family.transfer (q:=t10_424) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_424 h)
  · exact Family.transfer (q:=t10_550) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_550 h)
  · exact Family.transfer (q:=t10_473) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_473 h)
  · exact Family.transfer (q:=t10_482) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_482 h)
  · exact Family.transfer (q:=t10_482) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_482 h)
  · exact Family.transfer (q:=t10_476) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_476 h)
  · exact Family.transfer (q:=t10_477) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_477 h)
  · exact Family.transfer (q:=t10_478) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_478 h)

theorem no9_193 (h : pending) : Family.reject 9 Registry.t9_193 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_193) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_193 h)
  · exact Family.transfer (q:=t10_425) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_425 h)
  · exact Family.transfer (q:=t10_551) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_551 h)
  · exact Family.transfer (q:=t10_474) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_474 h)
  · exact Family.transfer (q:=t10_496) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_496 h)
  · exact Family.transfer (q:=t10_481) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_482) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_482 h)
  · exact Family.transfer (q:=t10_481) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_482) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_482 h)

theorem no9_194 (h : pending) : Family.reject 9 Registry.t9_194 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_194) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_194 h)
  · exact Family.transfer (q:=t10_426) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_426 h)
  · exact Family.transfer (q:=t10_552) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_552 h)
  · exact Family.transfer (q:=t10_475) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_475 h)
  · exact Family.transfer (q:=t10_497) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_497 h)
  · exact Family.transfer (q:=t10_483) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_483 h)
  · exact Family.transfer (q:=t10_484) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_484 h)
  · exact Family.transfer (q:=t10_484) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_484 h)
  · exact Family.transfer (q:=t10_484) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_484 h)

theorem no9_195 (h : pending) : Family.reject 9 Registry.t9_195 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_195) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_195 h)
  · exact Family.transfer (q:=t10_427) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_427 h)
  · exact Family.transfer (q:=t10_553) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_553 h)
  · exact Family.transfer (q:=t10_476) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_476 h)
  · exact Family.transfer (q:=t10_498) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_498 h)
  · exact Family.transfer (q:=t10_484) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_484 h)
  · exact Family.transfer (q:=t10_487) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_487 h)
  · exact Family.transfer (q:=t10_485) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_485 h)
  · exact Family.transfer (q:=t10_486) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_486 h)

theorem no9_196 (h : pending) : Family.reject 9 Registry.t9_196 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_196) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_196 h)
  · exact Family.transfer (q:=t10_428) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_428 h)
  · exact Family.transfer (q:=t10_554) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_554 h)
  · exact Family.transfer (q:=t10_477) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_477 h)
  · exact Family.transfer (q:=t10_499) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_499 h)
  · exact Family.transfer (q:=t10_485) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_485 h)
  · exact Family.transfer (q:=t10_488) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_488 h)
  · exact Family.transfer (q:=t10_489) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_489 h)
  · exact Family.transfer (q:=t10_489) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_489 h)

theorem no9_197 (h : pending) : Family.reject 9 Registry.t9_197 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_197) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_197 h)
  · exact Family.transfer (q:=t10_429) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_429 h)
  · exact Family.transfer (q:=t10_555) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_555 h)
  · exact Family.transfer (q:=t10_478) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_478 h)
  · exact Family.transfer (q:=t10_500) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_500 h)
  · exact Family.transfer (q:=t10_486) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_486 h)
  · exact Family.transfer (q:=t10_489) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_489 h)
  · exact Family.transfer (q:=t10_490) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_490 h)
  · exact Family.transfer (q:=t10_491) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_491 h)

theorem no9_198 (h : pending) : Family.reject 9 Registry.t9_198 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_198) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_198 h)
  · exact Family.transfer (q:=t10_430) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_430 h)
  · exact Family.transfer (q:=t10_528) ![0,6,7,8,1,2,9,3,4,5] (by decide +kernel) (no10_528 h)
  · exact Family.transfer (q:=t10_479) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_479 h)
  · exact Family.transfer (q:=t10_501) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_501 h)
  · exact Family.transfer (q:=t10_513) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_513 h)
  · exact Family.transfer (q:=t10_444) ![0,6,9,7,8,1,2,3,4,5] (by decide +kernel) (no10_444 h)
  · exact Family.transfer (q:=t10_492) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_492 h)
  · exact Family.transfer (q:=t10_493) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_493 h)

theorem no9_199 (h : pending) : Family.reject 9 Registry.t9_199 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_199) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_199 h)
  · exact Family.transfer (q:=t10_431) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_431 h)
  · exact Family.transfer (q:=t10_556) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_556 h)
  · exact Family.transfer (q:=t10_480) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_494) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_494 h)
  · exact Family.transfer (q:=t10_495) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_495 h)
  · exact Family.transfer (q:=t10_480) ![0,1,2,6,9,7,8,3,4,5] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_494) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_494 h)
  · exact Family.transfer (q:=t10_495) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_495 h)

theorem no9_200 (h : pending) : Family.reject 9 Registry.t9_200 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_200) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_200 h)
  · exact Family.transfer (q:=t10_432) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_432 h)
  · exact Family.transfer (q:=t10_557) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_557 h)
  · exact Family.transfer (q:=t10_481) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_502) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_502 h)
  · exact Family.transfer (q:=t10_503) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_503 h)
  · exact Family.transfer (q:=t10_497) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_497 h)
  · exact Family.transfer (q:=t10_498) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_498 h)
  · exact Family.transfer (q:=t10_498) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_498 h)

theorem no9_201 (h : pending) : Family.reject 9 Registry.t9_201 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_201) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_201 h)
  · exact Family.transfer (q:=t10_433) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_433 h)
  · exact Family.transfer (q:=t10_558) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_558 h)
  · exact Family.transfer (q:=t10_482) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_482 h)
  · exact Family.transfer (q:=t10_503) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_503 h)
  · exact Family.transfer (q:=t10_514) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_514 h)
  · exact Family.transfer (q:=t10_498) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_498 h)
  · exact Family.transfer (q:=t10_499) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_499 h)
  · exact Family.transfer (q:=t10_500) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_500 h)

theorem no9_202 (h : pending) : Family.reject 9 Registry.t9_202 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_202) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_202 h)
  · exact Family.transfer (q:=t10_434) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_434 h)
  · exact Family.transfer (q:=t10_559) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_559 h)
  · exact Family.transfer (q:=t10_483) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_483 h)
  · exact Family.transfer (q:=t10_504) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_504 h)
  · exact Family.transfer (q:=t10_505) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_505 h)
  · exact Family.transfer (q:=t10_505) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_505 h)
  · exact Family.transfer (q:=t10_505) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_505 h)
  · exact Family.transfer (q:=t10_505) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_505 h)

theorem no9_203 (h : pending) : Family.reject 9 Registry.t9_203 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_203) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_203 h)
  · exact Family.transfer (q:=t10_435) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_435 h)
  · exact Family.transfer (q:=t10_560) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_560 h)
  · exact Family.transfer (q:=t10_484) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_484 h)
  · exact Family.transfer (q:=t10_505) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_505 h)
  · exact Family.transfer (q:=t10_508) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_508 h)
  · exact Family.transfer (q:=t10_508) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_508 h)
  · exact Family.transfer (q:=t10_506) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_506 h)
  · exact Family.transfer (q:=t10_507) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_507 h)

theorem no9_204 (h : pending) : Family.reject 9 Registry.t9_204 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_204) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_204 h)
  · exact Family.transfer (q:=t10_436) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_436 h)
  · exact Family.transfer (q:=t10_561) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_561 h)
  · exact Family.transfer (q:=t10_485) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_485 h)
  · exact Family.transfer (q:=t10_506) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_506 h)
  · exact Family.transfer (q:=t10_515) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_515 h)
  · exact Family.transfer (q:=t10_509) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_509 h)
  · exact Family.transfer (q:=t10_510) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_510 h)
  · exact Family.transfer (q:=t10_510) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_510 h)

theorem no9_205 (h : pending) : Family.reject 9 Registry.t9_205 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_205) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_205 h)
  · exact Family.transfer (q:=t10_437) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_437 h)
  · exact Family.transfer (q:=t10_562) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_562 h)
  · exact Family.transfer (q:=t10_486) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_486 h)
  · exact Family.transfer (q:=t10_507) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_507 h)
  · exact Family.transfer (q:=t10_516) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_516 h)
  · exact Family.transfer (q:=t10_510) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_510 h)
  · exact Family.transfer (q:=t10_511) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_511 h)
  · exact Family.transfer (q:=t10_512) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_512 h)

theorem no9_206 (h : pending) : Family.reject 9 Registry.t9_206 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_206) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_206 h)
  · exact Family.transfer (q:=t10_438) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_438 h)
  · exact Family.transfer (q:=t10_563) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_563 h)
  · exact Family.transfer (q:=t10_487) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_487 h)
  · exact Family.transfer (q:=t10_508) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_508 h)
  · exact Family.transfer (q:=t10_515) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_515 h)
  · exact Family.transfer (q:=t10_516) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_516 h)
  · exact Family.transfer (q:=t10_515) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_515 h)
  · exact Family.transfer (q:=t10_516) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_516 h)

theorem no9_207 (h : pending) : Family.reject 9 Registry.t9_207 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_207) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_207 h)
  · exact Family.transfer (q:=t10_439) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_439 h)
  · exact Family.transfer (q:=t10_564) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_564 h)
  · exact Family.transfer (q:=t10_488) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_488 h)
  · exact Family.transfer (q:=t10_509) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_509 h)
  · exact Family.transfer (q:=t10_517) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_517 h)
  · exact Family.transfer (q:=t10_518) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_518 h)
  · exact Family.transfer (q:=t10_518) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_518 h)
  · exact Family.transfer (q:=t10_518) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_518 h)

theorem no9_208 (h : pending) : Family.reject 9 Registry.t9_208 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_208) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_208 h)
  · exact Family.transfer (q:=t10_440) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_440 h)
  · exact Family.transfer (q:=t10_565) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_565 h)
  · exact Family.transfer (q:=t10_489) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_489 h)
  · exact Family.transfer (q:=t10_510) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_510 h)
  · exact Family.transfer (q:=t10_518) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_518 h)
  · exact Family.transfer (q:=t10_521) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_521 h)
  · exact Family.transfer (q:=t10_519) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_519 h)
  · exact Family.transfer (q:=t10_520) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_520 h)

theorem no9_209 (h : pending) : Family.reject 9 Registry.t9_209 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_209) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_209 h)
  · exact Family.transfer (q:=t10_441) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_441 h)
  · exact Family.transfer (q:=t10_566) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_566 h)
  · exact Family.transfer (q:=t10_490) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_490 h)
  · exact Family.transfer (q:=t10_511) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_511 h)
  · exact Family.transfer (q:=t10_519) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_519 h)
  · exact Family.transfer (q:=t10_522) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_522 h)
  · exact Family.transfer (q:=t10_523) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_523 h)
  · exact Family.transfer (q:=t10_523) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_523 h)

theorem no9_210 (h : pending) : Family.reject 9 Registry.t9_210 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_210) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_210 h)
  · exact Family.transfer (q:=t10_442) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_442 h)
  · exact Family.transfer (q:=t10_567) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_567 h)
  · exact Family.transfer (q:=t10_491) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_491 h)
  · exact Family.transfer (q:=t10_512) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_512 h)
  · exact Family.transfer (q:=t10_520) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_520 h)
  · exact Family.transfer (q:=t10_523) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_523 h)
  · exact Family.transfer (q:=t10_524) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_524 h)
  · exact Family.transfer (q:=t10_525) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_525 h)

theorem no9_211 (h : pending) : Family.reject 9 Registry.t9_211 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_211) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_211 h)
  · exact Family.transfer (q:=t10_445) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_445 h)
  · exact Family.transfer (q:=t10_538) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_538 h)
  · exact Family.transfer (q:=t10_539) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_539 h)
  · exact Family.transfer (q:=t10_450) ![0,4,9,5,6,7,8,1,2,3] (by decide +kernel) (no10_450 h)
  · exact Family.transfer (q:=t10_527) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_527 h)
  · exact Family.transfer (q:=t10_528) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_528 h)
  · exact Family.transfer (q:=t10_527) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_527 h)
  · exact Family.transfer (q:=t10_528) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_528 h)

theorem no9_212 (h : pending) : Family.reject 9 Registry.t9_212 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_212) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_212 h)
  · exact Family.transfer (q:=t10_446) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_446 h)
  · exact Family.transfer (q:=t10_568) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_568 h)
  · exact Family.transfer (q:=t10_581) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_581 h)
  · exact Family.transfer (q:=t10_468) ![0,4,9,5,6,7,8,1,2,3] (by decide +kernel) (no10_468 h)
  · exact Family.transfer (q:=t10_529) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_529 h)
  · exact Family.transfer (q:=t10_530) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_530 h)
  · exact Family.transfer (q:=t10_530) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_530 h)
  · exact Family.transfer (q:=t10_530) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_530 h)

theorem no9_213 (h : pending) : Family.reject 9 Registry.t9_213 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_213) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_213 h)
  · exact Family.transfer (q:=t10_447) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_447 h)
  · exact Family.transfer (q:=t10_569) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_569 h)
  · exact Family.transfer (q:=t10_608) ![0,4,5,6,7,8,1,2,3,9] (by decide +kernel) (no10_608 h)
  · exact Family.transfer (q:=t10_479) ![0,4,9,5,6,7,8,1,2,3] (by decide +kernel) (no10_479 h)
  · exact Family.transfer (q:=t10_530) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_530 h)
  · exact Family.transfer (q:=t10_533) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_533 h)
  · exact Family.transfer (q:=t10_531) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_531 h)
  · exact Family.transfer (q:=t10_532) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_532 h)

theorem no9_214 (h : pending) : Family.reject 9 Registry.t9_214 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_214) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_214 h)
  · exact Family.transfer (q:=t10_448) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_448 h)
  · exact Family.transfer (q:=t10_570) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_570 h)
  · exact Family.transfer (q:=t10_642) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_642 h)
  · exact Family.transfer (q:=t10_501) ![0,4,9,5,6,7,8,1,2,3] (by decide +kernel) (no10_501 h)
  · exact Family.transfer (q:=t10_531) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_531 h)
  · exact Family.transfer (q:=t10_534) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_534 h)
  · exact Family.transfer (q:=t10_535) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_535 h)
  · exact Family.transfer (q:=t10_535) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_535 h)

theorem no9_215 (h : pending) : Family.reject 9 Registry.t9_215 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_215) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_215 h)
  · exact Family.transfer (q:=t10_449) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_449 h)
  · exact Family.transfer (q:=t10_571) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_571 h)
  · exact Family.transfer (q:=t10_643) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_643 h)
  · exact Family.transfer (q:=t10_513) ![0,4,9,5,6,7,8,1,2,3] (by decide +kernel) (no10_513 h)
  · exact Family.transfer (q:=t10_532) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_532 h)
  · exact Family.transfer (q:=t10_535) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_535 h)
  · exact Family.transfer (q:=t10_536) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_536 h)
  · exact Family.transfer (q:=t10_537) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_537 h)

end V13.BranchTen
