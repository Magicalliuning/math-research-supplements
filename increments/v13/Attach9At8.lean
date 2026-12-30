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

theorem no9_216 (h : pending) : Family.reject 9 Registry.t9_216 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_216) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_216 h)
  · exact Family.transfer (q:=t10_451) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_451 h)
  · exact Family.transfer (q:=t10_545) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_545 h)
  · exact Family.transfer (q:=t10_546) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_546 h)
  · exact Family.transfer (q:=t10_545) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_545 h)
  · exact Family.transfer (q:=t10_546) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_546 h)
  · exact Family.transfer (q:=t10_541) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_541 h)
  · exact Family.transfer (q:=t10_542) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_542 h)
  · exact Family.transfer (q:=t10_542) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_542 h)

theorem no9_217 (h : pending) : Family.reject 9 Registry.t9_217 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_217) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_217 h)
  · exact Family.transfer (q:=t10_452) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_452 h)
  · exact Family.transfer (q:=t10_546) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_546 h)
  · exact Family.transfer (q:=t10_556) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_556 h)
  · exact Family.transfer (q:=t10_546) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_546 h)
  · exact Family.transfer (q:=t10_556) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_556 h)
  · exact Family.transfer (q:=t10_542) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_542 h)
  · exact Family.transfer (q:=t10_543) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_543 h)
  · exact Family.transfer (q:=t10_544) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_544 h)

theorem no9_218 (h : pending) : Family.reject 9 Registry.t9_218 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_218) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_218 h)
  · exact Family.transfer (q:=t10_453) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_453 h)
  · exact Family.transfer (q:=t10_572) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_572 h)
  · exact Family.transfer (q:=t10_586) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_586 h)
  · exact Family.transfer (q:=t10_547) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_547 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_548 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_548 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_548 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_548 h)

theorem no9_219 (h : pending) : Family.reject 9 Registry.t9_219 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_219) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_219 h)
  · exact Family.transfer (q:=t10_454) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_454 h)
  · exact Family.transfer (q:=t10_573) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_573 h)
  · exact Family.transfer (q:=t10_596) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_596 h)
  · exact Family.transfer (q:=t10_548) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_548 h)
  · exact Family.transfer (q:=t10_551) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_551 h)
  · exact Family.transfer (q:=t10_551) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_551 h)
  · exact Family.transfer (q:=t10_549) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_549 h)
  · exact Family.transfer (q:=t10_550) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_550 h)

theorem no9_220 (h : pending) : Family.reject 9 Registry.t9_220 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_220) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_220 h)
  · exact Family.transfer (q:=t10_455) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_455 h)
  · exact Family.transfer (q:=t10_574) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_574 h)
  · exact Family.transfer (q:=t10_617) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_617 h)
  · exact Family.transfer (q:=t10_549) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_549 h)
  · exact Family.transfer (q:=t10_557) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_557 h)
  · exact Family.transfer (q:=t10_552) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_552 h)
  · exact Family.transfer (q:=t10_553) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_553 h)
  · exact Family.transfer (q:=t10_553) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_553 h)

theorem no9_221 (h : pending) : Family.reject 9 Registry.t9_221 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_221) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_221 h)
  · exact Family.transfer (q:=t10_456) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_456 h)
  · exact Family.transfer (q:=t10_575) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_575 h)
  · exact Family.transfer (q:=t10_629) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_629 h)
  · exact Family.transfer (q:=t10_550) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_550 h)
  · exact Family.transfer (q:=t10_558) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_558 h)
  · exact Family.transfer (q:=t10_553) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_553 h)
  · exact Family.transfer (q:=t10_554) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_554 h)
  · exact Family.transfer (q:=t10_555) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_555 h)

theorem no9_222 (h : pending) : Family.reject 9 Registry.t9_222 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_222) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_222 h)
  · exact Family.transfer (q:=t10_457) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_457 h)
  · exact Family.transfer (q:=t10_576) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_576 h)
  · exact Family.transfer (q:=t10_644) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_644 h)
  · exact Family.transfer (q:=t10_551) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_551 h)
  · exact Family.transfer (q:=t10_557) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_557 h)
  · exact Family.transfer (q:=t10_558) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_558 h)
  · exact Family.transfer (q:=t10_557) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_557 h)
  · exact Family.transfer (q:=t10_558) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_558 h)

theorem no9_223 (h : pending) : Family.reject 9 Registry.t9_223 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_223) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_223 h)
  · exact Family.transfer (q:=t10_458) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_458 h)
  · exact Family.transfer (q:=t10_577) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_577 h)
  · exact Family.transfer (q:=t10_645) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_645 h)
  · exact Family.transfer (q:=t10_552) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_552 h)
  · exact Family.transfer (q:=t10_559) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_559 h)
  · exact Family.transfer (q:=t10_560) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_560 h)
  · exact Family.transfer (q:=t10_560) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_560 h)
  · exact Family.transfer (q:=t10_560) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_560 h)

theorem no9_224 (h : pending) : Family.reject 9 Registry.t9_224 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_224) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_224 h)
  · exact Family.transfer (q:=t10_459) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_459 h)
  · exact Family.transfer (q:=t10_578) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_578 h)
  · exact Family.transfer (q:=t10_646) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_646 h)
  · exact Family.transfer (q:=t10_553) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_553 h)
  · exact Family.transfer (q:=t10_560) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_560 h)
  · exact Family.transfer (q:=t10_563) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_563 h)
  · exact Family.transfer (q:=t10_561) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_561 h)
  · exact Family.transfer (q:=t10_562) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_562 h)

theorem no9_225 (h : pending) : Family.reject 9 Registry.t9_225 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_225) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_225 h)
  · exact Family.transfer (q:=t10_460) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_460 h)
  · exact Family.transfer (q:=t10_579) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_579 h)
  · exact Family.transfer (q:=t10_647) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_647 h)
  · exact Family.transfer (q:=t10_554) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_554 h)
  · exact Family.transfer (q:=t10_561) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_561 h)
  · exact Family.transfer (q:=t10_564) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_564 h)
  · exact Family.transfer (q:=t10_565) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_565 h)
  · exact Family.transfer (q:=t10_565) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_565 h)

theorem no9_226 (h : pending) : Family.reject 9 Registry.t9_226 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_226) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_226 h)
  · exact Family.transfer (q:=t10_461) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_461 h)
  · exact Family.transfer (q:=t10_580) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_580 h)
  · exact Family.transfer (q:=t10_648) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_648 h)
  · exact Family.transfer (q:=t10_555) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_555 h)
  · exact Family.transfer (q:=t10_562) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_562 h)
  · exact Family.transfer (q:=t10_565) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_565 h)
  · exact Family.transfer (q:=t10_566) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_566 h)
  · exact Family.transfer (q:=t10_567) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_567 h)

theorem no9_227 (h : pending) : Family.reject 9 Registry.t9_227 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_227) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_227 h)
  · exact Family.transfer (q:=t10_462) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_462 h)
  · exact Family.transfer (q:=t10_568) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_568 h)
  · exact Family.transfer (q:=t10_569) ![0,5,6,7,8,1,2,4,3,9] (by decide +kernel) (no10_569 h)
  · exact Family.transfer (q:=t10_569) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_569 h)
  · exact Family.transfer (q:=t10_462) ![0,5,9,6,7,8,1,2,3,4] (by decide +kernel) (no10_462 h)
  · exact Family.transfer (q:=t10_568) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_568 h)
  · exact Family.transfer (q:=t10_569) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_569 h)
  · exact Family.transfer (q:=t10_569) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_569 h)

theorem no9_228 (h : pending) : Family.reject 9 Registry.t9_228 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_228) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_228 h)
  · exact Family.transfer (q:=t10_463) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_463 h)
  · exact Family.transfer (q:=t10_581) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_581 h)
  · exact Family.transfer (q:=t10_608) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_608 h)
  · exact Family.transfer (q:=t10_608) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_608 h)
  · exact Family.transfer (q:=t10_492) ![0,5,9,6,7,8,1,2,3,4] (by decide +kernel) (no10_492 h)
  · exact Family.transfer (q:=t10_569) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_569 h)
  · exact Family.transfer (q:=t10_570) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_570 h)
  · exact Family.transfer (q:=t10_571) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_571 h)

theorem no9_229 (h : pending) : Family.reject 9 Registry.t9_229 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_229) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_229 h)
  · exact Family.transfer (q:=t10_464) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_464 h)
  · exact Family.transfer (q:=t10_582) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_582 h)
  · exact Family.transfer (q:=t10_583) ![0,1,5,6,7,8,2,4,3,9] (by decide +kernel) (no10_583 h)
  · exact Family.transfer (q:=t10_583) ![0,1,5,6,7,8,2,3,4,9] (by decide +kernel) (no10_583 h)
  · exact Family.transfer (q:=t10_572) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_572 h)
  · exact Family.transfer (q:=t10_573) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_573 h)
  · exact Family.transfer (q:=t10_573) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_573 h)
  · exact Family.transfer (q:=t10_573) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_573 h)

theorem no9_230 (h : pending) : Family.reject 9 Registry.t9_230 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_230) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_465) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_465 h)
  · exact Family.transfer (q:=t10_583) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_583 h)
  · exact Family.transfer (q:=t10_609) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_609 h)
  · exact Family.transfer (q:=t10_609) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_609 h)
  · exact Family.transfer (q:=t10_573) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_573 h)
  · exact Family.transfer (q:=t10_576) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_576 h)
  · exact Family.transfer (q:=t10_574) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_574 h)
  · exact Family.transfer (q:=t10_575) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_575 h)

theorem no9_231 (h : pending) : Family.reject 9 Registry.t9_231 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_231) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_231 h)
  · exact Family.transfer (q:=t10_466) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_466 h)
  · exact Family.transfer (q:=t10_584) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_584 h)
  · exact Family.transfer (q:=t10_610) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_610 h)
  · exact Family.transfer (q:=t10_610) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_610 h)
  · exact Family.transfer (q:=t10_574) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_574 h)
  · exact Family.transfer (q:=t10_577) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_577 h)
  · exact Family.transfer (q:=t10_578) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_578 h)
  · exact Family.transfer (q:=t10_578) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_578 h)

theorem no9_232 (h : pending) : Family.reject 9 Registry.t9_232 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_232) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_232 h)
  · exact Family.transfer (q:=t10_467) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_467 h)
  · exact Family.transfer (q:=t10_585) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_585 h)
  · exact Family.transfer (q:=t10_611) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_611 h)
  · exact Family.transfer (q:=t10_611) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_611 h)
  · exact Family.transfer (q:=t10_575) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_575 h)
  · exact Family.transfer (q:=t10_578) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_578 h)
  · exact Family.transfer (q:=t10_579) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_579 h)
  · exact Family.transfer (q:=t10_580) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_580 h)

theorem no9_233 (h : pending) : Family.reject 9 Registry.t9_233 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_233) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_233 h)
  · exact Family.transfer (q:=t10_469) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_469 h)
  · exact Family.transfer (q:=t10_586) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_586 h)
  · exact Family.transfer (q:=t10_596) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_596 h)
  · exact Family.transfer (q:=t10_596) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_596 h)
  · exact Family.transfer (q:=t10_596) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_596 h)
  · exact Family.transfer (q:=t10_583) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_583 h)
  · exact Family.transfer (q:=t10_584) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_584 h)
  · exact Family.transfer (q:=t10_585) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_585 h)

theorem no9_234 (h : pending) : Family.reject 9 Registry.t9_234 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_234) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_234 h)
  · exact Family.transfer (q:=t10_470) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_470 h)
  · exact Family.transfer (q:=t10_587) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_587 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,4,5,6,7,8,3,9] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_588 h)

theorem no9_235 (h : pending) : Family.reject 9 Registry.t9_235 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_235) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_471) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_471 h)
  · exact Family.transfer (q:=t10_588) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_588 h)
  · exact Family.transfer (q:=t10_591) ![0,1,2,4,5,6,3,9,7,8] (by decide +kernel) (no10_591 h)
  · exact Family.transfer (q:=t10_591) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_591 h)
  · exact Family.transfer (q:=t10_591) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_591 h)
  · exact Family.transfer (q:=t10_591) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_591 h)
  · exact Family.transfer (q:=t10_589) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_589 h)
  · exact Family.transfer (q:=t10_590) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_590 h)

theorem no9_236 (h : pending) : Family.reject 9 Registry.t9_236 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_236) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_236 h)
  · exact Family.transfer (q:=t10_472) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_472 h)
  · exact Family.transfer (q:=t10_589) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_589 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_592) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_592 h)
  · exact Family.transfer (q:=t10_593) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_593 h)
  · exact Family.transfer (q:=t10_593) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_593 h)

theorem no9_237 (h : pending) : Family.reject 9 Registry.t9_237 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_237) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_237 h)
  · exact Family.transfer (q:=t10_473) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_473 h)
  · exact Family.transfer (q:=t10_590) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_590 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_598 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_598 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_598 h)
  · exact Family.transfer (q:=t10_593) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_593 h)
  · exact Family.transfer (q:=t10_594) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_594 h)
  · exact Family.transfer (q:=t10_595) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_595 h)

theorem no9_238 (h : pending) : Family.reject 9 Registry.t9_238 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_238) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_238 h)
  · exact Family.transfer (q:=t10_474) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_474 h)
  · exact Family.transfer (q:=t10_591) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_591 h)
  · exact Family.transfer (q:=t10_612) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_612 h)
  · exact Family.transfer (q:=t10_612) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_612 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_598 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_598 h)

theorem no9_239 (h : pending) : Family.reject 9 Registry.t9_239 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_239) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_239 h)
  · exact Family.transfer (q:=t10_475) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_475 h)
  · exact Family.transfer (q:=t10_592) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_592 h)
  · exact Family.transfer (q:=t10_613) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_613 h)
  · exact Family.transfer (q:=t10_613) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_613 h)
  · exact Family.transfer (q:=t10_599) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_599 h)
  · exact Family.transfer (q:=t10_600) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_600 h)
  · exact Family.transfer (q:=t10_600) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_600 h)
  · exact Family.transfer (q:=t10_600) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_600 h)

theorem no9_240 (h : pending) : Family.reject 9 Registry.t9_240 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_240) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_240 h)
  · exact Family.transfer (q:=t10_476) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_476 h)
  · exact Family.transfer (q:=t10_593) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_593 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_614 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_614 h)
  · exact Family.transfer (q:=t10_600) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_600 h)
  · exact Family.transfer (q:=t10_603) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_603 h)
  · exact Family.transfer (q:=t10_601) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_601 h)
  · exact Family.transfer (q:=t10_602) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_602 h)

theorem no9_241 (h : pending) : Family.reject 9 Registry.t9_241 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_241) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_241 h)
  · exact Family.transfer (q:=t10_477) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_477 h)
  · exact Family.transfer (q:=t10_594) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_594 h)
  · exact Family.transfer (q:=t10_615) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_615 h)
  · exact Family.transfer (q:=t10_615) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_615 h)
  · exact Family.transfer (q:=t10_601) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_601 h)
  · exact Family.transfer (q:=t10_604) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_604 h)
  · exact Family.transfer (q:=t10_605) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_605 h)
  · exact Family.transfer (q:=t10_605) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_605 h)

theorem no9_242 (h : pending) : Family.reject 9 Registry.t9_242 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_242) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_242 h)
  · exact Family.transfer (q:=t10_478) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_478 h)
  · exact Family.transfer (q:=t10_595) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_595 h)
  · exact Family.transfer (q:=t10_616) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_616 h)
  · exact Family.transfer (q:=t10_616) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_616 h)
  · exact Family.transfer (q:=t10_602) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_602 h)
  · exact Family.transfer (q:=t10_605) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_605 h)
  · exact Family.transfer (q:=t10_606) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_606 h)
  · exact Family.transfer (q:=t10_607) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_607 h)

end V13.BranchTen
