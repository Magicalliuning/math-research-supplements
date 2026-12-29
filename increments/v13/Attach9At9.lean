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

theorem no9_243 (h : pending) : Family.reject 9 Registry.t9_243 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_243) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_480) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_480 h)
  · exact Family.transfer (q:=t10_596) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_596 h)
  · exact Family.transfer (q:=t10_644) ![0,1,6,7,8,2,3,9,4,5] (by decide +kernel) (no10_644 h)
  · exact Family.transfer (q:=t10_617) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_617 h)
  · exact Family.transfer (q:=t10_629) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_629 h)
  · exact Family.transfer (q:=t10_609) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_609 h)
  · exact Family.transfer (q:=t10_610) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_610 h)
  · exact Family.transfer (q:=t10_611) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_611 h)

theorem no9_244 (h : pending) : Family.reject 9 Registry.t9_244 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_244) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_481) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_481 h)
  · exact Family.transfer (q:=t10_597) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_597 h)
  · exact Family.transfer (q:=t10_649) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_649 h)
  · exact Family.transfer (q:=t10_618) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_618 h)
  · exact Family.transfer (q:=t10_619) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_619 h)
  · exact Family.transfer (q:=t10_613) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_613 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_614 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_614 h)

theorem no9_245 (h : pending) : Family.reject 9 Registry.t9_245 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_245) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_245 h)
  · exact Family.transfer (q:=t10_482) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_482 h)
  · exact Family.transfer (q:=t10_598) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_598 h)
  · exact Family.transfer (q:=t10_650) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_650 h)
  · exact Family.transfer (q:=t10_619) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_619 h)
  · exact Family.transfer (q:=t10_630) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_630 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_614 h)
  · exact Family.transfer (q:=t10_615) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_615 h)
  · exact Family.transfer (q:=t10_616) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_616 h)

theorem no9_246 (h : pending) : Family.reject 9 Registry.t9_246 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_246) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_246 h)
  · exact Family.transfer (q:=t10_483) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_483 h)
  · exact Family.transfer (q:=t10_599) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_599 h)
  · exact Family.transfer (q:=t10_651) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_651 h)
  · exact Family.transfer (q:=t10_620) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_620 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_621 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_621 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_621 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_621 h)

theorem no9_247 (h : pending) : Family.reject 9 Registry.t9_247 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_247) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_247 h)
  · exact Family.transfer (q:=t10_484) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_484 h)
  · exact Family.transfer (q:=t10_600) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_600 h)
  · exact Family.transfer (q:=t10_652) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_652 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_621 h)
  · exact Family.transfer (q:=t10_624) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_624 h)
  · exact Family.transfer (q:=t10_624) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_624 h)
  · exact Family.transfer (q:=t10_622) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_622 h)
  · exact Family.transfer (q:=t10_623) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_623 h)

theorem no9_248 (h : pending) : Family.reject 9 Registry.t9_248 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_248) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_248 h)
  · exact Family.transfer (q:=t10_485) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_485 h)
  · exact Family.transfer (q:=t10_601) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_601 h)
  · exact Family.transfer (q:=t10_653) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_653 h)
  · exact Family.transfer (q:=t10_622) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_622 h)
  · exact Family.transfer (q:=t10_631) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_631 h)
  · exact Family.transfer (q:=t10_625) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_625 h)
  · exact Family.transfer (q:=t10_626) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_626 h)
  · exact Family.transfer (q:=t10_626) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_626 h)

theorem no9_249 (h : pending) : Family.reject 9 Registry.t9_249 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_249) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_249 h)
  · exact Family.transfer (q:=t10_486) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_486 h)
  · exact Family.transfer (q:=t10_602) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_602 h)
  · exact Family.transfer (q:=t10_654) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_654 h)
  · exact Family.transfer (q:=t10_623) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_623 h)
  · exact Family.transfer (q:=t10_632) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_632 h)
  · exact Family.transfer (q:=t10_626) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_626 h)
  · exact Family.transfer (q:=t10_627) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_627 h)
  · exact Family.transfer (q:=t10_628) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_628 h)

theorem no9_250 (h : pending) : Family.reject 9 Registry.t9_250 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_250) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_250 h)
  · exact Family.transfer (q:=t10_487) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_487 h)
  · exact Family.transfer (q:=t10_603) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_603 h)
  · exact Family.transfer (q:=t10_655) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_655 h)
  · exact Family.transfer (q:=t10_624) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_624 h)
  · exact Family.transfer (q:=t10_631) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_631 h)
  · exact Family.transfer (q:=t10_632) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_632 h)
  · exact Family.transfer (q:=t10_631) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_631 h)
  · exact Family.transfer (q:=t10_632) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_632 h)

theorem no9_251 (h : pending) : Family.reject 9 Registry.t9_251 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_251) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_251 h)
  · exact Family.transfer (q:=t10_488) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_488 h)
  · exact Family.transfer (q:=t10_604) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_604 h)
  · exact Family.transfer (q:=t10_656) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_656 h)
  · exact Family.transfer (q:=t10_625) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_625 h)
  · exact Family.transfer (q:=t10_633) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_633 h)
  · exact Family.transfer (q:=t10_634) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_634 h)
  · exact Family.transfer (q:=t10_634) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_634 h)
  · exact Family.transfer (q:=t10_634) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_634 h)

theorem no9_252 (h : pending) : Family.reject 9 Registry.t9_252 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_252) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_252 h)
  · exact Family.transfer (q:=t10_489) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_489 h)
  · exact Family.transfer (q:=t10_605) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_605 h)
  · exact Family.transfer (q:=t10_657) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_657 h)
  · exact Family.transfer (q:=t10_626) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_626 h)
  · exact Family.transfer (q:=t10_634) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_634 h)
  · exact Family.transfer (q:=t10_637) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_637 h)
  · exact Family.transfer (q:=t10_635) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_635 h)
  · exact Family.transfer (q:=t10_636) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_636 h)

theorem no9_253 (h : pending) : Family.reject 9 Registry.t9_253 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_253) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_253 h)
  · exact Family.transfer (q:=t10_490) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_490 h)
  · exact Family.transfer (q:=t10_606) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_606 h)
  · exact Family.transfer (q:=t10_658) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_658 h)
  · exact Family.transfer (q:=t10_627) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_627 h)
  · exact Family.transfer (q:=t10_635) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_635 h)
  · exact Family.transfer (q:=t10_638) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_638 h)
  · exact Family.transfer (q:=t10_639) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_639 h)
  · exact Family.transfer (q:=t10_639) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_639 h)

theorem no9_254 (h : pending) : Family.reject 9 Registry.t9_254 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_254) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_254 h)
  · exact Family.transfer (q:=t10_491) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_491 h)
  · exact Family.transfer (q:=t10_607) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_607 h)
  · exact Family.transfer (q:=t10_659) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_659 h)
  · exact Family.transfer (q:=t10_628) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_628 h)
  · exact Family.transfer (q:=t10_636) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_636 h)
  · exact Family.transfer (q:=t10_639) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_639 h)
  · exact Family.transfer (q:=t10_640) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_640 h)
  · exact Family.transfer (q:=t10_641) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_641 h)

theorem no9_255 (h : pending) : Family.reject 9 Registry.t9_255 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_255) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_255 h)
  · exact Family.transfer (q:=t10_493) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_493 h)
  · exact Family.transfer (q:=t10_608) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_608 h)
  · exact Family.transfer (q:=t10_642) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_642 h)
  · exact Family.transfer (q:=t10_643) ![0,5,6,7,8,1,2,3,4,9] (by decide +kernel) (no10_643 h)
  · exact Family.transfer (q:=t10_493) ![0,5,9,6,7,8,1,2,3,4] (by decide +kernel) (no10_493 h)
  · exact Family.transfer (q:=t10_608) ![0,5,6,9,7,8,1,2,3,4] (by decide +kernel) (no10_608 h)
  · exact Family.transfer (q:=t10_642) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_642 h)
  · exact Family.transfer (q:=t10_643) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_643 h)

theorem no9_256 (h : pending) : Family.reject 9 Registry.t9_256 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_256) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_256 h)
  · exact Family.transfer (q:=t10_494) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_494 h)
  · exact Family.transfer (q:=t10_610) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_610 h)
  · exact Family.transfer (q:=t10_660) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_660 h)
  · exact Family.transfer (q:=t10_661) ![0,1,5,6,7,8,2,3,4,9] (by decide +kernel) (no10_661 h)
  · exact Family.transfer (q:=t10_617) ![0,1,5,9,6,7,8,2,3,4] (by decide +kernel) (no10_617 h)
  · exact Family.transfer (q:=t10_645) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_645 h)
  · exact Family.transfer (q:=t10_646) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_646 h)
  · exact Family.transfer (q:=t10_646) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_646 h)

theorem no9_257 (h : pending) : Family.reject 9 Registry.t9_257 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_257) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_257 h)
  · exact Family.transfer (q:=t10_495) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_495 h)
  · exact Family.transfer (q:=t10_611) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_611 h)
  · exact Family.transfer (q:=t10_661) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_661 h)
  · exact Family.transfer (q:=t10_688) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_688 h)
  · exact Family.transfer (q:=t10_629) ![0,1,5,9,6,7,8,2,3,4] (by decide +kernel) (no10_629 h)
  · exact Family.transfer (q:=t10_646) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_646 h)
  · exact Family.transfer (q:=t10_647) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_647 h)
  · exact Family.transfer (q:=t10_648) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_648 h)

theorem no9_258 (h : pending) : Family.reject 9 Registry.t9_258 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_258) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_258 h)
  · exact Family.transfer (q:=t10_496) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_496 h)
  · exact Family.transfer (q:=t10_612) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_612 h)
  · exact Family.transfer (q:=t10_649) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_649 h)
  · exact Family.transfer (q:=t10_650) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_650 h)
  · exact Family.transfer (q:=t10_649) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_649 h)
  · exact Family.transfer (q:=t10_650) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_650 h)
  · exact Family.transfer (q:=t10_649) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_649 h)
  · exact Family.transfer (q:=t10_650) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_650 h)

theorem no9_259 (h : pending) : Family.reject 9 Registry.t9_259 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_259) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_259 h)
  · exact Family.transfer (q:=t10_497) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_497 h)
  · exact Family.transfer (q:=t10_613) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_613 h)
  · exact Family.transfer (q:=t10_662) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_662 h)
  · exact Family.transfer (q:=t10_666) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_666 h)
  · exact Family.transfer (q:=t10_651) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_651 h)
  · exact Family.transfer (q:=t10_652) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_652 h)
  · exact Family.transfer (q:=t10_652) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_652 h)
  · exact Family.transfer (q:=t10_652) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_652 h)

theorem no9_260 (h : pending) : Family.reject 9 Registry.t9_260 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_260) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_260 h)
  · exact Family.transfer (q:=t10_498) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_498 h)
  · exact Family.transfer (q:=t10_614) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_614 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_663 h)
  · exact Family.transfer (q:=t10_676) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_676 h)
  · exact Family.transfer (q:=t10_652) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_652 h)
  · exact Family.transfer (q:=t10_655) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_655 h)
  · exact Family.transfer (q:=t10_653) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_653 h)
  · exact Family.transfer (q:=t10_654) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_654 h)

theorem no9_261 (h : pending) : Family.reject 9 Registry.t9_261 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_261) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_261 h)
  · exact Family.transfer (q:=t10_499) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_499 h)
  · exact Family.transfer (q:=t10_615) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_615 h)
  · exact Family.transfer (q:=t10_664) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_664 h)
  · exact Family.transfer (q:=t10_689) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_689 h)
  · exact Family.transfer (q:=t10_653) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_653 h)
  · exact Family.transfer (q:=t10_656) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_656 h)
  · exact Family.transfer (q:=t10_657) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_657 h)
  · exact Family.transfer (q:=t10_657) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_657 h)

theorem no9_262 (h : pending) : Family.reject 9 Registry.t9_262 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_262) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_262 h)
  · exact Family.transfer (q:=t10_500) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_500 h)
  · exact Family.transfer (q:=t10_616) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_616 h)
  · exact Family.transfer (q:=t10_665) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_665 h)
  · exact Family.transfer (q:=t10_690) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_690 h)
  · exact Family.transfer (q:=t10_654) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_654 h)
  · exact Family.transfer (q:=t10_657) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_657 h)
  · exact Family.transfer (q:=t10_658) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_658 h)
  · exact Family.transfer (q:=t10_659) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_659 h)

theorem no9_263 (h : pending) : Family.reject 9 Registry.t9_263 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_263) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_263 h)
  · exact Family.transfer (q:=t10_502) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_502 h)
  · exact Family.transfer (q:=t10_618) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_618 h)
  · exact Family.transfer (q:=t10_662) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_662 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,6,7,8,3,5,4,9] (by decide +kernel) (no10_663 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_663 h)
  · exact Family.transfer (q:=t10_662) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_662 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_663 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_663 h)

theorem no9_264 (h : pending) : Family.reject 9 Registry.t9_264 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_264) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_264 h)
  · exact Family.transfer (q:=t10_503) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_503 h)
  · exact Family.transfer (q:=t10_619) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_619 h)
  · exact Family.transfer (q:=t10_666) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_666 h)
  · exact Family.transfer (q:=t10_676) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_676 h)
  · exact Family.transfer (q:=t10_676) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_676 h)
  · exact Family.transfer (q:=t10_663) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_663 h)
  · exact Family.transfer (q:=t10_664) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_664 h)
  · exact Family.transfer (q:=t10_665) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_665 h)

theorem no9_265 (h : pending) : Family.reject 9 Registry.t9_265 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_265) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_265 h)
  · exact Family.transfer (q:=t10_504) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_504 h)
  · exact Family.transfer (q:=t10_620) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_620 h)
  · exact Family.transfer (q:=t10_667) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_667 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_668 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_668 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_668 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_668 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_668 h)

theorem no9_266 (h : pending) : Family.reject 9 Registry.t9_266 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_266) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_266 h)
  · exact Family.transfer (q:=t10_505) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_505 h)
  · exact Family.transfer (q:=t10_621) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_621 h)
  · exact Family.transfer (q:=t10_668) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_668 h)
  · exact Family.transfer (q:=t10_671) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_671 h)
  · exact Family.transfer (q:=t10_671) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_671 h)
  · exact Family.transfer (q:=t10_671) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_671 h)
  · exact Family.transfer (q:=t10_669) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_669 h)
  · exact Family.transfer (q:=t10_670) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_670 h)

theorem no9_267 (h : pending) : Family.reject 9 Registry.t9_267 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_267) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_267 h)
  · exact Family.transfer (q:=t10_506) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_506 h)
  · exact Family.transfer (q:=t10_622) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_622 h)
  · exact Family.transfer (q:=t10_669) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_669 h)
  · exact Family.transfer (q:=t10_677) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_677 h)
  · exact Family.transfer (q:=t10_677) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_677 h)
  · exact Family.transfer (q:=t10_672) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_672 h)
  · exact Family.transfer (q:=t10_673) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_673 h)
  · exact Family.transfer (q:=t10_673) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_673 h)

theorem no9_268 (h : pending) : Family.reject 9 Registry.t9_268 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_268) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_268 h)
  · exact Family.transfer (q:=t10_507) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_507 h)
  · exact Family.transfer (q:=t10_623) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_623 h)
  · exact Family.transfer (q:=t10_670) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_670 h)
  · exact Family.transfer (q:=t10_678) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_678 h)
  · exact Family.transfer (q:=t10_678) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_678 h)
  · exact Family.transfer (q:=t10_673) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_673 h)
  · exact Family.transfer (q:=t10_674) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_674 h)
  · exact Family.transfer (q:=t10_675) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_675 h)

theorem no9_269 (h : pending) : Family.reject 9 Registry.t9_269 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_269) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_269 h)
  · exact Family.transfer (q:=t10_508) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_508 h)
  · exact Family.transfer (q:=t10_624) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_624 h)
  · exact Family.transfer (q:=t10_671) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_671 h)
  · exact Family.transfer (q:=t10_691) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_691 h)
  · exact Family.transfer (q:=t10_677) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_677 h)
  · exact Family.transfer (q:=t10_678) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_678 h)
  · exact Family.transfer (q:=t10_677) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_677 h)
  · exact Family.transfer (q:=t10_678) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_678 h)

end V13.BranchTen
