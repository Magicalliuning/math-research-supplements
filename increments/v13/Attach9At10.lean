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

theorem no9_270 (h : pending) : Family.reject 9 Registry.t9_270 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_270) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_270 h)
  · exact Family.transfer (q:=t10_509) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_509 h)
  · exact Family.transfer (q:=t10_625) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_625 h)
  · exact Family.transfer (q:=t10_672) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_672 h)
  · exact Family.transfer (q:=t10_692) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_692 h)
  · exact Family.transfer (q:=t10_679) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_679 h)
  · exact Family.transfer (q:=t10_680) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_680 h)
  · exact Family.transfer (q:=t10_680) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_680 h)
  · exact Family.transfer (q:=t10_680) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_680 h)

theorem no9_271 (h : pending) : Family.reject 9 Registry.t9_271 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_271) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_271 h)
  · exact Family.transfer (q:=t10_510) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_510 h)
  · exact Family.transfer (q:=t10_626) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_626 h)
  · exact Family.transfer (q:=t10_673) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_673 h)
  · exact Family.transfer (q:=t10_693) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_693 h)
  · exact Family.transfer (q:=t10_680) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_680 h)
  · exact Family.transfer (q:=t10_683) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_683 h)
  · exact Family.transfer (q:=t10_681) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_681 h)
  · exact Family.transfer (q:=t10_682) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_682 h)

theorem no9_272 (h : pending) : Family.reject 9 Registry.t9_272 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_272) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_272 h)
  · exact Family.transfer (q:=t10_511) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_511 h)
  · exact Family.transfer (q:=t10_627) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_627 h)
  · exact Family.transfer (q:=t10_674) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_674 h)
  · exact Family.transfer (q:=t10_694) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_694 h)
  · exact Family.transfer (q:=t10_681) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_681 h)
  · exact Family.transfer (q:=t10_684) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_684 h)
  · exact Family.transfer (q:=t10_685) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_685 h)
  · exact Family.transfer (q:=t10_685) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_685 h)

theorem no9_273 (h : pending) : Family.reject 9 Registry.t9_273 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_273) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_273 h)
  · exact Family.transfer (q:=t10_512) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_512 h)
  · exact Family.transfer (q:=t10_628) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_628 h)
  · exact Family.transfer (q:=t10_675) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_675 h)
  · exact Family.transfer (q:=t10_695) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_695 h)
  · exact Family.transfer (q:=t10_682) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_682 h)
  · exact Family.transfer (q:=t10_685) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_685 h)
  · exact Family.transfer (q:=t10_686) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_686 h)
  · exact Family.transfer (q:=t10_687) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_687 h)

theorem no9_274 (h : pending) : Family.reject 9 Registry.t9_274 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_274) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_274 h)
  · exact Family.transfer (q:=t10_514) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_514 h)
  · exact Family.transfer (q:=t10_630) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_630 h)
  · exact Family.transfer (q:=t10_676) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_676 h)
  · exact Family.transfer (q:=t10_689) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_689 h)
  · exact Family.transfer (q:=t10_690) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_690 h)
  · exact Family.transfer (q:=t10_676) ![0,1,2,6,9,7,8,3,4,5] (by decide +kernel) (no10_676 h)
  · exact Family.transfer (q:=t10_689) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_689 h)
  · exact Family.transfer (q:=t10_690) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_690 h)

theorem no9_275 (h : pending) : Family.reject 9 Registry.t9_275 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_275) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_275 h)
  · exact Family.transfer (q:=t10_515) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_515 h)
  · exact Family.transfer (q:=t10_631) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_631 h)
  · exact Family.transfer (q:=t10_677) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_677 h)
  · exact Family.transfer (q:=t10_696) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_696 h)
  · exact Family.transfer (q:=t10_697) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_697 h)
  · exact Family.transfer (q:=t10_692) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_692 h)
  · exact Family.transfer (q:=t10_693) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_693 h)
  · exact Family.transfer (q:=t10_693) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_693 h)

theorem no9_276 (h : pending) : Family.reject 9 Registry.t9_276 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_276) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_276 h)
  · exact Family.transfer (q:=t10_516) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_516 h)
  · exact Family.transfer (q:=t10_632) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_632 h)
  · exact Family.transfer (q:=t10_678) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_678 h)
  · exact Family.transfer (q:=t10_697) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_697 h)
  · exact Family.transfer (q:=t10_707) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_707 h)
  · exact Family.transfer (q:=t10_693) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_693 h)
  · exact Family.transfer (q:=t10_694) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_694 h)
  · exact Family.transfer (q:=t10_695) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_695 h)

theorem no9_277 (h : pending) : Family.reject 9 Registry.t9_277 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_277) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_277 h)
  · exact Family.transfer (q:=t10_517) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_517 h)
  · exact Family.transfer (q:=t10_633) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_633 h)
  · exact Family.transfer (q:=t10_679) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_679 h)
  · exact Family.transfer (q:=t10_698) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_698 h)
  · exact Family.transfer (q:=t10_699) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_699 h)
  · exact Family.transfer (q:=t10_699) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_699 h)
  · exact Family.transfer (q:=t10_699) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_699 h)
  · exact Family.transfer (q:=t10_699) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_699 h)

theorem no9_278 (h : pending) : Family.reject 9 Registry.t9_278 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_278) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_278 h)
  · exact Family.transfer (q:=t10_518) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_518 h)
  · exact Family.transfer (q:=t10_634) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_634 h)
  · exact Family.transfer (q:=t10_680) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_680 h)
  · exact Family.transfer (q:=t10_699) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_699 h)
  · exact Family.transfer (q:=t10_702) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_702 h)
  · exact Family.transfer (q:=t10_702) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_702 h)
  · exact Family.transfer (q:=t10_700) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_700 h)
  · exact Family.transfer (q:=t10_701) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_701 h)

theorem no9_279 (h : pending) : Family.reject 9 Registry.t9_279 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_279) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_279 h)
  · exact Family.transfer (q:=t10_519) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_519 h)
  · exact Family.transfer (q:=t10_635) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_635 h)
  · exact Family.transfer (q:=t10_681) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_681 h)
  · exact Family.transfer (q:=t10_700) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_700 h)
  · exact Family.transfer (q:=t10_708) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_708 h)
  · exact Family.transfer (q:=t10_703) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_703 h)
  · exact Family.transfer (q:=t10_704) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_704 h)
  · exact Family.transfer (q:=t10_704) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_704 h)

theorem no9_280 (h : pending) : Family.reject 9 Registry.t9_280 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_280) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_280 h)
  · exact Family.transfer (q:=t10_520) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_520 h)
  · exact Family.transfer (q:=t10_636) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_636 h)
  · exact Family.transfer (q:=t10_682) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_682 h)
  · exact Family.transfer (q:=t10_701) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_701 h)
  · exact Family.transfer (q:=t10_709) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_709 h)
  · exact Family.transfer (q:=t10_704) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_704 h)
  · exact Family.transfer (q:=t10_705) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_705 h)
  · exact Family.transfer (q:=t10_706) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_706 h)

theorem no9_281 (h : pending) : Family.reject 9 Registry.t9_281 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_281) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_281 h)
  · exact Family.transfer (q:=t10_521) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_521 h)
  · exact Family.transfer (q:=t10_637) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_637 h)
  · exact Family.transfer (q:=t10_683) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_683 h)
  · exact Family.transfer (q:=t10_702) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_702 h)
  · exact Family.transfer (q:=t10_708) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_708 h)
  · exact Family.transfer (q:=t10_709) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_709 h)
  · exact Family.transfer (q:=t10_708) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_708 h)
  · exact Family.transfer (q:=t10_709) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_709 h)

theorem no9_282 (h : pending) : Family.reject 9 Registry.t9_282 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_282) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_282 h)
  · exact Family.transfer (q:=t10_522) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_522 h)
  · exact Family.transfer (q:=t10_638) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_638 h)
  · exact Family.transfer (q:=t10_684) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_684 h)
  · exact Family.transfer (q:=t10_703) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_703 h)
  · exact Family.transfer (q:=t10_710) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_710 h)
  · exact Family.transfer (q:=t10_711) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_711 h)
  · exact Family.transfer (q:=t10_711) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_711 h)
  · exact Family.transfer (q:=t10_711) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_711 h)

theorem no9_283 (h : pending) : Family.reject 9 Registry.t9_283 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_283) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_283 h)
  · exact Family.transfer (q:=t10_523) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_523 h)
  · exact Family.transfer (q:=t10_639) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_639 h)
  · exact Family.transfer (q:=t10_685) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_685 h)
  · exact Family.transfer (q:=t10_704) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_704 h)
  · exact Family.transfer (q:=t10_711) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_711 h)
  · exact Family.transfer (q:=t10_714) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_714 h)
  · exact Family.transfer (q:=t10_712) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_712 h)
  · exact Family.transfer (q:=t10_713) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_713 h)

theorem no9_284 (h : pending) : Family.reject 9 Registry.t9_284 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_284) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_284 h)
  · exact Family.transfer (q:=t10_524) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_524 h)
  · exact Family.transfer (q:=t10_640) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_640 h)
  · exact Family.transfer (q:=t10_686) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_686 h)
  · exact Family.transfer (q:=t10_705) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_705 h)
  · exact Family.transfer (q:=t10_712) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_712 h)
  · exact Family.transfer (q:=t10_715) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_715 h)
  · exact Family.transfer (q:=t10_716) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_716 h)
  · exact Family.transfer (q:=t10_716) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_716 h)

theorem no9_285 (h : pending) : Family.reject 9 Registry.t9_285 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_285) ![0,9,1,2,3,4,5,6,7,8] (by decide +kernel) (no10_285 h)
  · exact Family.transfer (q:=t10_525) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_525 h)
  · exact Family.transfer (q:=t10_641) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_641 h)
  · exact Family.transfer (q:=t10_687) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_687 h)
  · exact Family.transfer (q:=t10_706) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_706 h)
  · exact Family.transfer (q:=t10_713) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_713 h)
  · exact Family.transfer (q:=t10_716) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_716 h)
  · exact Family.transfer (q:=t10_717) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_717 h)
  · exact Family.transfer (q:=t10_718) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_718 h)

end V13.BranchTen
