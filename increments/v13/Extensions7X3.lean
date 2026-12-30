import Extensions8X0
import Extensions8X1
import Extensions8X2
import Extensions8X3
import Extensions8X4
import Extensions8X5
import Extensions8X6
import Extensions8X7
import Extensions8X8

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not7_42 (h : pending) : reject t7_42 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_42) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_42 h)
  · exact transfer (q:=t8_79) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_79 h)
  · exact transfer (q:=t8_97) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_97 h)
  · exact transfer (q:=t8_105) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_105 h)
  · exact transfer (q:=t8_100) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_100 h)
  · exact transfer (q:=t8_101) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_101 h)
  · exact transfer (q:=t8_102) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_102 h)

theorem not7_43 (h : pending) : reject t7_43 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_43) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_43 h)
  · exact transfer (q:=t8_80) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_80 h)
  · exact transfer (q:=t8_98) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_98 h)
  · exact transfer (q:=t8_104) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_104 h)
  · exact transfer (q:=t8_105) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_105 h)
  · exact transfer (q:=t8_104) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_104 h)
  · exact transfer (q:=t8_105) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_105 h)

theorem not7_44 (h : pending) : reject t7_44 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_44) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_44 h)
  · exact transfer (q:=t8_81) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_81 h)
  · exact transfer (q:=t8_99) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_99 h)
  · exact transfer (q:=t8_106) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_106 h)
  · exact transfer (q:=t8_107) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_107 h)
  · exact transfer (q:=t8_107) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_107 h)
  · exact transfer (q:=t8_107) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_107 h)

theorem not7_45 (h : pending) : reject t7_45 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_45) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_45 h)
  · exact transfer (q:=t8_82) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_82 h)
  · exact transfer (q:=t8_100) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_100 h)
  · exact transfer (q:=t8_107) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_107 h)
  · exact transfer (q:=t8_110) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_110 h)
  · exact transfer (q:=t8_108) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_108 h)
  · exact transfer (q:=t8_109) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_109 h)

theorem not7_46 (h : pending) : reject t7_46 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_46) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_46 h)
  · exact transfer (q:=t8_83) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_83 h)
  · exact transfer (q:=t8_101) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_101 h)
  · exact transfer (q:=t8_108) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_108 h)
  · exact transfer (q:=t8_111) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_111 h)
  · exact transfer (q:=t8_112) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_112 h)
  · exact transfer (q:=t8_112) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_112 h)

theorem not7_47 (h : pending) : reject t7_47 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_47) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_47 h)
  · exact transfer (q:=t8_84) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_84 h)
  · exact transfer (q:=t8_102) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_102 h)
  · exact transfer (q:=t8_109) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_109 h)
  · exact transfer (q:=t8_112) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_112 h)
  · exact transfer (q:=t8_113) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_113 h)
  · exact transfer (q:=t8_114) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_114 h)

end V13.Registry
