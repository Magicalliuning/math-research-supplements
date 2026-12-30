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

theorem not8_42 (h : pending) : reject t8_42 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_42) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_42 h)
  · exact transfer (q:=t9_137) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_137 h)
  · exact transfer (q:=t9_79) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_79 h)
  · exact transfer (q:=t9_97) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_97 h)
  · exact transfer (q:=t9_105) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_105 h)
  · exact transfer (q:=t9_100) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_100 h)
  · exact transfer (q:=t9_101) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_101 h)
  · exact transfer (q:=t9_102) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_102 h)

theorem not8_43 (h : pending) : reject t8_43 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_43) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_43 h)
  · exact transfer (q:=t9_138) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_138 h)
  · exact transfer (q:=t9_80) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_80 h)
  · exact transfer (q:=t9_98) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_98 h)
  · exact transfer (q:=t9_104) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_104 h)
  · exact transfer (q:=t9_105) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_105 h)
  · exact transfer (q:=t9_104) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_104 h)
  · exact transfer (q:=t9_105) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_105 h)

theorem not8_44 (h : pending) : reject t8_44 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_44) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_44 h)
  · exact transfer (q:=t9_139) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_139 h)
  · exact transfer (q:=t9_81) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_81 h)
  · exact transfer (q:=t9_99) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_99 h)
  · exact transfer (q:=t9_106) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_106 h)
  · exact transfer (q:=t9_107) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_107 h)
  · exact transfer (q:=t9_107) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_107 h)
  · exact transfer (q:=t9_107) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_107 h)

theorem not8_45 (h : pending) : reject t8_45 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_45) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_45 h)
  · exact transfer (q:=t9_140) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_140 h)
  · exact transfer (q:=t9_82) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_82 h)
  · exact transfer (q:=t9_100) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_100 h)
  · exact transfer (q:=t9_107) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_107 h)
  · exact transfer (q:=t9_110) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_110 h)
  · exact transfer (q:=t9_108) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_108 h)
  · exact transfer (q:=t9_109) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_109 h)

theorem not8_46 (h : pending) : reject t8_46 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_46) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_46 h)
  · exact transfer (q:=t9_141) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_141 h)
  · exact transfer (q:=t9_83) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_83 h)
  · exact transfer (q:=t9_101) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_101 h)
  · exact transfer (q:=t9_108) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_108 h)
  · exact transfer (q:=t9_111) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_111 h)
  · exact transfer (q:=t9_112) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_112 h)
  · exact transfer (q:=t9_112) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_112 h)

theorem not8_47 (h : pending) : reject t8_47 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_47) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_47 h)
  · exact transfer (q:=t9_142) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_142 h)
  · exact transfer (q:=t9_84) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_84 h)
  · exact transfer (q:=t9_102) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_102 h)
  · exact transfer (q:=t9_109) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_109 h)
  · exact transfer (q:=t9_112) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_112 h)
  · exact transfer (q:=t9_113) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_113 h)
  · exact transfer (q:=t9_114) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_114 h)

theorem not8_48 (h : pending) : reject t8_48 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_48) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_120) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (not9_120 h)
  · exact transfer (q:=t9_121) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (not9_121 h)
  · exact transfer (q:=t9_120) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_120 h)
  · exact transfer (q:=t9_121) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (not9_121 h)
  · exact transfer (q:=t9_116) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_116 h)
  · exact transfer (q:=t9_117) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_117 h)
  · exact transfer (q:=t9_117) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_117 h)

theorem not8_49 (h : pending) : reject t8_49 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_49) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_49 h)
  · exact transfer (q:=t9_121) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (not9_121 h)
  · exact transfer (q:=t9_131) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (not9_131 h)
  · exact transfer (q:=t9_121) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_121 h)
  · exact transfer (q:=t9_131) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_131 h)
  · exact transfer (q:=t9_117) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_117 h)
  · exact transfer (q:=t9_118) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_118 h)
  · exact transfer (q:=t9_119) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_119 h)

theorem not8_50 (h : pending) : reject t8_50 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_50) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_50 h)
  · exact transfer (q:=t9_143) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_143 h)
  · exact transfer (q:=t9_156) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (not9_156 h)
  · exact transfer (q:=t9_122) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_122 h)
  · exact transfer (q:=t9_123) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_123 h)
  · exact transfer (q:=t9_123) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_123 h)
  · exact transfer (q:=t9_123) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_123 h)
  · exact transfer (q:=t9_123) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_123 h)

theorem not8_51 (h : pending) : reject t8_51 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_51) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_144) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_144 h)
  · exact transfer (q:=t9_166) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (not9_166 h)
  · exact transfer (q:=t9_123) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_123 h)
  · exact transfer (q:=t9_126) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_126 h)
  · exact transfer (q:=t9_126) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_126 h)
  · exact transfer (q:=t9_124) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_124 h)
  · exact transfer (q:=t9_125) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_125 h)

theorem not8_52 (h : pending) : reject t8_52 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_52) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_52 h)
  · exact transfer (q:=t9_145) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_145 h)
  · exact transfer (q:=t9_186) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (not9_186 h)
  · exact transfer (q:=t9_124) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_124 h)
  · exact transfer (q:=t9_132) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_132 h)
  · exact transfer (q:=t9_127) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_127 h)
  · exact transfer (q:=t9_128) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_128 h)
  · exact transfer (q:=t9_128) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_128 h)

theorem not8_53 (h : pending) : reject t8_53 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_53) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_53 h)
  · exact transfer (q:=t9_146) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_146 h)
  · exact transfer (q:=t9_198) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (not9_198 h)
  · exact transfer (q:=t9_125) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_125 h)
  · exact transfer (q:=t9_133) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_133 h)
  · exact transfer (q:=t9_128) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_128 h)
  · exact transfer (q:=t9_129) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_129 h)
  · exact transfer (q:=t9_130) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_130 h)

theorem not8_54 (h : pending) : reject t8_54 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_54) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_54 h)
  · exact transfer (q:=t9_147) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_147 h)
  · exact transfer (q:=t9_211) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_211 h)
  · exact transfer (q:=t9_126) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_126 h)
  · exact transfer (q:=t9_132) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_132 h)
  · exact transfer (q:=t9_133) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_133 h)
  · exact transfer (q:=t9_132) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_132 h)
  · exact transfer (q:=t9_133) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_133 h)

theorem not8_55 (h : pending) : reject t8_55 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_55) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_55 h)
  · exact transfer (q:=t9_148) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_148 h)
  · exact transfer (q:=t9_212) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_212 h)
  · exact transfer (q:=t9_127) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_127 h)
  · exact transfer (q:=t9_134) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_134 h)
  · exact transfer (q:=t9_135) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_135 h)
  · exact transfer (q:=t9_135) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_135 h)
  · exact transfer (q:=t9_135) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_135 h)

end V13.Registry
