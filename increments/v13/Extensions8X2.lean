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

theorem not8_28 (h : pending) : reject t8_28 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_28) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_28 h)
  · exact transfer (q:=t9_123) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_123 h)
  · exact transfer (q:=t9_65) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_68) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (not9_68 h)
  · exact transfer (q:=t9_68) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_68 h)
  · exact transfer (q:=t9_68) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_68 h)
  · exact transfer (q:=t9_66) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_66 h)
  · exact transfer (q:=t9_67) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_67 h)

theorem not8_29 (h : pending) : reject t8_29 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_29) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_29 h)
  · exact transfer (q:=t9_124) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_124 h)
  · exact transfer (q:=t9_66) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_66 h)
  · exact transfer (q:=t9_74) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_74) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_69) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_69 h)
  · exact transfer (q:=t9_70) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_70 h)
  · exact transfer (q:=t9_70) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_70 h)

theorem not8_30 (h : pending) : reject t8_30 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_30) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_30 h)
  · exact transfer (q:=t9_125) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_125 h)
  · exact transfer (q:=t9_67) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_67 h)
  · exact transfer (q:=t9_75) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_75 h)
  · exact transfer (q:=t9_75) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_75 h)
  · exact transfer (q:=t9_70) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_70 h)
  · exact transfer (q:=t9_71) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_71 h)
  · exact transfer (q:=t9_72) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_72 h)

theorem not8_31 (h : pending) : reject t8_31 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_31) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_31 h)
  · exact transfer (q:=t9_126) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_126 h)
  · exact transfer (q:=t9_68) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_68 h)
  · exact transfer (q:=t9_87) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_87 h)
  · exact transfer (q:=t9_74) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_75) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_75 h)
  · exact transfer (q:=t9_74) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_75) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_75 h)

theorem not8_32 (h : pending) : reject t8_32 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_32) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_32 h)
  · exact transfer (q:=t9_127) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_127 h)
  · exact transfer (q:=t9_69) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_69 h)
  · exact transfer (q:=t9_88) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_88 h)
  · exact transfer (q:=t9_76) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_76 h)
  · exact transfer (q:=t9_77) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_77 h)
  · exact transfer (q:=t9_77) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_77 h)
  · exact transfer (q:=t9_77) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_77 h)

theorem not8_33 (h : pending) : reject t8_33 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_33) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_33 h)
  · exact transfer (q:=t9_128) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_128 h)
  · exact transfer (q:=t9_70) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_70 h)
  · exact transfer (q:=t9_89) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_89 h)
  · exact transfer (q:=t9_77) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_77 h)
  · exact transfer (q:=t9_80) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_80 h)
  · exact transfer (q:=t9_78) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_78 h)
  · exact transfer (q:=t9_79) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_79 h)

theorem not8_34 (h : pending) : reject t8_34 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_34) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_34 h)
  · exact transfer (q:=t9_129) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_129 h)
  · exact transfer (q:=t9_71) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_71 h)
  · exact transfer (q:=t9_90) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_90 h)
  · exact transfer (q:=t9_78) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_78 h)
  · exact transfer (q:=t9_81) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_81 h)
  · exact transfer (q:=t9_82) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_82 h)
  · exact transfer (q:=t9_82) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_82 h)

theorem not8_35 (h : pending) : reject t8_35 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_35) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_35 h)
  · exact transfer (q:=t9_130) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_130 h)
  · exact transfer (q:=t9_72) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_72 h)
  · exact transfer (q:=t9_91) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_91 h)
  · exact transfer (q:=t9_79) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_79 h)
  · exact transfer (q:=t9_82) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_82 h)
  · exact transfer (q:=t9_83) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_83 h)
  · exact transfer (q:=t9_84) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_84 h)

theorem not8_36 (h : pending) : reject t8_36 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_36) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_36 h)
  · exact transfer (q:=t9_131) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_131 h)
  · exact transfer (q:=t9_73) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_85) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_85 h)
  · exact transfer (q:=t9_86) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_86 h)
  · exact transfer (q:=t9_73) ![0,1,5,8,6,7,2,3,4] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_85) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_85 h)
  · exact transfer (q:=t9_86) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_86 h)

theorem not8_37 (h : pending) : reject t8_37 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_37) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_37 h)
  · exact transfer (q:=t9_132) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_132 h)
  · exact transfer (q:=t9_74) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_92) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_92 h)
  · exact transfer (q:=t9_93) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (not9_93 h)
  · exact transfer (q:=t9_88) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_88 h)
  · exact transfer (q:=t9_89) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_89 h)
  · exact transfer (q:=t9_89) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_89 h)

theorem not8_38 (h : pending) : reject t8_38 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_38) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_38 h)
  · exact transfer (q:=t9_133) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_133 h)
  · exact transfer (q:=t9_75) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_75 h)
  · exact transfer (q:=t9_93) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_93 h)
  · exact transfer (q:=t9_103) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_103 h)
  · exact transfer (q:=t9_89) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_89 h)
  · exact transfer (q:=t9_90) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_90 h)
  · exact transfer (q:=t9_91) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_91 h)

theorem not8_39 (h : pending) : reject t8_39 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_39) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_39 h)
  · exact transfer (q:=t9_134) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_134 h)
  · exact transfer (q:=t9_76) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_76 h)
  · exact transfer (q:=t9_94) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_94 h)
  · exact transfer (q:=t9_95) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_95 h)
  · exact transfer (q:=t9_95) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_95 h)
  · exact transfer (q:=t9_95) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_95 h)
  · exact transfer (q:=t9_95) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_95 h)

theorem not8_40 (h : pending) : reject t8_40 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_40) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_40 h)
  · exact transfer (q:=t9_135) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_135 h)
  · exact transfer (q:=t9_77) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_77 h)
  · exact transfer (q:=t9_95) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_95 h)
  · exact transfer (q:=t9_98) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_98 h)
  · exact transfer (q:=t9_98) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_98 h)
  · exact transfer (q:=t9_96) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_96 h)
  · exact transfer (q:=t9_97) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_97 h)

theorem not8_41 (h : pending) : reject t8_41 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_41) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_41 h)
  · exact transfer (q:=t9_136) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_136 h)
  · exact transfer (q:=t9_78) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_78 h)
  · exact transfer (q:=t9_96) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_96 h)
  · exact transfer (q:=t9_104) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_104 h)
  · exact transfer (q:=t9_99) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_99 h)
  · exact transfer (q:=t9_100) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_100 h)
  · exact transfer (q:=t9_100) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_100 h)

end V13.Registry
