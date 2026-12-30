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

theorem no9_27 (h : pending) : Family.reject 9 Registry.t9_27 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_27) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_27 h)
  · exact Family.transfer (q:=t10_122) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_122 h)
  · exact Family.transfer (q:=t10_122) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_122 h)
  · exact Family.transfer (q:=t10_64) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_64 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_65 h)

theorem no9_28 (h : pending) : Family.reject 9 Registry.t9_28 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_28) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_28 h)
  · exact Family.transfer (q:=t10_123) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_65) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_68) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_68 h)
  · exact Family.transfer (q:=t10_68) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_68 h)
  · exact Family.transfer (q:=t10_68) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_68 h)
  · exact Family.transfer (q:=t10_66) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_66 h)
  · exact Family.transfer (q:=t10_67) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_67 h)

theorem no9_29 (h : pending) : Family.reject 9 Registry.t9_29 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_29) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_29 h)
  · exact Family.transfer (q:=t10_124) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_124 h)
  · exact Family.transfer (q:=t10_124) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_124 h)
  · exact Family.transfer (q:=t10_66) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_66 h)
  · exact Family.transfer (q:=t10_74) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_74) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_69) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_69 h)
  · exact Family.transfer (q:=t10_70) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_70 h)
  · exact Family.transfer (q:=t10_70) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_70 h)

theorem no9_30 (h : pending) : Family.reject 9 Registry.t9_30 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_30) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_30 h)
  · exact Family.transfer (q:=t10_125) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_125 h)
  · exact Family.transfer (q:=t10_125) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_125 h)
  · exact Family.transfer (q:=t10_67) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_67 h)
  · exact Family.transfer (q:=t10_75) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_75 h)
  · exact Family.transfer (q:=t10_75) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_75 h)
  · exact Family.transfer (q:=t10_70) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_70 h)
  · exact Family.transfer (q:=t10_71) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_71 h)
  · exact Family.transfer (q:=t10_72) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_72 h)

theorem no9_31 (h : pending) : Family.reject 9 Registry.t9_31 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_31) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_31 h)
  · exact Family.transfer (q:=t10_126) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_126) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_68) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_68 h)
  · exact Family.transfer (q:=t10_87) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_87 h)
  · exact Family.transfer (q:=t10_74) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_75) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_75 h)
  · exact Family.transfer (q:=t10_74) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_75) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_75 h)

theorem no9_32 (h : pending) : Family.reject 9 Registry.t9_32 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_32) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_32 h)
  · exact Family.transfer (q:=t10_127) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_127 h)
  · exact Family.transfer (q:=t10_127) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_127 h)
  · exact Family.transfer (q:=t10_69) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_69 h)
  · exact Family.transfer (q:=t10_88) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_88 h)
  · exact Family.transfer (q:=t10_76) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_76 h)
  · exact Family.transfer (q:=t10_77) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_77 h)
  · exact Family.transfer (q:=t10_77) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_77 h)
  · exact Family.transfer (q:=t10_77) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_77 h)

theorem no9_33 (h : pending) : Family.reject 9 Registry.t9_33 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_33) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_33 h)
  · exact Family.transfer (q:=t10_128) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_128) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_70) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_70 h)
  · exact Family.transfer (q:=t10_89) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_89 h)
  · exact Family.transfer (q:=t10_77) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_77 h)
  · exact Family.transfer (q:=t10_80) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_80 h)
  · exact Family.transfer (q:=t10_78) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_78 h)
  · exact Family.transfer (q:=t10_79) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_79 h)

theorem no9_34 (h : pending) : Family.reject 9 Registry.t9_34 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_34) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_34 h)
  · exact Family.transfer (q:=t10_129) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_129 h)
  · exact Family.transfer (q:=t10_129) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_129 h)
  · exact Family.transfer (q:=t10_71) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_71 h)
  · exact Family.transfer (q:=t10_90) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_90 h)
  · exact Family.transfer (q:=t10_78) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_78 h)
  · exact Family.transfer (q:=t10_81) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_81 h)
  · exact Family.transfer (q:=t10_82) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_82 h)
  · exact Family.transfer (q:=t10_82) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_82 h)

theorem no9_35 (h : pending) : Family.reject 9 Registry.t9_35 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_35) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_35 h)
  · exact Family.transfer (q:=t10_130) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_130 h)
  · exact Family.transfer (q:=t10_130) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_130 h)
  · exact Family.transfer (q:=t10_72) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_72 h)
  · exact Family.transfer (q:=t10_91) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_91 h)
  · exact Family.transfer (q:=t10_79) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_79 h)
  · exact Family.transfer (q:=t10_82) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_82 h)
  · exact Family.transfer (q:=t10_83) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_83 h)
  · exact Family.transfer (q:=t10_84) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_84 h)

theorem no9_36 (h : pending) : Family.reject 9 Registry.t9_36 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_36) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_36 h)
  · exact Family.transfer (q:=t10_131) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_131 h)
  · exact Family.transfer (q:=t10_131) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_131 h)
  · exact Family.transfer (q:=t10_73) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_85) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_85 h)
  · exact Family.transfer (q:=t10_86) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_86 h)
  · exact Family.transfer (q:=t10_73) ![0,1,2,6,9,7,8,3,4,5] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_85) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_85 h)
  · exact Family.transfer (q:=t10_86) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_86 h)

theorem no9_37 (h : pending) : Family.reject 9 Registry.t9_37 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_37) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_37 h)
  · exact Family.transfer (q:=t10_132) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_132) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_74) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_92) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_92 h)
  · exact Family.transfer (q:=t10_93) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_93 h)
  · exact Family.transfer (q:=t10_88) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_88 h)
  · exact Family.transfer (q:=t10_89) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_89 h)
  · exact Family.transfer (q:=t10_89) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_89 h)

theorem no9_38 (h : pending) : Family.reject 9 Registry.t9_38 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_38) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_38 h)
  · exact Family.transfer (q:=t10_133) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_133 h)
  · exact Family.transfer (q:=t10_133) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_133 h)
  · exact Family.transfer (q:=t10_75) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_75 h)
  · exact Family.transfer (q:=t10_93) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_93 h)
  · exact Family.transfer (q:=t10_103) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_103 h)
  · exact Family.transfer (q:=t10_89) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_89 h)
  · exact Family.transfer (q:=t10_90) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_90 h)
  · exact Family.transfer (q:=t10_91) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_91 h)

theorem no9_39 (h : pending) : Family.reject 9 Registry.t9_39 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_39) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_39 h)
  · exact Family.transfer (q:=t10_134) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_134 h)
  · exact Family.transfer (q:=t10_134) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_134 h)
  · exact Family.transfer (q:=t10_76) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_76 h)
  · exact Family.transfer (q:=t10_94) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_94 h)
  · exact Family.transfer (q:=t10_95) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_95 h)
  · exact Family.transfer (q:=t10_95) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_95 h)
  · exact Family.transfer (q:=t10_95) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_95 h)
  · exact Family.transfer (q:=t10_95) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_95 h)

theorem no9_40 (h : pending) : Family.reject 9 Registry.t9_40 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_40) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_40 h)
  · exact Family.transfer (q:=t10_135) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_135) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_77) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_77 h)
  · exact Family.transfer (q:=t10_95) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_95 h)
  · exact Family.transfer (q:=t10_98) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_98 h)
  · exact Family.transfer (q:=t10_98) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_98 h)
  · exact Family.transfer (q:=t10_96) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_96 h)
  · exact Family.transfer (q:=t10_97) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_97 h)

theorem no9_41 (h : pending) : Family.reject 9 Registry.t9_41 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_41) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_41 h)
  · exact Family.transfer (q:=t10_136) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_136 h)
  · exact Family.transfer (q:=t10_136) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_136 h)
  · exact Family.transfer (q:=t10_78) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_78 h)
  · exact Family.transfer (q:=t10_96) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_96 h)
  · exact Family.transfer (q:=t10_104) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_104 h)
  · exact Family.transfer (q:=t10_99) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_99 h)
  · exact Family.transfer (q:=t10_100) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_100 h)
  · exact Family.transfer (q:=t10_100) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_100 h)

theorem no9_42 (h : pending) : Family.reject 9 Registry.t9_42 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_42) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_42 h)
  · exact Family.transfer (q:=t10_137) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_137 h)
  · exact Family.transfer (q:=t10_137) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_137 h)
  · exact Family.transfer (q:=t10_79) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_79 h)
  · exact Family.transfer (q:=t10_97) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_97 h)
  · exact Family.transfer (q:=t10_105) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_105 h)
  · exact Family.transfer (q:=t10_100) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_100 h)
  · exact Family.transfer (q:=t10_101) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_101 h)
  · exact Family.transfer (q:=t10_102) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_102 h)

theorem no9_43 (h : pending) : Family.reject 9 Registry.t9_43 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_43) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_43 h)
  · exact Family.transfer (q:=t10_138) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_138 h)
  · exact Family.transfer (q:=t10_138) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_138 h)
  · exact Family.transfer (q:=t10_80) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_80 h)
  · exact Family.transfer (q:=t10_98) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_98 h)
  · exact Family.transfer (q:=t10_104) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_104 h)
  · exact Family.transfer (q:=t10_105) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_105 h)
  · exact Family.transfer (q:=t10_104) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_104 h)
  · exact Family.transfer (q:=t10_105) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_105 h)

theorem no9_44 (h : pending) : Family.reject 9 Registry.t9_44 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_44) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_44 h)
  · exact Family.transfer (q:=t10_139) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_139 h)
  · exact Family.transfer (q:=t10_139) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_139 h)
  · exact Family.transfer (q:=t10_81) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_81 h)
  · exact Family.transfer (q:=t10_99) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_99 h)
  · exact Family.transfer (q:=t10_106) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_106 h)
  · exact Family.transfer (q:=t10_107) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_107 h)
  · exact Family.transfer (q:=t10_107) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_107 h)
  · exact Family.transfer (q:=t10_107) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_107 h)

theorem no9_45 (h : pending) : Family.reject 9 Registry.t9_45 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_45) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_45 h)
  · exact Family.transfer (q:=t10_140) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_140 h)
  · exact Family.transfer (q:=t10_140) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_140 h)
  · exact Family.transfer (q:=t10_82) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_82 h)
  · exact Family.transfer (q:=t10_100) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_100 h)
  · exact Family.transfer (q:=t10_107) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_107 h)
  · exact Family.transfer (q:=t10_110) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_110 h)
  · exact Family.transfer (q:=t10_108) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_108 h)
  · exact Family.transfer (q:=t10_109) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_109 h)

theorem no9_46 (h : pending) : Family.reject 9 Registry.t9_46 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_46) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_46 h)
  · exact Family.transfer (q:=t10_141) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_141 h)
  · exact Family.transfer (q:=t10_141) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_141 h)
  · exact Family.transfer (q:=t10_83) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_83 h)
  · exact Family.transfer (q:=t10_101) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_101 h)
  · exact Family.transfer (q:=t10_108) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_108 h)
  · exact Family.transfer (q:=t10_111) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_111 h)
  · exact Family.transfer (q:=t10_112) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_112 h)
  · exact Family.transfer (q:=t10_112) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_112 h)

theorem no9_47 (h : pending) : Family.reject 9 Registry.t9_47 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_47) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_47 h)
  · exact Family.transfer (q:=t10_142) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_142 h)
  · exact Family.transfer (q:=t10_142) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_142 h)
  · exact Family.transfer (q:=t10_84) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_84 h)
  · exact Family.transfer (q:=t10_102) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_102 h)
  · exact Family.transfer (q:=t10_109) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_109 h)
  · exact Family.transfer (q:=t10_112) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_112 h)
  · exact Family.transfer (q:=t10_113) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_113 h)
  · exact Family.transfer (q:=t10_114) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_114 h)

theorem no9_48 (h : pending) : Family.reject 9 Registry.t9_48 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_48) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_286) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_286 h)
  · exact Family.transfer (q:=t10_120) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_120 h)
  · exact Family.transfer (q:=t10_121) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_120) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_120 h)
  · exact Family.transfer (q:=t10_121) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_116) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_116 h)
  · exact Family.transfer (q:=t10_117) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_117 h)
  · exact Family.transfer (q:=t10_117) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_117 h)

theorem no9_49 (h : pending) : Family.reject 9 Registry.t9_49 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_49) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_287) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_287 h)
  · exact Family.transfer (q:=t10_121) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_131) ![0,1,4,5,2,3,9,6,7,8] (by decide +kernel) (no10_131 h)
  · exact Family.transfer (q:=t10_121) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_131) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_131 h)
  · exact Family.transfer (q:=t10_117) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_117 h)
  · exact Family.transfer (q:=t10_118) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_118 h)
  · exact Family.transfer (q:=t10_119) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_119 h)

theorem no9_50 (h : pending) : Family.reject 9 Registry.t9_50 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_50) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_50 h)
  · exact Family.transfer (q:=t10_288) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_288 h)
  · exact Family.transfer (q:=t10_143) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_143 h)
  · exact Family.transfer (q:=t10_156) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_156 h)
  · exact Family.transfer (q:=t10_122) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_122 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_123 h)

theorem no9_51 (h : pending) : Family.reject 9 Registry.t9_51 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_51) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_289) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_289 h)
  · exact Family.transfer (q:=t10_144) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_144 h)
  · exact Family.transfer (q:=t10_166) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_123) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_123 h)
  · exact Family.transfer (q:=t10_126) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_126) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_124) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_124 h)
  · exact Family.transfer (q:=t10_125) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_125 h)

theorem no9_52 (h : pending) : Family.reject 9 Registry.t9_52 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_52) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_290) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_290 h)
  · exact Family.transfer (q:=t10_145) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_145 h)
  · exact Family.transfer (q:=t10_186) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_186 h)
  · exact Family.transfer (q:=t10_124) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_124 h)
  · exact Family.transfer (q:=t10_132) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_127) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_127 h)
  · exact Family.transfer (q:=t10_128) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_128) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_128 h)

theorem no9_53 (h : pending) : Family.reject 9 Registry.t9_53 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_53) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_53 h)
  · exact Family.transfer (q:=t10_291) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_291 h)
  · exact Family.transfer (q:=t10_146) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_146 h)
  · exact Family.transfer (q:=t10_198) ![0,1,4,5,6,7,8,2,3,9] (by decide +kernel) (no10_198 h)
  · exact Family.transfer (q:=t10_125) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_125 h)
  · exact Family.transfer (q:=t10_133) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_133 h)
  · exact Family.transfer (q:=t10_128) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_129) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_129 h)
  · exact Family.transfer (q:=t10_130) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_130 h)

end V13.BranchTen
