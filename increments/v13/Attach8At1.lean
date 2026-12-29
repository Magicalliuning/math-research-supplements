import Attach9At0
import Attach9At1
import Attach9At2
import Attach9At3
import Attach9At4
import Attach9At5
import Attach9At6
import Attach9At7
import Attach9At8
import Attach9At9
import Attach9At10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no8_27 (h : pending) : Family.reject 9 Registry.t8_27 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_27) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_27 h)
  · exact Family.transfer (q:=Registry.t9_122) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_122 h)
  · exact Family.transfer (q:=Registry.t9_64) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_64 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_65 h)

theorem no8_28 (h : pending) : Family.reject 9 Registry.t8_28 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_28 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_123 h)
  · exact Family.transfer (q:=Registry.t9_65) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_68) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (no9_68 h)
  · exact Family.transfer (q:=Registry.t9_68) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_68 h)
  · exact Family.transfer (q:=Registry.t9_68) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_68 h)
  · exact Family.transfer (q:=Registry.t9_66) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_66 h)
  · exact Family.transfer (q:=Registry.t9_67) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_67 h)

theorem no8_29 (h : pending) : Family.reject 9 Registry.t8_29 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_29) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_29 h)
  · exact Family.transfer (q:=Registry.t9_124) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_124 h)
  · exact Family.transfer (q:=Registry.t9_66) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_66 h)
  · exact Family.transfer (q:=Registry.t9_74) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_74) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_69) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_69 h)
  · exact Family.transfer (q:=Registry.t9_70) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_70 h)
  · exact Family.transfer (q:=Registry.t9_70) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_70 h)

theorem no8_30 (h : pending) : Family.reject 9 Registry.t8_30 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_30) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_30 h)
  · exact Family.transfer (q:=Registry.t9_125) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_125 h)
  · exact Family.transfer (q:=Registry.t9_67) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_67 h)
  · exact Family.transfer (q:=Registry.t9_75) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_75 h)
  · exact Family.transfer (q:=Registry.t9_75) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_75 h)
  · exact Family.transfer (q:=Registry.t9_70) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_70 h)
  · exact Family.transfer (q:=Registry.t9_71) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_71 h)
  · exact Family.transfer (q:=Registry.t9_72) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_72 h)

theorem no8_31 (h : pending) : Family.reject 9 Registry.t8_31 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_31) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_31 h)
  · exact Family.transfer (q:=Registry.t9_126) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_126 h)
  · exact Family.transfer (q:=Registry.t9_68) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_68 h)
  · exact Family.transfer (q:=Registry.t9_87) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_87 h)
  · exact Family.transfer (q:=Registry.t9_74) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_75) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_75 h)
  · exact Family.transfer (q:=Registry.t9_74) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_75) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_75 h)

theorem no8_32 (h : pending) : Family.reject 9 Registry.t8_32 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_32) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_32 h)
  · exact Family.transfer (q:=Registry.t9_127) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_127 h)
  · exact Family.transfer (q:=Registry.t9_69) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_69 h)
  · exact Family.transfer (q:=Registry.t9_88) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_88 h)
  · exact Family.transfer (q:=Registry.t9_76) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_76 h)
  · exact Family.transfer (q:=Registry.t9_77) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_77 h)
  · exact Family.transfer (q:=Registry.t9_77) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_77 h)
  · exact Family.transfer (q:=Registry.t9_77) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_77 h)

theorem no8_33 (h : pending) : Family.reject 9 Registry.t8_33 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_33) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_33 h)
  · exact Family.transfer (q:=Registry.t9_128) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_128 h)
  · exact Family.transfer (q:=Registry.t9_70) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_70 h)
  · exact Family.transfer (q:=Registry.t9_89) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_89 h)
  · exact Family.transfer (q:=Registry.t9_77) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_77 h)
  · exact Family.transfer (q:=Registry.t9_80) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_80 h)
  · exact Family.transfer (q:=Registry.t9_78) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_78 h)
  · exact Family.transfer (q:=Registry.t9_79) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_79 h)

theorem no8_34 (h : pending) : Family.reject 9 Registry.t8_34 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_34) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_34 h)
  · exact Family.transfer (q:=Registry.t9_129) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_129 h)
  · exact Family.transfer (q:=Registry.t9_71) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_71 h)
  · exact Family.transfer (q:=Registry.t9_90) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_90 h)
  · exact Family.transfer (q:=Registry.t9_78) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_78 h)
  · exact Family.transfer (q:=Registry.t9_81) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_81 h)
  · exact Family.transfer (q:=Registry.t9_82) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_82 h)
  · exact Family.transfer (q:=Registry.t9_82) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_82 h)

theorem no8_35 (h : pending) : Family.reject 9 Registry.t8_35 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_35) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_35 h)
  · exact Family.transfer (q:=Registry.t9_130) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_130 h)
  · exact Family.transfer (q:=Registry.t9_72) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_72 h)
  · exact Family.transfer (q:=Registry.t9_91) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_91 h)
  · exact Family.transfer (q:=Registry.t9_79) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_79 h)
  · exact Family.transfer (q:=Registry.t9_82) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_82 h)
  · exact Family.transfer (q:=Registry.t9_83) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_83 h)
  · exact Family.transfer (q:=Registry.t9_84) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_84 h)

theorem no8_36 (h : pending) : Family.reject 9 Registry.t8_36 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_36) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_36 h)
  · exact Family.transfer (q:=Registry.t9_131) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_131 h)
  · exact Family.transfer (q:=Registry.t9_73) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_85) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_85 h)
  · exact Family.transfer (q:=Registry.t9_86) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_86 h)
  · exact Family.transfer (q:=Registry.t9_73) ![0,1,5,8,6,7,2,3,4] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_85) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_85 h)
  · exact Family.transfer (q:=Registry.t9_86) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_86 h)

theorem no8_37 (h : pending) : Family.reject 9 Registry.t8_37 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_37) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_37 h)
  · exact Family.transfer (q:=Registry.t9_132) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_132 h)
  · exact Family.transfer (q:=Registry.t9_74) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_92) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_92 h)
  · exact Family.transfer (q:=Registry.t9_93) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (no9_93 h)
  · exact Family.transfer (q:=Registry.t9_88) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_88 h)
  · exact Family.transfer (q:=Registry.t9_89) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_89 h)
  · exact Family.transfer (q:=Registry.t9_89) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_89 h)

theorem no8_38 (h : pending) : Family.reject 9 Registry.t8_38 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_38) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_38 h)
  · exact Family.transfer (q:=Registry.t9_133) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_133 h)
  · exact Family.transfer (q:=Registry.t9_75) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_75 h)
  · exact Family.transfer (q:=Registry.t9_93) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_93 h)
  · exact Family.transfer (q:=Registry.t9_103) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_103 h)
  · exact Family.transfer (q:=Registry.t9_89) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_89 h)
  · exact Family.transfer (q:=Registry.t9_90) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_90 h)
  · exact Family.transfer (q:=Registry.t9_91) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_91 h)

theorem no8_39 (h : pending) : Family.reject 9 Registry.t8_39 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_39) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_39 h)
  · exact Family.transfer (q:=Registry.t9_134) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_134 h)
  · exact Family.transfer (q:=Registry.t9_76) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_76 h)
  · exact Family.transfer (q:=Registry.t9_94) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_94 h)
  · exact Family.transfer (q:=Registry.t9_95) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_95 h)
  · exact Family.transfer (q:=Registry.t9_95) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_95 h)
  · exact Family.transfer (q:=Registry.t9_95) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_95 h)
  · exact Family.transfer (q:=Registry.t9_95) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_95 h)

theorem no8_40 (h : pending) : Family.reject 9 Registry.t8_40 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_40) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_40 h)
  · exact Family.transfer (q:=Registry.t9_135) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_135 h)
  · exact Family.transfer (q:=Registry.t9_77) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_77 h)
  · exact Family.transfer (q:=Registry.t9_95) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_95 h)
  · exact Family.transfer (q:=Registry.t9_98) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_98 h)
  · exact Family.transfer (q:=Registry.t9_98) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_98 h)
  · exact Family.transfer (q:=Registry.t9_96) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_96 h)
  · exact Family.transfer (q:=Registry.t9_97) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_97 h)

theorem no8_41 (h : pending) : Family.reject 9 Registry.t8_41 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_41) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_41 h)
  · exact Family.transfer (q:=Registry.t9_136) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_136 h)
  · exact Family.transfer (q:=Registry.t9_78) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_78 h)
  · exact Family.transfer (q:=Registry.t9_96) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_96 h)
  · exact Family.transfer (q:=Registry.t9_104) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_104 h)
  · exact Family.transfer (q:=Registry.t9_99) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_99 h)
  · exact Family.transfer (q:=Registry.t9_100) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_100 h)
  · exact Family.transfer (q:=Registry.t9_100) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_100 h)

theorem no8_42 (h : pending) : Family.reject 9 Registry.t8_42 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_42) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_42 h)
  · exact Family.transfer (q:=Registry.t9_137) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_137 h)
  · exact Family.transfer (q:=Registry.t9_79) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_79 h)
  · exact Family.transfer (q:=Registry.t9_97) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_97 h)
  · exact Family.transfer (q:=Registry.t9_105) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_105 h)
  · exact Family.transfer (q:=Registry.t9_100) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_100 h)
  · exact Family.transfer (q:=Registry.t9_101) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_101 h)
  · exact Family.transfer (q:=Registry.t9_102) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_102 h)

theorem no8_43 (h : pending) : Family.reject 9 Registry.t8_43 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_43) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_43 h)
  · exact Family.transfer (q:=Registry.t9_138) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_138 h)
  · exact Family.transfer (q:=Registry.t9_80) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_80 h)
  · exact Family.transfer (q:=Registry.t9_98) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_98 h)
  · exact Family.transfer (q:=Registry.t9_104) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_104 h)
  · exact Family.transfer (q:=Registry.t9_105) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_105 h)
  · exact Family.transfer (q:=Registry.t9_104) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_104 h)
  · exact Family.transfer (q:=Registry.t9_105) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_105 h)

theorem no8_44 (h : pending) : Family.reject 9 Registry.t8_44 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_44) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_44 h)
  · exact Family.transfer (q:=Registry.t9_139) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_139 h)
  · exact Family.transfer (q:=Registry.t9_81) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_81 h)
  · exact Family.transfer (q:=Registry.t9_99) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_99 h)
  · exact Family.transfer (q:=Registry.t9_106) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_106 h)
  · exact Family.transfer (q:=Registry.t9_107) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_107 h)
  · exact Family.transfer (q:=Registry.t9_107) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_107 h)
  · exact Family.transfer (q:=Registry.t9_107) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_107 h)

theorem no8_45 (h : pending) : Family.reject 9 Registry.t8_45 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_45) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_45 h)
  · exact Family.transfer (q:=Registry.t9_140) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_140 h)
  · exact Family.transfer (q:=Registry.t9_82) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_82 h)
  · exact Family.transfer (q:=Registry.t9_100) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_100 h)
  · exact Family.transfer (q:=Registry.t9_107) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_107 h)
  · exact Family.transfer (q:=Registry.t9_110) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_110 h)
  · exact Family.transfer (q:=Registry.t9_108) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_108 h)
  · exact Family.transfer (q:=Registry.t9_109) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_109 h)

theorem no8_46 (h : pending) : Family.reject 9 Registry.t8_46 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_46) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_46 h)
  · exact Family.transfer (q:=Registry.t9_141) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_141 h)
  · exact Family.transfer (q:=Registry.t9_83) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_83 h)
  · exact Family.transfer (q:=Registry.t9_101) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_101 h)
  · exact Family.transfer (q:=Registry.t9_108) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_108 h)
  · exact Family.transfer (q:=Registry.t9_111) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_111 h)
  · exact Family.transfer (q:=Registry.t9_112) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_112 h)
  · exact Family.transfer (q:=Registry.t9_112) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_112 h)

theorem no8_47 (h : pending) : Family.reject 9 Registry.t8_47 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_47) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_47 h)
  · exact Family.transfer (q:=Registry.t9_142) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_142 h)
  · exact Family.transfer (q:=Registry.t9_84) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_84 h)
  · exact Family.transfer (q:=Registry.t9_102) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_102 h)
  · exact Family.transfer (q:=Registry.t9_109) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_109 h)
  · exact Family.transfer (q:=Registry.t9_112) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_112 h)
  · exact Family.transfer (q:=Registry.t9_113) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_113 h)
  · exact Family.transfer (q:=Registry.t9_114) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_114 h)

theorem no8_48 (h : pending) : Family.reject 9 Registry.t8_48 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_48) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_120) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (no9_120 h)
  · exact Family.transfer (q:=Registry.t9_121) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (no9_121 h)
  · exact Family.transfer (q:=Registry.t9_120) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_120 h)
  · exact Family.transfer (q:=Registry.t9_121) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (no9_121 h)
  · exact Family.transfer (q:=Registry.t9_116) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_116 h)
  · exact Family.transfer (q:=Registry.t9_117) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_117 h)
  · exact Family.transfer (q:=Registry.t9_117) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_117 h)

theorem no8_49 (h : pending) : Family.reject 9 Registry.t8_49 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_49) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_49 h)
  · exact Family.transfer (q:=Registry.t9_121) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (no9_121 h)
  · exact Family.transfer (q:=Registry.t9_131) ![0,3,4,1,2,8,5,6,7] (by decide +kernel) (no9_131 h)
  · exact Family.transfer (q:=Registry.t9_121) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_121 h)
  · exact Family.transfer (q:=Registry.t9_131) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_131 h)
  · exact Family.transfer (q:=Registry.t9_117) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_117 h)
  · exact Family.transfer (q:=Registry.t9_118) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_118 h)
  · exact Family.transfer (q:=Registry.t9_119) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_119 h)

theorem no8_50 (h : pending) : Family.reject 9 Registry.t8_50 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_50) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_50 h)
  · exact Family.transfer (q:=Registry.t9_143) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_143 h)
  · exact Family.transfer (q:=Registry.t9_156) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (no9_156 h)
  · exact Family.transfer (q:=Registry.t9_122) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_122 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_123 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_123 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_123 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_123 h)

theorem no8_51 (h : pending) : Family.reject 9 Registry.t8_51 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_51) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_144) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_144 h)
  · exact Family.transfer (q:=Registry.t9_166) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (no9_166 h)
  · exact Family.transfer (q:=Registry.t9_123) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_123 h)
  · exact Family.transfer (q:=Registry.t9_126) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_126 h)
  · exact Family.transfer (q:=Registry.t9_126) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_126 h)
  · exact Family.transfer (q:=Registry.t9_124) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_124 h)
  · exact Family.transfer (q:=Registry.t9_125) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_125 h)

theorem no8_52 (h : pending) : Family.reject 9 Registry.t8_52 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_52) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_52 h)
  · exact Family.transfer (q:=Registry.t9_145) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_145 h)
  · exact Family.transfer (q:=Registry.t9_186) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (no9_186 h)
  · exact Family.transfer (q:=Registry.t9_124) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_124 h)
  · exact Family.transfer (q:=Registry.t9_132) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_132 h)
  · exact Family.transfer (q:=Registry.t9_127) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_127 h)
  · exact Family.transfer (q:=Registry.t9_128) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_128 h)
  · exact Family.transfer (q:=Registry.t9_128) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_128 h)

theorem no8_53 (h : pending) : Family.reject 9 Registry.t8_53 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_53) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_53 h)
  · exact Family.transfer (q:=Registry.t9_146) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_146 h)
  · exact Family.transfer (q:=Registry.t9_198) ![0,3,4,5,6,7,1,2,8] (by decide +kernel) (no9_198 h)
  · exact Family.transfer (q:=Registry.t9_125) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_125 h)
  · exact Family.transfer (q:=Registry.t9_133) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_133 h)
  · exact Family.transfer (q:=Registry.t9_128) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_128 h)
  · exact Family.transfer (q:=Registry.t9_129) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_129 h)
  · exact Family.transfer (q:=Registry.t9_130) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_130 h)

end V13.BranchTen
