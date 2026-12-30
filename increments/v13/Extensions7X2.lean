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

theorem not7_28 (h : pending) : reject t7_28 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_28) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_28 h)
  · exact transfer (q:=t8_65) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_65 h)
  · exact transfer (q:=t8_68) ![0,1,3,4,2,7,5,6] (by decide +kernel) (not8_68 h)
  · exact transfer (q:=t8_68) ![0,1,2,4,3,7,5,6] (by decide +kernel) (not8_68 h)
  · exact transfer (q:=t8_68) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_68 h)
  · exact transfer (q:=t8_66) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_66 h)
  · exact transfer (q:=t8_67) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_67 h)

theorem not7_29 (h : pending) : reject t7_29 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_29) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_29 h)
  · exact transfer (q:=t8_66) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_66 h)
  · exact transfer (q:=t8_74) ![0,1,3,2,7,4,5,6] (by decide +kernel) (not8_74 h)
  · exact transfer (q:=t8_74) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_74 h)
  · exact transfer (q:=t8_69) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_69 h)
  · exact transfer (q:=t8_70) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_70 h)
  · exact transfer (q:=t8_70) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_70 h)

theorem not7_30 (h : pending) : reject t7_30 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_30) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_30 h)
  · exact transfer (q:=t8_67) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_67 h)
  · exact transfer (q:=t8_75) ![0,1,3,2,7,4,5,6] (by decide +kernel) (not8_75 h)
  · exact transfer (q:=t8_75) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_75 h)
  · exact transfer (q:=t8_70) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_70 h)
  · exact transfer (q:=t8_71) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_71 h)
  · exact transfer (q:=t8_72) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_72 h)

theorem not7_31 (h : pending) : reject t7_31 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_31) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_31 h)
  · exact transfer (q:=t8_68) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_68 h)
  · exact transfer (q:=t8_87) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_87 h)
  · exact transfer (q:=t8_74) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_74 h)
  · exact transfer (q:=t8_75) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_75 h)
  · exact transfer (q:=t8_74) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_74 h)
  · exact transfer (q:=t8_75) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_75 h)

theorem not7_32 (h : pending) : reject t7_32 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_32) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_32 h)
  · exact transfer (q:=t8_69) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_69 h)
  · exact transfer (q:=t8_88) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_88 h)
  · exact transfer (q:=t8_76) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_76 h)
  · exact transfer (q:=t8_77) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_77 h)
  · exact transfer (q:=t8_77) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_77 h)
  · exact transfer (q:=t8_77) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_77 h)

theorem not7_33 (h : pending) : reject t7_33 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_33) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_33 h)
  · exact transfer (q:=t8_70) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_70 h)
  · exact transfer (q:=t8_89) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_89 h)
  · exact transfer (q:=t8_77) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_77 h)
  · exact transfer (q:=t8_80) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_80 h)
  · exact transfer (q:=t8_78) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_78 h)
  · exact transfer (q:=t8_79) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_79 h)

theorem not7_34 (h : pending) : reject t7_34 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_34) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_34 h)
  · exact transfer (q:=t8_71) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_71 h)
  · exact transfer (q:=t8_90) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_90 h)
  · exact transfer (q:=t8_78) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_78 h)
  · exact transfer (q:=t8_81) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_81 h)
  · exact transfer (q:=t8_82) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_82 h)
  · exact transfer (q:=t8_82) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_82 h)

theorem not7_35 (h : pending) : reject t7_35 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_35) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_35 h)
  · exact transfer (q:=t8_72) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_72 h)
  · exact transfer (q:=t8_91) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_91 h)
  · exact transfer (q:=t8_79) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_79 h)
  · exact transfer (q:=t8_82) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_82 h)
  · exact transfer (q:=t8_83) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_83 h)
  · exact transfer (q:=t8_84) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_84 h)

theorem not7_36 (h : pending) : reject t7_36 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_36) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_36 h)
  · exact transfer (q:=t8_73) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_73 h)
  · exact transfer (q:=t8_85) ![0,4,5,6,1,2,3,7] (by decide +kernel) (not8_85 h)
  · exact transfer (q:=t8_86) ![0,4,5,6,1,2,3,7] (by decide +kernel) (not8_86 h)
  · exact transfer (q:=t8_73) ![0,4,7,5,6,1,2,3] (by decide +kernel) (not8_73 h)
  · exact transfer (q:=t8_85) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_85 h)
  · exact transfer (q:=t8_86) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_86 h)

theorem not7_37 (h : pending) : reject t7_37 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_37) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_37 h)
  · exact transfer (q:=t8_74) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_74 h)
  · exact transfer (q:=t8_92) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_92 h)
  · exact transfer (q:=t8_93) ![0,1,4,5,6,2,3,7] (by decide +kernel) (not8_93 h)
  · exact transfer (q:=t8_88) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_88 h)
  · exact transfer (q:=t8_89) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_89 h)
  · exact transfer (q:=t8_89) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_89 h)

theorem not7_38 (h : pending) : reject t7_38 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_38) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_38 h)
  · exact transfer (q:=t8_75) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_75 h)
  · exact transfer (q:=t8_93) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_93 h)
  · exact transfer (q:=t8_103) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_103 h)
  · exact transfer (q:=t8_89) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_89 h)
  · exact transfer (q:=t8_90) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_90 h)
  · exact transfer (q:=t8_91) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_91 h)

theorem not7_39 (h : pending) : reject t7_39 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_39) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_39 h)
  · exact transfer (q:=t8_76) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_76 h)
  · exact transfer (q:=t8_94) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_94 h)
  · exact transfer (q:=t8_95) ![0,1,2,4,5,6,3,7] (by decide +kernel) (not8_95 h)
  · exact transfer (q:=t8_95) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_95 h)
  · exact transfer (q:=t8_95) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_95 h)
  · exact transfer (q:=t8_95) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_95 h)

theorem not7_40 (h : pending) : reject t7_40 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_40) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_40 h)
  · exact transfer (q:=t8_77) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_77 h)
  · exact transfer (q:=t8_95) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_95 h)
  · exact transfer (q:=t8_98) ![0,1,2,4,3,7,5,6] (by decide +kernel) (not8_98 h)
  · exact transfer (q:=t8_98) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_98 h)
  · exact transfer (q:=t8_96) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_96 h)
  · exact transfer (q:=t8_97) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_97 h)

theorem not7_41 (h : pending) : reject t7_41 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_41) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_41 h)
  · exact transfer (q:=t8_78) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_78 h)
  · exact transfer (q:=t8_96) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_96 h)
  · exact transfer (q:=t8_104) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_104 h)
  · exact transfer (q:=t8_99) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_99 h)
  · exact transfer (q:=t8_100) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_100 h)
  · exact transfer (q:=t8_100) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_100 h)

end V13.Registry
