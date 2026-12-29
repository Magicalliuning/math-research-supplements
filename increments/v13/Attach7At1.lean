import Attach8At0
import Attach8At1
import Attach8At2
import Attach8At3
import Attach8At4

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no7_27 (h : pending) : Family.reject 9 Registry.t7_27 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_27) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_27 h)
  · exact Family.transfer (q:=Registry.t8_64) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_64 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,3,4,5,6,2,7] (by decide +kernel) (no8_65 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,2,4,5,6,3,7] (by decide +kernel) (no8_65 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_65 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_65 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_65 h)

theorem no7_28 (h : pending) : Family.reject 9 Registry.t7_28 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_28) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_28 h)
  · exact Family.transfer (q:=Registry.t8_65) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_65 h)
  · exact Family.transfer (q:=Registry.t8_68) ![0,1,3,4,2,7,5,6] (by decide +kernel) (no8_68 h)
  · exact Family.transfer (q:=Registry.t8_68) ![0,1,2,4,3,7,5,6] (by decide +kernel) (no8_68 h)
  · exact Family.transfer (q:=Registry.t8_68) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_68 h)
  · exact Family.transfer (q:=Registry.t8_66) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_66 h)
  · exact Family.transfer (q:=Registry.t8_67) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_67 h)

theorem no7_29 (h : pending) : Family.reject 9 Registry.t7_29 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_29) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_29 h)
  · exact Family.transfer (q:=Registry.t8_66) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_66 h)
  · exact Family.transfer (q:=Registry.t8_74) ![0,1,3,2,7,4,5,6] (by decide +kernel) (no8_74 h)
  · exact Family.transfer (q:=Registry.t8_74) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_74 h)
  · exact Family.transfer (q:=Registry.t8_69) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_69 h)
  · exact Family.transfer (q:=Registry.t8_70) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_70 h)
  · exact Family.transfer (q:=Registry.t8_70) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_70 h)

theorem no7_30 (h : pending) : Family.reject 9 Registry.t7_30 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_30) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_30 h)
  · exact Family.transfer (q:=Registry.t8_67) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_67 h)
  · exact Family.transfer (q:=Registry.t8_75) ![0,1,3,2,7,4,5,6] (by decide +kernel) (no8_75 h)
  · exact Family.transfer (q:=Registry.t8_75) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_75 h)
  · exact Family.transfer (q:=Registry.t8_70) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_70 h)
  · exact Family.transfer (q:=Registry.t8_71) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_71 h)
  · exact Family.transfer (q:=Registry.t8_72) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_72 h)

theorem no7_31 (h : pending) : Family.reject 9 Registry.t7_31 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_31) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_31 h)
  · exact Family.transfer (q:=Registry.t8_68) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_68 h)
  · exact Family.transfer (q:=Registry.t8_87) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_87 h)
  · exact Family.transfer (q:=Registry.t8_74) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_74 h)
  · exact Family.transfer (q:=Registry.t8_75) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_75 h)
  · exact Family.transfer (q:=Registry.t8_74) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_74 h)
  · exact Family.transfer (q:=Registry.t8_75) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_75 h)

theorem no7_32 (h : pending) : Family.reject 9 Registry.t7_32 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_32) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_32 h)
  · exact Family.transfer (q:=Registry.t8_69) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_69 h)
  · exact Family.transfer (q:=Registry.t8_88) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_88 h)
  · exact Family.transfer (q:=Registry.t8_76) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_76 h)
  · exact Family.transfer (q:=Registry.t8_77) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_77 h)
  · exact Family.transfer (q:=Registry.t8_77) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_77 h)
  · exact Family.transfer (q:=Registry.t8_77) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_77 h)

theorem no7_33 (h : pending) : Family.reject 9 Registry.t7_33 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_33) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_33 h)
  · exact Family.transfer (q:=Registry.t8_70) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_70 h)
  · exact Family.transfer (q:=Registry.t8_89) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_89 h)
  · exact Family.transfer (q:=Registry.t8_77) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_77 h)
  · exact Family.transfer (q:=Registry.t8_80) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_80 h)
  · exact Family.transfer (q:=Registry.t8_78) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_78 h)
  · exact Family.transfer (q:=Registry.t8_79) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_79 h)

theorem no7_34 (h : pending) : Family.reject 9 Registry.t7_34 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_34) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_34 h)
  · exact Family.transfer (q:=Registry.t8_71) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_71 h)
  · exact Family.transfer (q:=Registry.t8_90) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_90 h)
  · exact Family.transfer (q:=Registry.t8_78) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_78 h)
  · exact Family.transfer (q:=Registry.t8_81) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_81 h)
  · exact Family.transfer (q:=Registry.t8_82) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_82 h)
  · exact Family.transfer (q:=Registry.t8_82) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_82 h)

theorem no7_35 (h : pending) : Family.reject 9 Registry.t7_35 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_35) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_35 h)
  · exact Family.transfer (q:=Registry.t8_72) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_72 h)
  · exact Family.transfer (q:=Registry.t8_91) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_91 h)
  · exact Family.transfer (q:=Registry.t8_79) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_79 h)
  · exact Family.transfer (q:=Registry.t8_82) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_82 h)
  · exact Family.transfer (q:=Registry.t8_83) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_83 h)
  · exact Family.transfer (q:=Registry.t8_84) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_84 h)

theorem no7_36 (h : pending) : Family.reject 9 Registry.t7_36 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_36) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_36 h)
  · exact Family.transfer (q:=Registry.t8_73) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_73 h)
  · exact Family.transfer (q:=Registry.t8_85) ![0,4,5,6,1,2,3,7] (by decide +kernel) (no8_85 h)
  · exact Family.transfer (q:=Registry.t8_86) ![0,4,5,6,1,2,3,7] (by decide +kernel) (no8_86 h)
  · exact Family.transfer (q:=Registry.t8_73) ![0,4,7,5,6,1,2,3] (by decide +kernel) (no8_73 h)
  · exact Family.transfer (q:=Registry.t8_85) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_85 h)
  · exact Family.transfer (q:=Registry.t8_86) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_86 h)

theorem no7_37 (h : pending) : Family.reject 9 Registry.t7_37 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_37) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_37 h)
  · exact Family.transfer (q:=Registry.t8_74) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_74 h)
  · exact Family.transfer (q:=Registry.t8_92) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_92 h)
  · exact Family.transfer (q:=Registry.t8_93) ![0,1,4,5,6,2,3,7] (by decide +kernel) (no8_93 h)
  · exact Family.transfer (q:=Registry.t8_88) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_88 h)
  · exact Family.transfer (q:=Registry.t8_89) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_89 h)
  · exact Family.transfer (q:=Registry.t8_89) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_89 h)

theorem no7_38 (h : pending) : Family.reject 9 Registry.t7_38 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_38) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_38 h)
  · exact Family.transfer (q:=Registry.t8_75) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_75 h)
  · exact Family.transfer (q:=Registry.t8_93) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_93 h)
  · exact Family.transfer (q:=Registry.t8_103) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_103 h)
  · exact Family.transfer (q:=Registry.t8_89) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_89 h)
  · exact Family.transfer (q:=Registry.t8_90) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_90 h)
  · exact Family.transfer (q:=Registry.t8_91) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_91 h)

theorem no7_39 (h : pending) : Family.reject 9 Registry.t7_39 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_39) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_39 h)
  · exact Family.transfer (q:=Registry.t8_76) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_76 h)
  · exact Family.transfer (q:=Registry.t8_94) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_94 h)
  · exact Family.transfer (q:=Registry.t8_95) ![0,1,2,4,5,6,3,7] (by decide +kernel) (no8_95 h)
  · exact Family.transfer (q:=Registry.t8_95) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_95 h)
  · exact Family.transfer (q:=Registry.t8_95) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_95 h)
  · exact Family.transfer (q:=Registry.t8_95) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_95 h)

theorem no7_40 (h : pending) : Family.reject 9 Registry.t7_40 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_40) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_40 h)
  · exact Family.transfer (q:=Registry.t8_77) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_77 h)
  · exact Family.transfer (q:=Registry.t8_95) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_95 h)
  · exact Family.transfer (q:=Registry.t8_98) ![0,1,2,4,3,7,5,6] (by decide +kernel) (no8_98 h)
  · exact Family.transfer (q:=Registry.t8_98) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_98 h)
  · exact Family.transfer (q:=Registry.t8_96) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_96 h)
  · exact Family.transfer (q:=Registry.t8_97) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_97 h)

theorem no7_41 (h : pending) : Family.reject 9 Registry.t7_41 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_41) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_41 h)
  · exact Family.transfer (q:=Registry.t8_78) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_78 h)
  · exact Family.transfer (q:=Registry.t8_96) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_96 h)
  · exact Family.transfer (q:=Registry.t8_104) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_104 h)
  · exact Family.transfer (q:=Registry.t8_99) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_99 h)
  · exact Family.transfer (q:=Registry.t8_100) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_100 h)
  · exact Family.transfer (q:=Registry.t8_100) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_100 h)

theorem no7_42 (h : pending) : Family.reject 9 Registry.t7_42 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_42) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_42 h)
  · exact Family.transfer (q:=Registry.t8_79) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_79 h)
  · exact Family.transfer (q:=Registry.t8_97) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_97 h)
  · exact Family.transfer (q:=Registry.t8_105) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_105 h)
  · exact Family.transfer (q:=Registry.t8_100) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_100 h)
  · exact Family.transfer (q:=Registry.t8_101) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_101 h)
  · exact Family.transfer (q:=Registry.t8_102) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_102 h)

theorem no7_43 (h : pending) : Family.reject 9 Registry.t7_43 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_43) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_43 h)
  · exact Family.transfer (q:=Registry.t8_80) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_80 h)
  · exact Family.transfer (q:=Registry.t8_98) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_98 h)
  · exact Family.transfer (q:=Registry.t8_104) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_104 h)
  · exact Family.transfer (q:=Registry.t8_105) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_105 h)
  · exact Family.transfer (q:=Registry.t8_104) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_104 h)
  · exact Family.transfer (q:=Registry.t8_105) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_105 h)

theorem no7_44 (h : pending) : Family.reject 9 Registry.t7_44 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_44) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_44 h)
  · exact Family.transfer (q:=Registry.t8_81) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_81 h)
  · exact Family.transfer (q:=Registry.t8_99) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_99 h)
  · exact Family.transfer (q:=Registry.t8_106) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_106 h)
  · exact Family.transfer (q:=Registry.t8_107) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_107 h)
  · exact Family.transfer (q:=Registry.t8_107) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_107 h)
  · exact Family.transfer (q:=Registry.t8_107) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_107 h)

theorem no7_45 (h : pending) : Family.reject 9 Registry.t7_45 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_45) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_45 h)
  · exact Family.transfer (q:=Registry.t8_82) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_82 h)
  · exact Family.transfer (q:=Registry.t8_100) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_100 h)
  · exact Family.transfer (q:=Registry.t8_107) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_107 h)
  · exact Family.transfer (q:=Registry.t8_110) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_110 h)
  · exact Family.transfer (q:=Registry.t8_108) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_108 h)
  · exact Family.transfer (q:=Registry.t8_109) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_109 h)

theorem no7_46 (h : pending) : Family.reject 9 Registry.t7_46 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_46) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_46 h)
  · exact Family.transfer (q:=Registry.t8_83) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_83 h)
  · exact Family.transfer (q:=Registry.t8_101) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_101 h)
  · exact Family.transfer (q:=Registry.t8_108) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_108 h)
  · exact Family.transfer (q:=Registry.t8_111) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_111 h)
  · exact Family.transfer (q:=Registry.t8_112) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_112 h)
  · exact Family.transfer (q:=Registry.t8_112) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_112 h)

theorem no7_47 (h : pending) : Family.reject 9 Registry.t7_47 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_47) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_47 h)
  · exact Family.transfer (q:=Registry.t8_84) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_84 h)
  · exact Family.transfer (q:=Registry.t8_102) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_102 h)
  · exact Family.transfer (q:=Registry.t8_109) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_109 h)
  · exact Family.transfer (q:=Registry.t8_112) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_112 h)
  · exact Family.transfer (q:=Registry.t8_113) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_113 h)
  · exact Family.transfer (q:=Registry.t8_114) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_114 h)

end V13.BranchTen
