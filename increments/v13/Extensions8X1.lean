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

theorem not8_14 (h : pending) : reject t8_14 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_14) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_14 h)
  · exact transfer (q:=t9_53) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_53 h)
  · exact transfer (q:=t9_53) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_53 h)
  · exact transfer (q:=t9_30) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_30 h)
  · exact transfer (q:=t9_38) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_38 h)
  · exact transfer (q:=t9_33) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_33 h)
  · exact transfer (q:=t9_34) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_34 h)
  · exact transfer (q:=t9_35) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_35 h)

theorem not8_15 (h : pending) : reject t8_15 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_15) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_15 h)
  · exact transfer (q:=t9_54) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_54 h)
  · exact transfer (q:=t9_54) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_54 h)
  · exact transfer (q:=t9_31) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_31 h)
  · exact transfer (q:=t9_37) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_37 h)
  · exact transfer (q:=t9_38) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_38 h)
  · exact transfer (q:=t9_37) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_37 h)
  · exact transfer (q:=t9_38) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_38 h)

theorem not8_16 (h : pending) : reject t8_16 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_16) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_16 h)
  · exact transfer (q:=t9_55) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_55 h)
  · exact transfer (q:=t9_55) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_55 h)
  · exact transfer (q:=t9_32) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_32 h)
  · exact transfer (q:=t9_39) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_39 h)
  · exact transfer (q:=t9_40) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_40 h)
  · exact transfer (q:=t9_40) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_40 h)
  · exact transfer (q:=t9_40) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_40 h)

theorem not8_17 (h : pending) : reject t8_17 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_17) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_17 h)
  · exact transfer (q:=t9_56) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_56 h)
  · exact transfer (q:=t9_56) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_56 h)
  · exact transfer (q:=t9_33) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_33 h)
  · exact transfer (q:=t9_40) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_40 h)
  · exact transfer (q:=t9_43) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_43 h)
  · exact transfer (q:=t9_41) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_41 h)
  · exact transfer (q:=t9_42) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_42 h)

theorem not8_18 (h : pending) : reject t8_18 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_18) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_18 h)
  · exact transfer (q:=t9_57) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_57 h)
  · exact transfer (q:=t9_57) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_57 h)
  · exact transfer (q:=t9_34) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_34 h)
  · exact transfer (q:=t9_41) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_41 h)
  · exact transfer (q:=t9_44) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_44 h)
  · exact transfer (q:=t9_45) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_45 h)
  · exact transfer (q:=t9_45) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_45 h)

theorem not8_19 (h : pending) : reject t8_19 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_19) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_19 h)
  · exact transfer (q:=t9_58) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_58 h)
  · exact transfer (q:=t9_58) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_58 h)
  · exact transfer (q:=t9_35) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_35 h)
  · exact transfer (q:=t9_42) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_42 h)
  · exact transfer (q:=t9_45) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_45 h)
  · exact transfer (q:=t9_46) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_46 h)
  · exact transfer (q:=t9_47) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_47 h)

theorem not8_20 (h : pending) : reject t8_20 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_20) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_20 h)
  · exact transfer (q:=t9_115) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_115 h)
  · exact transfer (q:=t9_48) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_49) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_49 h)
  · exact transfer (q:=t9_48) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_49) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_49 h)
  · exact transfer (q:=t9_48) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_49) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_49 h)

theorem not8_21 (h : pending) : reject t8_21 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_21) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_21 h)
  · exact transfer (q:=t9_116) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_116 h)
  · exact transfer (q:=t9_59) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_59 h)
  · exact transfer (q:=t9_63) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_63 h)
  · exact transfer (q:=t9_50) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_50 h)
  · exact transfer (q:=t9_51) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_51) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_51) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_51 h)

theorem not8_22 (h : pending) : reject t8_22 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_22) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_117) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_117 h)
  · exact transfer (q:=t9_60) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_73) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_51) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_54) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_54 h)
  · exact transfer (q:=t9_52) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_52 h)
  · exact transfer (q:=t9_53) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_53 h)

theorem not8_23 (h : pending) : reject t8_23 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_23) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_23 h)
  · exact transfer (q:=t9_118) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_118 h)
  · exact transfer (q:=t9_61) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_61 h)
  · exact transfer (q:=t9_85) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_85 h)
  · exact transfer (q:=t9_52) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_52 h)
  · exact transfer (q:=t9_55) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_55 h)
  · exact transfer (q:=t9_56) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_56 h)
  · exact transfer (q:=t9_56) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_56 h)

theorem not8_24 (h : pending) : reject t8_24 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_24) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_24 h)
  · exact transfer (q:=t9_119) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_119 h)
  · exact transfer (q:=t9_62) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_62 h)
  · exact transfer (q:=t9_86) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_86 h)
  · exact transfer (q:=t9_53) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_53 h)
  · exact transfer (q:=t9_56) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_56 h)
  · exact transfer (q:=t9_57) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_57 h)
  · exact transfer (q:=t9_58) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_58 h)

theorem not8_25 (h : pending) : reject t8_25 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_25) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_25 h)
  · exact transfer (q:=t9_120) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_120 h)
  · exact transfer (q:=t9_59) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_59 h)
  · exact transfer (q:=t9_60) ![0,1,5,6,7,2,4,3,8] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_60) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_59) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_59 h)
  · exact transfer (q:=t9_60) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_60) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_60 h)

theorem not8_26 (h : pending) : reject t8_26 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_26) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_26 h)
  · exact transfer (q:=t9_121) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_121 h)
  · exact transfer (q:=t9_63) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_63 h)
  · exact transfer (q:=t9_73) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_73) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_60) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_61) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_61 h)
  · exact transfer (q:=t9_62) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_62 h)

theorem not8_27 (h : pending) : reject t8_27 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_27) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_27 h)
  · exact transfer (q:=t9_122) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_122 h)
  · exact transfer (q:=t9_64) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_64 h)
  · exact transfer (q:=t9_65) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_65) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_65) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_65) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_65) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_65 h)

end V13.Registry
