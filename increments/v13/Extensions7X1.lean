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

theorem not7_14 (h : pending) : reject t7_14 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_14) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_14 h)
  · exact transfer (q:=t8_53) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_53 h)
  · exact transfer (q:=t8_30) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_30 h)
  · exact transfer (q:=t8_38) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_38 h)
  · exact transfer (q:=t8_33) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_33 h)
  · exact transfer (q:=t8_34) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_34 h)
  · exact transfer (q:=t8_35) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_35 h)

theorem not7_15 (h : pending) : reject t7_15 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_15) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_15 h)
  · exact transfer (q:=t8_54) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_54 h)
  · exact transfer (q:=t8_31) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_31 h)
  · exact transfer (q:=t8_37) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_37 h)
  · exact transfer (q:=t8_38) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_38 h)
  · exact transfer (q:=t8_37) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_37 h)
  · exact transfer (q:=t8_38) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_38 h)

theorem not7_16 (h : pending) : reject t7_16 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_16) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_16 h)
  · exact transfer (q:=t8_55) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_55 h)
  · exact transfer (q:=t8_32) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_32 h)
  · exact transfer (q:=t8_39) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_39 h)
  · exact transfer (q:=t8_40) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_40 h)
  · exact transfer (q:=t8_40) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_40 h)
  · exact transfer (q:=t8_40) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_40 h)

theorem not7_17 (h : pending) : reject t7_17 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_17) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_17 h)
  · exact transfer (q:=t8_56) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_56 h)
  · exact transfer (q:=t8_33) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_33 h)
  · exact transfer (q:=t8_40) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_40 h)
  · exact transfer (q:=t8_43) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_43 h)
  · exact transfer (q:=t8_41) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_41 h)
  · exact transfer (q:=t8_42) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_42 h)

theorem not7_18 (h : pending) : reject t7_18 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_18) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_18 h)
  · exact transfer (q:=t8_57) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_57 h)
  · exact transfer (q:=t8_34) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_34 h)
  · exact transfer (q:=t8_41) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_41 h)
  · exact transfer (q:=t8_44) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_44 h)
  · exact transfer (q:=t8_45) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_45 h)
  · exact transfer (q:=t8_45) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_45 h)

theorem not7_19 (h : pending) : reject t7_19 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_19) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_19 h)
  · exact transfer (q:=t8_58) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_58 h)
  · exact transfer (q:=t8_35) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_35 h)
  · exact transfer (q:=t8_42) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_42 h)
  · exact transfer (q:=t8_45) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_45 h)
  · exact transfer (q:=t8_46) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_46 h)
  · exact transfer (q:=t8_47) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_47 h)

theorem not7_20 (h : pending) : reject t7_20 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_20) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_20 h)
  · exact transfer (q:=t8_48) ![0,3,4,5,6,1,2,7] (by decide +kernel) (not8_48 h)
  · exact transfer (q:=t8_49) ![0,3,4,5,6,1,2,7] (by decide +kernel) (not8_49 h)
  · exact transfer (q:=t8_48) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_48 h)
  · exact transfer (q:=t8_49) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_49 h)
  · exact transfer (q:=t8_48) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_48 h)
  · exact transfer (q:=t8_49) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_49 h)

theorem not7_21 (h : pending) : reject t7_21 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_21) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_21 h)
  · exact transfer (q:=t8_59) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_59 h)
  · exact transfer (q:=t8_63) ![0,3,4,5,6,1,2,7] (by decide +kernel) (not8_63 h)
  · exact transfer (q:=t8_50) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_50 h)
  · exact transfer (q:=t8_51) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_51 h)
  · exact transfer (q:=t8_51) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_51 h)
  · exact transfer (q:=t8_51) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_51 h)

theorem not7_22 (h : pending) : reject t7_22 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_22) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_22 h)
  · exact transfer (q:=t8_60) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_60 h)
  · exact transfer (q:=t8_73) ![0,3,4,5,6,1,2,7] (by decide +kernel) (not8_73 h)
  · exact transfer (q:=t8_51) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_51 h)
  · exact transfer (q:=t8_54) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_54 h)
  · exact transfer (q:=t8_52) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_52 h)
  · exact transfer (q:=t8_53) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_53 h)

theorem not7_23 (h : pending) : reject t7_23 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_23) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_23 h)
  · exact transfer (q:=t8_61) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_61 h)
  · exact transfer (q:=t8_85) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_85 h)
  · exact transfer (q:=t8_52) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_52 h)
  · exact transfer (q:=t8_55) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_55 h)
  · exact transfer (q:=t8_56) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_56 h)
  · exact transfer (q:=t8_56) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_56 h)

theorem not7_24 (h : pending) : reject t7_24 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_24) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_24 h)
  · exact transfer (q:=t8_62) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_62 h)
  · exact transfer (q:=t8_86) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_86 h)
  · exact transfer (q:=t8_53) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_53 h)
  · exact transfer (q:=t8_56) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_56 h)
  · exact transfer (q:=t8_57) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_57 h)
  · exact transfer (q:=t8_58) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_58 h)

theorem not7_25 (h : pending) : reject t7_25 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_25) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_25 h)
  · exact transfer (q:=t8_59) ![0,4,5,6,1,2,3,7] (by decide +kernel) (not8_59 h)
  · exact transfer (q:=t8_60) ![0,4,5,6,1,3,2,7] (by decide +kernel) (not8_60 h)
  · exact transfer (q:=t8_60) ![0,4,5,6,1,2,3,7] (by decide +kernel) (not8_60 h)
  · exact transfer (q:=t8_59) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_59 h)
  · exact transfer (q:=t8_60) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_60 h)
  · exact transfer (q:=t8_60) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_60 h)

theorem not7_26 (h : pending) : reject t7_26 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_26) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_26 h)
  · exact transfer (q:=t8_63) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_63 h)
  · exact transfer (q:=t8_73) ![0,1,3,2,7,4,5,6] (by decide +kernel) (not8_73 h)
  · exact transfer (q:=t8_73) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_73 h)
  · exact transfer (q:=t8_60) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_60 h)
  · exact transfer (q:=t8_61) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_61 h)
  · exact transfer (q:=t8_62) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_62 h)

theorem not7_27 (h : pending) : reject t7_27 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_27) ![0,7,1,2,3,4,5,6] (by decide +kernel) (not8_27 h)
  · exact transfer (q:=t8_64) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_64 h)
  · exact transfer (q:=t8_65) ![0,1,3,4,5,6,2,7] (by decide +kernel) (not8_65 h)
  · exact transfer (q:=t8_65) ![0,1,2,4,5,6,3,7] (by decide +kernel) (not8_65 h)
  · exact transfer (q:=t8_65) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_65 h)
  · exact transfer (q:=t8_65) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_65 h)
  · exact transfer (q:=t8_65) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_65 h)

end V13.Registry
