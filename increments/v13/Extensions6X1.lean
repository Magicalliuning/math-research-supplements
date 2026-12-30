import Extensions7X0
import Extensions7X1
import Extensions7X2
import Extensions7X3

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not6_14 (h : pending) : reject t6_14 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_14) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_14 h)
  · exact transfer (q:=t7_30) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_30 h)
  · exact transfer (q:=t7_38) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_38 h)
  · exact transfer (q:=t7_33) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_33 h)
  · exact transfer (q:=t7_34) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_34 h)
  · exact transfer (q:=t7_35) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_35 h)

theorem not6_15 (h : pending) : reject t6_15 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_15) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_15 h)
  · exact transfer (q:=t7_31) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_31 h)
  · exact transfer (q:=t7_37) ![0,1,4,5,2,3,6] (by decide +kernel) (not7_37 h)
  · exact transfer (q:=t7_38) ![0,1,4,5,2,3,6] (by decide +kernel) (not7_38 h)
  · exact transfer (q:=t7_37) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_37 h)
  · exact transfer (q:=t7_38) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_38 h)

theorem not6_16 (h : pending) : reject t6_16 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_16) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_16 h)
  · exact transfer (q:=t7_32) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_32 h)
  · exact transfer (q:=t7_39) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_39 h)
  · exact transfer (q:=t7_40) ![0,1,2,4,5,3,6] (by decide +kernel) (not7_40 h)
  · exact transfer (q:=t7_40) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_40 h)
  · exact transfer (q:=t7_40) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_40 h)

theorem not6_17 (h : pending) : reject t6_17 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_17) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_17 h)
  · exact transfer (q:=t7_33) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_33 h)
  · exact transfer (q:=t7_40) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_40 h)
  · exact transfer (q:=t7_43) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_43 h)
  · exact transfer (q:=t7_41) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_41 h)
  · exact transfer (q:=t7_42) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_42 h)

theorem not6_18 (h : pending) : reject t6_18 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_18) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_18 h)
  · exact transfer (q:=t7_34) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_34 h)
  · exact transfer (q:=t7_41) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_41 h)
  · exact transfer (q:=t7_44) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_44 h)
  · exact transfer (q:=t7_45) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_45 h)
  · exact transfer (q:=t7_45) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_45 h)

theorem not6_19 (h : pending) : reject t6_19 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_19) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_19 h)
  · exact transfer (q:=t7_35) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_35 h)
  · exact transfer (q:=t7_42) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_42 h)
  · exact transfer (q:=t7_45) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_45 h)
  · exact transfer (q:=t7_46) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_46 h)
  · exact transfer (q:=t7_47) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_47 h)

end V13.Registry
