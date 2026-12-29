import C210X00
import C210X01
import C210X02
import C210X03
import C210X04
import C210X05
import C210X06
import C210X07
import C210X08
import C210X09
import C210X10
import C210X11
import C210X12
import TreeWords

namespace V13.Registry.C210
open V13.Gram

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
theorem checkCase : rejected 0 arrows := by
  refine V13.Gram.double 0 1 arrows d0 d1 t H0 H1 vSum ?_ ?_
  · exact Table.cover0 (fun s => positiveGiven 0 arrows (baseTest d0 t H0 s))
      v0_00 v0_01 v0_02 v0_03 v0_04 v0_05 v0_06
      v0_07 v0_08 v0_09 v0_10 v0_11 v0_12 v0_13
      v0_14 v0_15 v0_16 v0_17 v0_18 v0_19 v0_20
      v0_21 v0_22 v0_23 v0_24 v0_25 v0_26 v0_27
      v0_28 v0_29 v0_30 v0_31 v0_32 v0_33 v0_34
      v0_35 v0_36 v0_37 v0_38 v0_39 v0_40 v0_41
      v0_42 v0_43 v0_44 v0_45 v0_46 v0_47 v0_48
      v0_49 v0_50 v0_51 v0_52 v0_53 v0_54 v0_55
  · exact Table.cover1 (fun s => positiveGiven 0 arrows (baseTest d1 (-t) H1 s))
      v1_00 v1_01 v1_02 v1_03 v1_04 v1_05 v1_06
      v1_07 v1_08 v1_09 v1_10 v1_11 v1_12 v1_13
      v1_14 v1_15 v1_16 v1_17 v1_18 v1_19 v1_20
      v1_21 v1_22 v1_23 v1_24 v1_25 v1_26 v1_27
      v1_28 v1_29 v1_30 v1_31 v1_32 v1_33 v1_34
      v1_35 v1_36 v1_37 v1_38 v1_39 v1_40 v1_41
      v1_42 v1_43 v1_44 v1_45 v1_46 v1_47 v1_48
      v1_49 v1_50 v1_51 v1_52 v1_53 v1_54 v1_55

theorem doneCase : reject t9_210 := viaGram _ checkCase

end V13.Registry.C210
#print axioms V13.Registry.C210.doneCase
