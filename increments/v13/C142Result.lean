import C142X00
import C142X01
import C142X02
import C142X03
import C142X04
import TreeWords

namespace V13.Registry.C142
open V13.Gram

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
theorem checkCase : rejected 0 arrows := by
  refine V13.Gram.single 0 arrows d0 ?_
  · exact Table.cover0 (fun s => positiveGiven 0 arrows (prod (d0,characteristic s)))
      v0_00 v0_01 v0_02 v0_03 v0_04 v0_05 v0_06
      v0_07 v0_08 v0_09 v0_10 v0_11 v0_12 v0_13
      v0_14 v0_15 v0_16 v0_17 v0_18 v0_19 v0_20
      v0_21 v0_22 v0_23 v0_24 v0_25 v0_26 v0_27
      v0_28 v0_29 v0_30 v0_31 v0_32 v0_33 v0_34
      v0_35 v0_36 v0_37 v0_38 v0_39 v0_40 v0_41
      v0_42 v0_43 v0_44 v0_45 v0_46 v0_47 v0_48
      v0_49 v0_50 v0_51 v0_52 v0_53 v0_54 v0_55

theorem doneCase : reject t9_142 := viaGram _ checkCase

end V13.Registry.C142
#print axioms V13.Registry.C142.doneCase
