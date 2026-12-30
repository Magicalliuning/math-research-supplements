import OrderedPairs
import Rows6L00
import Rows6L01
import Rows6L02
import Rows6L03
import Rows6L04
import Rows6L05
import Rows6L06
import Rows6L07
import Rows6L08
import Rows6L09

noncomputable section
namespace V13.Cases
open Gram
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem p6_56 : ban (extra wp6 0 5 6 (chain 6)) := by
  apply split _ wp6_56 2
  apply byPairs
  · exact p6_56_01
  · exact p6_56_02
  · exact p6_56_03
  · exact p6_56_04
  · exact p6_56_05
  · exact p6_56_06
  · exact p6_56_07
  · exact p6_56_12
  · exact p6_56_13
  · exact p6_56_14
  · exact p6_56_15
  · exact p6_56_16
  · exact p6_56_17
  · exact p6_56_23
  · exact p6_56_24
  · exact p6_56_25
  · exact p6_56_26
  · exact p6_56_27
  · exact p6_56_34
  · exact p6_56_35
  · exact p6_56_36
  · exact p6_56_37
  · exact p6_56_45
  · exact p6_56_46
  · exact p6_56_47
  · exact p6_56_56
  · exact p6_56_57
  · exact p6_56_67

theorem p6_57 : ban (extra wp6 0 5 7 (chain 6)) := by
  apply split _ wp6_57 2
  apply byPairs
  · exact p6_57_01
  · exact p6_57_02
  · exact p6_57_03
  · exact p6_57_04
  · exact p6_57_05
  · exact p6_57_06
  · exact p6_57_07
  · exact p6_57_12
  · exact p6_57_13
  · exact p6_57_14
  · exact p6_57_15
  · exact p6_57_16
  · exact p6_57_17
  · exact p6_57_23
  · exact p6_57_24
  · exact p6_57_25
  · exact p6_57_26
  · exact p6_57_27
  · exact p6_57_34
  · exact p6_57_35
  · exact p6_57_36
  · exact p6_57_37
  · exact p6_57_45
  · exact p6_57_46
  · exact p6_57_47
  · exact p6_57_56
  · exact p6_57_57
  · exact p6_57_67

theorem p6_67 : ban (extra wp6 0 6 7 (chain 6)) := by
  apply split _ wp6_67 2
  apply byPairs
  · exact p6_67_01
  · exact p6_67_02
  · exact p6_67_03
  · exact p6_67_04
  · exact p6_67_05
  · exact p6_67_06
  · exact p6_67_07
  · exact p6_67_12
  · exact p6_67_13
  · exact p6_67_14
  · exact p6_67_15
  · exact p6_67_16
  · exact p6_67_17
  · exact p6_67_23
  · exact p6_67_24
  · exact p6_67_25
  · exact p6_67_26
  · exact p6_67_27
  · exact p6_67_34
  · exact p6_67_35
  · exact p6_67_36
  · exact p6_67_37
  · exact p6_67_45
  · exact p6_67_46
  · exact p6_67_47
  · exact p6_67_56
  · exact p6_67_57
  · exact p6_67_67

theorem p6 : ban (chain 6) := by
  apply split _ wp6 0
  apply byPairs
  · exact p6_01
  · exact p6_02
  · exact p6_03
  · exact p6_04
  · exact p6_05
  · exact p6_06
  · exact p6_07
  · exact p6_12
  · exact p6_13
  · exact p6_14
  · exact p6_15
  · exact p6_16
  · exact p6_17
  · exact p6_23
  · exact p6_24
  · exact p6_25
  · exact p6_26
  · exact p6_27
  · exact p6_34
  · exact p6_35
  · exact p6_36
  · exact p6_37
  · exact p6_45
  · exact p6_46
  · exact p6_47
  · exact p6_56
  · exact p6_57
  · exact p6_67

end V13.Cases
