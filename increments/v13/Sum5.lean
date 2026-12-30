import OrderedPairs
import Rows5L00
import Rows5L01
import Rows5L02
import Rows5L03
import Rows5L04
import Rows5L05
import Rows5L06
import Rows5L07
import Rows5L08
import Rows5L09

noncomputable section
namespace V13.Cases
open Gram
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem p5_56 : ban (extra wp5 0 5 6 (chain 5)) := by
  apply split _ wp5_56 2
  apply byPairs
  · exact p5_56_01
  · exact p5_56_02
  · exact p5_56_03
  · exact p5_56_04
  · exact p5_56_05
  · exact p5_56_06
  · exact p5_56_07
  · exact p5_56_12
  · exact p5_56_13
  · exact p5_56_14
  · exact p5_56_15
  · exact p5_56_16
  · exact p5_56_17
  · exact p5_56_23
  · exact p5_56_24
  · exact p5_56_25
  · exact p5_56_26
  · exact p5_56_27
  · exact p5_56_34
  · exact p5_56_35
  · exact p5_56_36
  · exact p5_56_37
  · exact p5_56_45
  · exact p5_56_46
  · exact p5_56_47
  · exact p5_56_56
  · exact p5_56_57
  · exact p5_56_67

theorem p5_57 : ban (extra wp5 0 5 7 (chain 5)) := by
  apply split _ wp5_57 2
  apply byPairs
  · exact p5_57_01
  · exact p5_57_02
  · exact p5_57_03
  · exact p5_57_04
  · exact p5_57_05
  · exact p5_57_06
  · exact p5_57_07
  · exact p5_57_12
  · exact p5_57_13
  · exact p5_57_14
  · exact p5_57_15
  · exact p5_57_16
  · exact p5_57_17
  · exact p5_57_23
  · exact p5_57_24
  · exact p5_57_25
  · exact p5_57_26
  · exact p5_57_27
  · exact p5_57_34
  · exact p5_57_35
  · exact p5_57_36
  · exact p5_57_37
  · exact p5_57_45
  · exact p5_57_46
  · exact p5_57_47
  · exact p5_57_56
  · exact p5_57_57
  · exact p5_57_67

theorem p5_67 : ban (extra wp5 0 6 7 (chain 5)) := by
  apply split _ wp5_67 2
  apply byPairs
  · exact p5_67_01
  · exact p5_67_02
  · exact p5_67_03
  · exact p5_67_04
  · exact p5_67_05
  · exact p5_67_06
  · exact p5_67_07
  · exact p5_67_12
  · exact p5_67_13
  · exact p5_67_14
  · exact p5_67_15
  · exact p5_67_16
  · exact p5_67_17
  · exact p5_67_23
  · exact p5_67_24
  · exact p5_67_25
  · exact p5_67_26
  · exact p5_67_27
  · exact p5_67_34
  · exact p5_67_35
  · exact p5_67_36
  · exact p5_67_37
  · exact p5_67_45
  · exact p5_67_46
  · exact p5_67_47
  · exact p5_67_56
  · exact p5_67_57
  · exact p5_67_67

theorem p5 : ban (chain 5) := by
  apply split _ wp5 0
  apply byPairs
  · exact p5_01
  · exact p5_02
  · exact p5_03
  · exact p5_04
  · exact p5_05
  · exact p5_06
  · exact p5_07
  · exact p5_12
  · exact p5_13
  · exact p5_14
  · exact p5_15
  · exact p5_16
  · exact p5_17
  · exact p5_23
  · exact p5_24
  · exact p5_25
  · exact p5_26
  · exact p5_27
  · exact p5_34
  · exact p5_35
  · exact p5_36
  · exact p5_37
  · exact p5_45
  · exact p5_46
  · exact p5_47
  · exact p5_56
  · exact p5_57
  · exact p5_67

end V13.Cases
