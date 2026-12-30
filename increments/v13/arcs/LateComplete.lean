import ArcTurn
import LateGeo
import LateRegion0
import LateRegion1
import LateRegion2

/-! All 54 closed cells meet along included boundaries. -/
open V13.ShortFan
namespace V13.Arc.Late

set_option maxRecDepth 8500
set_option maxHeartbeats 5000000
theorem full : EmptyCell 4 0 3 (lateBox (-4096)) :=
  (splitX (splitY (splitX (splitY r0 (splitX (splitY r1 (splitX (splitY r2 (splitX r3 r4)) r5)) r6)) r7) (splitX (splitY (splitX (splitY (splitX (splitY (splitX (splitY r8 r9) r10) r11) (splitY r12 r13)) (splitX (splitY r14 r15) r16)) (splitY (splitX r17 r18) (splitX r19 r20))) (splitX r21 (splitY (splitX r22 r23) r24))) (splitY (splitX (splitY (splitX r25 r26) (splitX r27 r28)) (splitY r29 (splitX r30 r31))) (splitX (splitY r32 r33) (splitY r34 r35))))) (splitY (splitX r36 (splitY r37 (splitX r38 (splitY r39 r40)))) (splitX (splitY (splitX (splitY r41 r42) (splitY r43 (splitX r44 r45))) (splitX (splitY (splitX r46 r47) r48) r49)) (splitY (splitX (splitY r50 r51) r52) r53))))

end V13.Arc.Late
#print axioms V13.Arc.Late.full
