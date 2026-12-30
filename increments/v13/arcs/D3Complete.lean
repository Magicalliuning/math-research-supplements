import D3Geo
import D3Region0
import D3Region1
import D3Region2
import D3Region3
import D3Region4
import D3Region5
import D3Region6
import D3Region7
import D3Region8
import D3Region9
import D3Region10
import D3Region11
import D3Region12
import D3Region13
import D3Region14
import D3Region15
import D3Region16
import D3Region17
import D3Region18
import D3Region19
import D3Region20
import D3Region21
import D3Region22

/-! All 180 closed cells meet along included boundaries. -/
open V13.ShortFan
namespace V13.Arc.D3

set_option maxRecDepth 8500
set_option maxHeartbeats 5000000
theorem full : EmptyCell 3 1 3 domain :=
  (splitX (splitX r0 (splitY (splitX (splitY (splitX r1 (splitY (splitX r2 r3) (splitX r4 (splitY r5 r6)))) (splitX r7 (splitY (splitX r8 r9) r10))) (splitY r11 (splitX (splitY (splitX (splitY (splitX (splitY r12 r13) r14) (splitX (splitY (splitX r15 r16) (splitX r17 r18)) (splitY r19 (splitX r20 r21)))) (splitY r22 r23)) (splitX (splitY (splitX (splitY (splitX r24 r25) r26) (splitY (splitX (splitY r27 r28) (splitY r29 r30)) (splitX r31 (splitY r32 r33)))) (splitX r34 (splitY (splitX r35 (splitY r36 r37)) r38))) (splitY (splitX (splitY (splitX (splitY r39 r40) r41) (splitX (splitY (splitX r42 r43) (splitX r44 r45)) (splitY r46 (splitX r47 r48)))) (splitY r49 r50)) (splitX (splitY (splitX (splitY (splitX r51 r52) (splitX r53 r54)) (splitY (splitX r55 r56) (splitX r57 r58))) (splitX (splitY r59 r60) (splitY (splitX r61 r62) (splitX r63 r64)))) (splitY (splitX (splitY r65 (splitX r66 r67)) (splitY r68 r69)) (splitX (splitY (splitX r70 r71) (splitX r72 r73)) (splitY (splitX r74 r75) (splitX r76 r77)))))))) (splitY r78 (splitX (splitY r79 (splitX (splitY r80 (splitX (splitY r81 r82) r83)) r84)) r85))))) (splitX r86 (splitY (splitX (splitY (splitX r87 (splitY (splitX (splitY (splitX r88 (splitY r89 r90)) r91) (splitY (splitX (splitY (splitX r92 r93) r94) (splitY (splitX r95 r96) (splitX r97 r98))) (splitX r99 (splitY r100 r101)))) r102)) r103) (splitY (splitX (splitY (splitX (splitY (splitX (splitY r104 r105) (splitY r106 r107)) (splitX (splitY r108 r109) (splitY r110 r111))) (splitY (splitX (splitY r112 r113) r114) (splitX (splitY r115 r116) r117))) (splitX (splitY (splitX r118 (splitY r119 r120)) r121) (splitY (splitX (splitY r122 r123) (splitY r124 r125)) (splitX r126 r127)))) (splitY (splitX (splitY r128 r129) r130) (splitX (splitY (splitX r131 r132) (splitX r133 r134)) (splitY r135 r136)))) (splitX r137 (splitY (splitX (splitY r138 r139) (splitY r140 r141)) r142)))) r143)))) (splitX (splitY r144 (splitX (splitY (splitX (splitY (splitX (splitY r145 (splitX (splitY r146 r147) r148)) r149) (splitX (splitY (splitX (splitY r150 r151) (splitY r152 r153)) r154) (splitY r155 (splitX r156 r157)))) (splitY r158 (splitX (splitY r159 r160) r161))) r162) (splitY (splitX (splitY r163 r164) (splitY r165 r166)) r167))) (splitY (splitX r168 (splitY r169 r170)) (splitX (splitY (splitX (splitY r171 r172) (splitY r173 r174)) r175) (splitY (splitX (splitY r176 r177) r178) r179)))))

end V13.Arc.D3
#print axioms V13.Arc.D3.full
