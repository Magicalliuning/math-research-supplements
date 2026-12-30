import ArcChecks

/-! Closed-cell tests for the 3-step prefix and 3-step tail. -/
open V13.Shell V13.ShortFan
namespace V13.Arc.D3
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem r0 : EmptyCell 3 1 3 ⟨-32768,-16384,0,32768⟩ :=
  unreachable (u:=(100000,1104352,[2124833,3316975])) (by decide +kernel)

theorem r1 : EmptyCell 3 1 3 ⟨-16384,-12288,0,8192⟩ :=
  unreachable (u:=(100000,7087482,[13932531,23523445])) (by decide +kernel)

theorem r2 : EmptyCell 3 1 3 ⟨-12288,-10240,0,4096⟩ :=
  unreachable (u:=(100000,16716949,[33939677,62270756])) (by decide +kernel)

theorem r3 : EmptyCell 3 1 3 ⟨-10240,-8192,0,4096⟩ :=
  rootReject (l:=(327472,996195,87156)) (q:=([(100000,667480487329742592,[1334961075483443456,2669921949318950912])],(499881,500000),(99317,100000),(499881,500000),(99053,100000))) (by decide +kernel) (by decide +kernel)

theorem r4 : EmptyCell 3 1 3 ⟨-12288,-10240,4096,8192⟩ :=
  unreachable (u:=(100000,12619994,[25731803,45609020])) (by decide +kernel)

theorem r7 : EmptyCell 3 1 3 ⟨-16384,-12288,8192,16384⟩ :=
  unreachable (u:=(100000,2739515,[5239506,8318353])) (by decide +kernel)

theorem r8 : EmptyCell 3 1 3 ⟨-12288,-10240,8192,12288⟩ :=
  unreachable (u:=(100000,6859278,[13228904,22045302])) (by decide +kernel)

theorem r10 : EmptyCell 3 1 3 ⟨-12288,-8192,12288,16384⟩ :=
  unreachable (u:=(100000,17407745,[30100061,49896382])) (by decide +kernel)

theorem r11 : EmptyCell 3 1 3 ⟨-8192,0,0,8192⟩ :=
  rootReject (l:=(307773,965926,258819)) (q:=([(100000,57360439714,[174348887771,65286])],(997859,1000000),(482963,500000),(23097,25000),(896873,1000000))) (by decide +kernel) (by decide +kernel)

theorem r14 : EmptyCell 3 1 3 ⟨-7168,-6144,8192,10240⟩ :=
  rootReject (l:=(306687,939693,342020)) (q:=([(100000,94678983951,[271064964415,308203624986])],(47763,50000),(946919,1000000),(949521,1000000),(941123,1000000))) (by decide +kernel) (by decide +kernel)

theorem r22 : EmptyCell 3 1 3 ⟨-6144,-4096,8192,10240⟩ :=
  rootReject (l:=(285894,939693,342020)) (q:=([(100000,73611634615,[219224768529,224019949442])],(949521,1000000),(941123,1000000),(934461,1000000),(926859,1000000))) (by decide +kernel) (by decide +kernel)

theorem r24 : EmptyCell 3 1 3 ⟨-8192,-7680,12288,13312⟩ :=
  unreachable (u:=(100000,76961129,[136119015,231744176])) (by decide +kernel)

theorem r26 : EmptyCell 3 1 3 ⟨-8192,-7168,13312,14336⟩ :=
  unreachable (u:=(100000,735554652,[1235440841,2068883345])) (by decide +kernel)

theorem r34 : EmptyCell 3 1 3 ⟨-8192,-7168,14336,16384⟩ :=
  unreachable (u:=(100000,29413353,[47484802,73930181])) (by decide +kernel)

theorem r38 : EmptyCell 3 1 3 ⟨-7168,-6144,15360,16384⟩ :=
  unreachable (u:=(100000,2132249393,[3364315024,5368879716])) (by decide +kernel)

theorem r78 : EmptyCell 3 1 3 ⟨-4096,0,8192,12288⟩ :=
  rootReject (l:=(284715,939693,342020)) (q:=([(100000,64082689378,[187938603167,200577186659])],(934461,1000000),(184249,200000),(887011,1000000),(887011,1000000))) (by decide +kernel) (by decide +kernel)

theorem r86 : EmptyCell 3 1 3 ⟨-16384,-8192,16384,32768⟩ :=
  unreachable (u:=(100000,4472207,[6873078,10120799])) (by decide +kernel)

theorem r87 : EmptyCell 3 1 3 ⟨-8192,-6144,16384,20480⟩ :=
  unreachable (u:=(100000,20491199,[30951987,46121571])) (by decide +kernel)

theorem r88 : EmptyCell 3 1 3 ⟨-6144,-5632,16384,17408⟩ :=
  unreachable (u:=(100000,102600144,[157641162,240198512])) (by decide +kernel)

theorem r90 : EmptyCell 3 1 3 ⟨-5632,-5120,16896,17408⟩ :=
  unreachable (u:=(100000,458988445,[695280587,1056570141])) (by decide +kernel)

theorem r91 : EmptyCell 3 1 3 ⟨-6144,-5120,17408,18432⟩ :=
  unreachable (u:=(100000,41521947,[61397327,88834334])) (by decide +kernel)

theorem r102 : EmptyCell 3 1 3 ⟨-6144,-4096,18432,20480⟩ :=
  unreachable (u:=(100000,45175657,[65025335,92456907])) (by decide +kernel)

theorem r103 : EmptyCell 3 1 3 ⟨-8192,-4096,20480,24576⟩ :=
  unreachable (u:=(100000,6843578,[9527312,13083742])) (by decide +kernel)

theorem r121 : EmptyCell 3 1 3 ⟨-4096,-3072,19456,20480⟩ :=
  unreachable (u:=(100000,50443511,[70581866,97384149])) (by decide +kernel)

theorem r137 : EmptyCell 3 1 3 ⟨-4096,-2048,20480,24576⟩ :=
  unreachable (u:=(100000,27297431,[37095154,50132797])) (by decide +kernel)

theorem r139 : EmptyCell 3 1 3 ⟨-2048,-1024,21504,22528⟩ :=
  unreachable (u:=(100000,21970697,[29053890,38112704])) (by decide +kernel)

theorem r141 : EmptyCell 3 1 3 ⟨-1024,0,21504,22528⟩ :=
  unreachable (u:=(100000,83377080,[110190112,144171792])) (by decide +kernel)

theorem r142 : EmptyCell 3 1 3 ⟨-2048,0,22528,24576⟩ :=
  unreachable (u:=(100000,12417800,[16107715,20836620])) (by decide +kernel)

theorem r143 : EmptyCell 3 1 3 ⟨-8192,0,24576,32768⟩ :=
  unreachable (u:=(100000,4483846,[5807398,7364545])) (by decide +kernel)

theorem r144 : EmptyCell 3 1 3 ⟨0,16384,0,16384⟩ :=
  rootReject (l:=(281250,866025,500000)) (q:=([(100000,64278369594,[155571570718,151160507181])],(23097,25000),(34641,40000),(793353,1000000),(4699,6250))) (by decide +kernel) (by decide +kernel)

theorem r154 : EmptyCell 3 1 3 ⟨0,2048,22528,24576⟩ :=
  unreachable (u:=(100000,62367657,[79801050,101634707])) (by decide +kernel)

theorem r162 : EmptyCell 3 1 3 ⟨0,8192,24576,32768⟩ :=
  unreachable (u:=(100000,21296949,[24451090,29494464])) (by decide +kernel)

theorem r165 : EmptyCell 3 1 3 ⟨12288,16384,16384,20480⟩ :=
  rootReject (l:=(285027,866025,500000)) (q:=([(100000,53994820706,[77740365543,199032864378])],(24211,31250),(395393,500000),(4699,6250),(76979,100000))) (by decide +kernel) (by decide +kernel)

theorem r167 : EmptyCell 3 1 3 ⟨8192,16384,24576,32768⟩ :=
  unreachable (u:=(100000,36853156,[40942784,47576947])) (by decide +kernel)

theorem r168 : EmptyCell 3 1 3 ⟨16384,24576,0,16384⟩ :=
  rootReject (l:=(282264,939693,342020)) (q:=([(100000,51569545782,[69553306207,184404708152])],(191511,250000),(155977,200000),(191511,250000),(748059,1000000))) (by decide +kernel) (by decide +kernel)

theorem r169 : EmptyCell 3 1 3 ⟨24576,32768,0,8192⟩ :=
  rootReject (l:=(295477,984808,173648)) (q:=([(100000,50306966572,[57595075851,164441267913])],(737277,1000000),(732647,1000000),(737277,1000000),(14389,20000))) (by decide +kernel) (by decide +kernel)

theorem r170 : EmptyCell 3 1 3 ⟨24576,32768,8192,16384⟩ :=
  rootReject (l:=(312435,939693,342020)) (q:=([(100000,51192462169,[57194640507,164877999035])],(711919,1000000),(748059,1000000),(145053,200000),(727069,1000000))) (by decide +kernel) (by decide +kernel)

theorem r171 : EmptyCell 3 1 3 ⟨16384,20480,16384,20480⟩ :=
  rootReject (l:=(282421,866025,500000)) (q:=([(100000,53314217928,[68389426277,185830380969])],(4699,6250),(76979,100000),(366657,500000),(4699,6250))) (by decide +kernel) (by decide +kernel)

theorem r173 : EmptyCell 3 1 3 ⟨20480,24576,16384,20480⟩ :=
  rootReject (l:=(287573,866025,500000)) (q:=([(100000,52867439545,[61688761392,174773052729])],(366657,500000),(4699,6250),(449,625),(11511,15625))) (by decide +kernel) (by decide +kernel)

theorem r175 : EmptyCell 3 1 3 ⟨16384,24576,24576,32768⟩ :=
  unreachable (u:=(100000,16665988,[16913473,18683303])) (by decide +kernel)

theorem r177 : EmptyCell 3 1 3 ⟨24576,28672,20480,24576⟩ :=
  unreachable (u:=(100000,16427766,[16718033,17322448])) (by decide +kernel)

theorem r178 : EmptyCell 3 1 3 ⟨28672,32768,16384,24576⟩ :=
  unreachable (u:=(100000,19311950,[17729485,18326846])) (by decide +kernel)

theorem r179 : EmptyCell 3 1 3 ⟨24576,32768,24576,32768⟩ :=
  unreachable (u:=(100000,4422956,[4299152,4349551])) (by decide +kernel)

end V13.Arc.D3
#print axioms V13.Arc.D3.r0
#print axioms V13.Arc.D3.r1
#print axioms V13.Arc.D3.r2
#print axioms V13.Arc.D3.r3
#print axioms V13.Arc.D3.r4
#print axioms V13.Arc.D3.r7
#print axioms V13.Arc.D3.r8
#print axioms V13.Arc.D3.r10
#print axioms V13.Arc.D3.r11
#print axioms V13.Arc.D3.r14
#print axioms V13.Arc.D3.r22
#print axioms V13.Arc.D3.r24
#print axioms V13.Arc.D3.r26
#print axioms V13.Arc.D3.r34
#print axioms V13.Arc.D3.r38
#print axioms V13.Arc.D3.r78
#print axioms V13.Arc.D3.r86
#print axioms V13.Arc.D3.r87
#print axioms V13.Arc.D3.r88
#print axioms V13.Arc.D3.r90
#print axioms V13.Arc.D3.r91
#print axioms V13.Arc.D3.r102
#print axioms V13.Arc.D3.r103
#print axioms V13.Arc.D3.r121
#print axioms V13.Arc.D3.r137
#print axioms V13.Arc.D3.r139
#print axioms V13.Arc.D3.r141
#print axioms V13.Arc.D3.r142
#print axioms V13.Arc.D3.r143
#print axioms V13.Arc.D3.r144
#print axioms V13.Arc.D3.r154
#print axioms V13.Arc.D3.r162
#print axioms V13.Arc.D3.r165
#print axioms V13.Arc.D3.r167
#print axioms V13.Arc.D3.r168
#print axioms V13.Arc.D3.r169
#print axioms V13.Arc.D3.r170
#print axioms V13.Arc.D3.r171
#print axioms V13.Arc.D3.r173
#print axioms V13.Arc.D3.r175
#print axioms V13.Arc.D3.r177
#print axioms V13.Arc.D3.r178
#print axioms V13.Arc.D3.r179
