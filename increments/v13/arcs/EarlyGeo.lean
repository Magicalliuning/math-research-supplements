import ArcChecks

/-! Closed-cell tests for the 3-step prefix and 4-step tail. -/
open V13.Shell V13.ShortFan
namespace V13.Arc.Early
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem r0 : EmptyCell 3 0 4 ⟨-32768,-18432,0,16384⟩ :=
  unreachable (u:=(100000,1182456,[2149258,3178157])) (by decide +kernel)

theorem r1 : EmptyCell 3 0 4 ⟨-18432,-11264,0,8192⟩ :=
  unreachable (u:=(100000,7820534,[15883535,27449568])) (by decide +kernel)

theorem r2 : EmptyCell 3 0 4 ⟨-11264,-9472,0,2048⟩ :=
  unreachable (u:=(100000,28378844,[57421206,108622908])) (by decide +kernel)

theorem r3 : EmptyCell 3 0 4 ⟨-9472,-7680,0,2048⟩ :=
  rootReject (l:=(293386,997564,69756)) (q:=([(100000,362506381838,[812296829074,1429009318109]),(100000,152125209167,[403762161206,543405859489])],(999903,1000000),(998401,1000000),(999903,1000000),(997817,1000000))) (by decide +kernel) (by decide +kernel)

theorem r4 : EmptyCell 3 0 4 ⟨-11264,-9472,2048,4096⟩ :=
  unreachable (u:=(100000,26353681,[53096556,100255490])) (by decide +kernel)

theorem r5 : EmptyCell 3 0 4 ⟨-9472,-7680,2048,4096⟩ :=
  rootReject (l:=(307809,997564,69756)) (q:=([(100000,360240674091,[810210809512,1418612698589]),(100000,152121071346,[403755235916,543385771091])],(998401,1000000),(199087,200000),(997817,1000000),(49687,50000))) (by decide +kernel) (by decide +kernel)

theorem r6 : EmptyCell 3 0 4 ⟨-7680,-4096,0,4096⟩ :=
  rootReject (l:=(257414,997564,69756)) (q:=([(100000,137259476429,[342636747099,515233062936]),(100000,55666843895,[206887240936,58647143418])],(999903,1000000),(49687,50000),(999903,1000000),(15397,15625))) (by decide +kernel) (by decide +kernel)

theorem r7 : EmptyCell 3 0 4 ⟨-11264,-9472,4096,6144⟩ :=
  unreachable (u:=(100000,21941493,[43846323,82080215])) (by decide +kernel)

theorem r8 : EmptyCell 3 0 4 ⟨-9472,-7680,4096,6144⟩ :=
  rootReject (l:=(327317,990268,139173)) (q:=([(100000,354899435773,[805073687324,1394020659035]),(100000,157844702886,[413822250732,570369128496])],(198801,200000),(989791,1000000),(992083,1000000),(197353,200000))) (by decide +kernel) (by decide +kernel)

theorem r9 : EmptyCell 3 0 4 ⟨-11264,-9472,6144,8192⟩ :=
  unreachable (u:=(100000,16355216,[32446764,59121067])) (by decide +kernel)

theorem r10 : EmptyCell 3 0 4 ⟨-9472,-8576,6144,7168⟩ :=
  unreachable (u:=(100000,38948929,[78359674,151671982])) (by decide +kernel)

theorem r11 : EmptyCell 3 0 4 ⟨-8576,-7680,6144,7168⟩ :=
  rootReject (l:=(317979,990268,139173)) (q:=([(100000,349967381267,[799951300797,1371285976885]),(100000,157855396884,[413849362280,570408917958])],(988431,1000000),(49303,50000),(197353,200000),(49209,50000))) (by decide +kernel) (by decide +kernel)

theorem r12 : EmptyCell 3 0 4 ⟨-9472,-8576,7168,8192⟩ :=
  unreachable (u:=(100000,35975126,[72495068,137545007])) (by decide +kernel)

theorem r14 : EmptyCell 3 0 4 ⟨-7680,-4096,4096,8192⟩ :=
  rootReject (l:=(308144,978148,207912)) (q:=([(100000,134666201478,[355752557865,483205861731]),(100000,65389407030,[215478754624,151844440188])],(990233,1000000),(30593,31250),(980271,1000000),(241383,250000))) (by decide +kernel) (by decide +kernel)

theorem r15 : EmptyCell 3 0 4 ⟨-18432,-11264,8192,16384⟩ :=
  unreachable (u:=(100000,4148612,[7946588,12634629])) (by decide +kernel)

theorem r16 : EmptyCell 3 0 4 ⟨-11264,-9472,8192,10240⟩ :=
  unreachable (u:=(100000,11791269,[22673813,39866620])) (by decide +kernel)

theorem r17 : EmptyCell 3 0 4 ⟨-9472,-8576,8192,9216⟩ :=
  unreachable (u:=(100000,30938579,[61590019,114744752])) (by decide +kernel)

theorem r19 : EmptyCell 3 0 4 ⟨-9472,-8576,9216,10240⟩ :=
  unreachable (u:=(100000,25644223,[49955005,90511890])) (by decide +kernel)

theorem r21 : EmptyCell 3 0 4 ⟨-11264,-9472,10240,12288⟩ :=
  unreachable (u:=(100000,8848469,[15996812,26945804])) (by decide +kernel)

theorem r24 : EmptyCell 3 0 4 ⟨-7680,-5888,8192,9216⟩ :=
  rootReject (l:=(325107,978148,207912)) (q:=([(100000,169837723752,[418181316041,557125397798]),(100000,78114225960,[245823892147,207269162350])],(30593,31250),(488263,500000),(194669,200000),(970779,1000000))) (by decide +kernel) (by decide +kernel)

theorem r27 : EmptyCell 3 0 4 ⟨-6784,-5888,9216,10240⟩ :=
  rootReject (l:=(318877,961262,275637)) (q:=([(100000,171490413560,[426140798024,560343122246]),(100000,88336938943,[256273343760,262049817965])],(970597,1000000),(968169,1000000),(967333,1000000),(241231,250000))) (by decide +kernel) (by decide +kernel)

theorem r28 : EmptyCell 3 0 4 ⟨-5888,-4096,8192,10240⟩ :=
  rootReject (l:=(307161,978148,207912)) (q:=([(100000,133413957999,[342706870737,403887719097]),(100000,65388350553,[215475655812,151840997430])],(194669,200000),(193699,200000),(241383,250000),(96107,100000))) (by decide +kernel) (by decide +kernel)

theorem r43 : EmptyCell 3 0 4 ⟨-11264,-7680,12288,16384⟩ :=
  unreachable (u:=(100000,63008016,[110570592,188331431])) (by decide +kernel)

theorem r64 : EmptyCell 3 0 4 ⟨-7680,-6784,14336,15360⟩ :=
  unreachable (u:=(100000,179493292,[292553459,482996856])) (by decide +kernel)

theorem r67 : EmptyCell 3 0 4 ⟨-7680,-6784,15360,16384⟩ :=
  unreachable (u:=(100000,24572672,[38284830,57929065])) (by decide +kernel)

theorem r78 : EmptyCell 3 0 4 ⟨-32768,-18432,16384,32768⟩ :=
  unreachable (u:=(100000,876298,[1369555,1875318])) (by decide +kernel)

theorem r79 : EmptyCell 3 0 4 ⟨-18432,-11264,16384,24576⟩ :=
  unreachable (u:=(100000,1953926,[3225669,4627023])) (by decide +kernel)

theorem r80 : EmptyCell 3 0 4 ⟨-11264,-7680,16384,20480⟩ :=
  unreachable (u:=(100000,5960211,[9132880,13564665])) (by decide +kernel)

theorem r81 : EmptyCell 3 0 4 ⟨-7680,-5888,16384,18432⟩ :=
  unreachable (u:=(100000,34101270,[51799757,77071955])) (by decide +kernel)

theorem r85 : EmptyCell 3 0 4 ⟨-5888,-4992,17408,18432⟩ :=
  unreachable (u:=(100000,61362081,[91050855,131840518])) (by decide +kernel)

theorem r87 : EmptyCell 3 0 4 ⟨-7680,-4096,18432,20480⟩ :=
  unreachable (u:=(100000,43950843,[63326551,90294164])) (by decide +kernel)

theorem r88 : EmptyCell 3 0 4 ⟨-11264,-4096,20480,24576⟩ :=
  unreachable (u:=(100000,6743521,[9492547,13046457])) (by decide +kernel)

theorem r89 : EmptyCell 3 0 4 ⟨-18432,-4096,24576,32768⟩ :=
  unreachable (u:=(100000,2274019,[3137239,4096194])) (by decide +kernel)

theorem r90 : EmptyCell 3 0 4 ⟨-4096,10240,0,8192⟩ :=
  rootReject (l:=(234546,978148,207912)) (q:=([(100000,100001531147,[34534,83825]),(100000,55919281337,[178829304579,25439])],(999123,1000000),(241383,250000),(832921,1000000),(860137,1000000))) (by decide +kernel) (by decide +kernel)

theorem r91 : EmptyCell 3 0 4 ⟨-4096,3072,8192,12288⟩ :=
  rootReject (l:=(311783,961262,275637)) (q:=([(100000,96126200706,[281550900470,301549012957]),(100000,61845914843,[192252400201,171379417590])],(240451,250000),(953649,1000000),(903999,1000000),(456747,500000))) (by decide +kernel) (by decide +kernel)

theorem r100 : EmptyCell 3 0 4 ⟨-512,3072,12288,14336⟩ :=
  rootReject (l:=(304288,939693,342020)) (q:=([(100000,94657325011,[275393085772,280217091343]),(100000,66172917889,[172963106652,210098123038])],(29071,31250),(185967,200000),(226931,250000),(910547,1000000))) (by decide +kernel) (by decide +kernel)

theorem r102 : EmptyCell 3 0 4 ⟨3072,10240,8192,12288⟩ :=
  rootReject (l:=(238259,939693,342020)) (q:=([(100000,87046088626,[240845007582,296993767714]),(100000,55210769362,[133287125835,211373274810])],(448971,500000),(226931,250000),(21139,25000),(173273,200000))) (by decide +kernel) (by decide +kernel)

theorem r104 : EmptyCell 3 0 4 ⟨6656,10240,12288,16384⟩ :=
  rootReject (l:=(289317,882948,469472)) (q:=([(100000,76844628671,[212502789746,262365191874]),(100000,55306724703,[100162001253,219251861373])],(872167,1000000),(55173,62500),(426041,500000),(27063,31250))) (by decide +kernel) (by decide +kernel)

theorem r105 : EmptyCell 3 0 4 ⟨10240,24576,0,8192⟩ :=
  rootReject (l:=(300664,978148,207912)) (q:=([(100000,70004092342,[173932227076,242346183399]),(100000,50852115540,[88260015352,199854096305])],(832921,1000000),(860137,1000000),(832921,1000000),(164403,200000))) (by decide +kernel) (by decide +kernel)

theorem r106 : EmptyCell 3 0 4 ⟨10240,17408,8192,12288⟩ :=
  rootReject (l:=(258323,913545,406737)) (q:=([(100000,68696766077,[181872473406,245988381590]),(100000,53068195127,[85545148669,204283075815])],(838023,1000000),(859307,1000000),(405737,500000),(831407,1000000))) (by decide +kernel) (by decide +kernel)

theorem r107 : EmptyCell 3 0 4 ⟨10240,13824,12288,16384⟩ :=
  rootReject (l:=(280231,848048,529919)) (q:=([(100000,68791580797,[183101408129,245047651084]),(100000,55006536845,[83486629000,207233989159])],(844691,1000000),(17179,20000),(414161,500000),(211009,250000))) (by decide +kernel) (by decide +kernel)

theorem r109 : EmptyCell 3 0 4 ⟨17408,24576,8192,12288⟩ :=
  rootReject (l:=(300122,913545,406737)) (q:=([(100000,59148278784,[160197853463,206909772027]),(100000,52119043564,[67173784116,182118005558])],(405737,500000),(831407,1000000),(410141,500000),(814247,1000000))) (by decide +kernel) (by decide +kernel)

theorem r138 : EmptyCell 3 0 4 ⟨-4096,-2304,20480,22528⟩ :=
  unreachable (u:=(100000,21246328,[28880997,38918055])) (by decide +kernel)

theorem r139 : EmptyCell 3 0 4 ⟨-2304,-1408,20480,21504⟩ :=
  unreachable (u:=(100000,207761823,[283912936,385077892])) (by decide +kernel)

theorem r141 : EmptyCell 3 0 4 ⟨-2304,-512,21504,22528⟩ :=
  unreachable (u:=(100000,31358539,[41464396,54329578])) (by decide +kernel)

theorem r142 : EmptyCell 3 0 4 ⟨-4096,-512,22528,24576⟩ :=
  unreachable (u:=(100000,9728650,[12763812,16665050])) (by decide +kernel)

theorem r145 : EmptyCell 3 0 4 ⟨-512,384,21504,22528⟩ :=
  unreachable (u:=(100000,65947174875,[87351269091,115661955307])) (by decide +kernel)

theorem r149 : EmptyCell 3 0 4 ⟨-512,1280,22528,24576⟩ :=
  unreachable (u:=(100000,26427878,[33922491,43273610])) (by decide +kernel)

theorem r151 : EmptyCell 3 0 4 ⟨1280,3072,23552,24576⟩ :=
  unreachable (u:=(100000,18784185,[23508818,29302459])) (by decide +kernel)

theorem r161 : EmptyCell 3 0 4 ⟨3072,4864,23552,24576⟩ :=
  unreachable (u:=(100000,49438224,[60975008,75047807])) (by decide +kernel)

theorem r167 : EmptyCell 3 0 4 ⟨-4096,10240,24576,32768⟩ :=
  unreachable (u:=(100000,23966912,[27061601,32140356])) (by decide +kernel)

theorem r182 : EmptyCell 3 0 4 ⟨17408,20992,22528,24576⟩ :=
  unreachable (u:=(100000,209950286414,[230354077221,253105924846])) (by decide +kernel)

theorem r184 : EmptyCell 3 0 4 ⟨22784,24576,20480,22528⟩ :=
  unreachable (u:=(100000,40195849,[42064136,44697945])) (by decide +kernel)

theorem r185 : EmptyCell 3 0 4 ⟨20992,24576,22528,24576⟩ :=
  unreachable (u:=(100000,19366461,[20131390,21369765])) (by decide +kernel)

theorem r186 : EmptyCell 3 0 4 ⟨10240,24576,24576,32768⟩ :=
  unreachable (u:=(100000,32305116,[34878822,40830285])) (by decide +kernel)

end V13.Arc.Early
#print axioms V13.Arc.Early.r0
#print axioms V13.Arc.Early.r1
#print axioms V13.Arc.Early.r2
#print axioms V13.Arc.Early.r3
#print axioms V13.Arc.Early.r4
#print axioms V13.Arc.Early.r5
#print axioms V13.Arc.Early.r6
#print axioms V13.Arc.Early.r7
#print axioms V13.Arc.Early.r8
#print axioms V13.Arc.Early.r9
#print axioms V13.Arc.Early.r10
#print axioms V13.Arc.Early.r11
#print axioms V13.Arc.Early.r12
#print axioms V13.Arc.Early.r14
#print axioms V13.Arc.Early.r15
#print axioms V13.Arc.Early.r16
#print axioms V13.Arc.Early.r17
#print axioms V13.Arc.Early.r19
#print axioms V13.Arc.Early.r21
#print axioms V13.Arc.Early.r24
#print axioms V13.Arc.Early.r27
#print axioms V13.Arc.Early.r28
#print axioms V13.Arc.Early.r43
#print axioms V13.Arc.Early.r64
#print axioms V13.Arc.Early.r67
#print axioms V13.Arc.Early.r78
#print axioms V13.Arc.Early.r79
#print axioms V13.Arc.Early.r80
#print axioms V13.Arc.Early.r81
#print axioms V13.Arc.Early.r85
#print axioms V13.Arc.Early.r87
#print axioms V13.Arc.Early.r88
#print axioms V13.Arc.Early.r89
#print axioms V13.Arc.Early.r90
#print axioms V13.Arc.Early.r91
#print axioms V13.Arc.Early.r100
#print axioms V13.Arc.Early.r102
#print axioms V13.Arc.Early.r104
#print axioms V13.Arc.Early.r105
#print axioms V13.Arc.Early.r106
#print axioms V13.Arc.Early.r107
#print axioms V13.Arc.Early.r109
#print axioms V13.Arc.Early.r138
#print axioms V13.Arc.Early.r139
#print axioms V13.Arc.Early.r141
#print axioms V13.Arc.Early.r142
#print axioms V13.Arc.Early.r145
#print axioms V13.Arc.Early.r149
#print axioms V13.Arc.Early.r151
#print axioms V13.Arc.Early.r161
#print axioms V13.Arc.Early.r167
#print axioms V13.Arc.Early.r182
#print axioms V13.Arc.Early.r184
#print axioms V13.Arc.Early.r185
#print axioms V13.Arc.Early.r186
