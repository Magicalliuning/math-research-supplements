import PackedPrice
namespace DelacorteRadialBound.Pack.Root61x25t39
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 23
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[6216,6536,6636,7064,6696,7884,5060,7992,5032,8264,4764,12180,4568,6612,9300,9600,4568,12644,5060,12992,5224,7924,4176,19092,7600,8064,9200,17020,5032,27244,5360,12992,7792,6984,8196,26460,6216,7476,7708,18944,6216,20128,6216,8772,16872,6808,6216,28420,5060,4744,7708,9248,6216,18796,8052,19388,7992,7512,6216,34692,6216,7648,17612,12992]
private def cols : Array ℤ := #[0,0,1424,(-56),(-56),0,0,0,0,(-8),(-2584),(-3736),(-3736),0,0,0,1528,(-2568),(-4680),(-5576),(-5576),(-4680),(-2584),0,(-40),(-3736),(-5576),(-6088),(-6088),(-5576),(-3736),(-24),(-24),(-3736),(-5576),(-6088),(-6088),(-5576),(-3736),0,1448,(-2584),(-4680),(-5576),(-5576),(-4680),(-2584),0,0,0,(-2584),(-3736),(-3736),(-2552),0,0,0,0,0,(-40),0,0,0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,some (1,5),none,none,some (2,7),none,none,some (1,6),some (6,1),none,some (5,7),none,some (7,5),none,none,none,some (7,1),some (4,7),none,some (6,6),some (6,7),none,some (7,7),none,some (0,5),none,none,none,some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,some (6,0),none,none,some (0,7),none,none,none,none,none,some (0,1),none,some (1,0),none,none,none,some (0,0),none,none,some (0,6),some (7,2)]
private def emptySeats : Array Bool := #[false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[],#[3],#[4],#[],#[6],#[1,7],#[],#[],#[10],#[],#[12],#[],#[1,14],#[4,15],#[16],#[],#[],#[6,19],#[],#[],#[21],#[],#[22],#[],#[4],#[10],#[1],#[],#[],#[12],#[6],#[],#[],#[],#[],#[4,15],#[],#[16],#[],#[],#[1],#[3,18],#[10],#[6,19],#[],#[],#[4],#[],#[12],#[21],#[],#[],#[],#[22],#[],#[]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Root61x25t39Band0 : Band 8 := ⟨6,2,0,2,#[5],{59,29,47,35,23,11,41,53,17},#[1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(9, 3620757030897985785856)],#[(1, 0),(9, 3620757030897985785856)],0⟩,⟨#[(9, 4655506900436895412224)],#[(1, 0),(9, 4655506900436895412224)],(-8)⟩⟩
private def Root61x25t39Band1 : Band 8 := ⟨7,6,(-35),(-25),#[6,13,20,34,48],{41,62,27,55},#[5,5,5,5,5,5,0,5,5,5,5,5,5,1,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],⟨#[(10, 997097908406494003216),(11, 11825819030171255440552),(11, 30223189611156772616831384),(8, 8070486130817527936),(10, 997097908406494003216)],#[(1, 0),(10, 997097908406494003216),(12, 78943932090665611668096093123133785154418854888632),(12, 1449281568946922053127016149040170066843369738849836700280193740062870761768528),(12, 43715224356200066827233182221059702716474227118996604265557636176185348744254941065406465349647111161552),(13, 29040389783523746586685641468233894722801659289823732335425795654817694254463344894122986809462931072631216206776236020365051883255522264800)],4290⟩,⟨#[(10, 1015562684488095744016),(10, 258759630350761943896),(12, 908751868186145390824752),(6, 70919045382176),(10, 1015562684488095744016)],#[(1, 0),(10, 1015562684488095744016),(11, 9818342167611111233128402096068133831864370024),(13, 1630756153078601283853938542333058028392396646426188622276204274512683722302492824),(13, 605337858778299714782492158218025055333590592637279110558619094789551419174375869430974352047252472785063317688),(13, 1498743945353876949263655787612171293457110674648025285710780465624308886046002636949844062147743928962264709145302984757425165245868216520)],6018⟩⟩
private def Root61x25t39Band2 : Band 8 := ⟨8,4,(-12),(-10),#[7],{47,23,39,55,15,31,63},#[1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(10, 18889484016400722182720)],#[(1, 0),(10, 18889484016400722182720)],0⟩,⟨#[(9, 590584041842996806032)],#[(1, 0),(9, 590584041842996806032)],0⟩⟩
private def Root61x25t39Band3 : Band 8 := ⟨10,4,(-12),(-4),#[9,49],{59,29,39,19},#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(8, 11538240251705196720),(11, 61655275052170593870480344)],#[(1, 0),(8, 11538240251705196720),(11, 12975742869570695820297298872915100364670057350280)],1872⟩,⟨#[(8, 3467930317896028224),(12, 833627579524759430565728)],#[(1, 0),(8, 3467930317896028224),(12, 17979442397608583241536618683954578664624796728758176)],3936⟩⟩
private def Root61x25t39Band4 : Band 8 := ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[(10, 1107904579294630707216),(7, 45319687621320784),(6, 2233659951120),(10, 632797721713618650161696),(6, 70927094154784)],#[(1, 0),(10, 1107904579294630707216),(11, 1838479186343880966026817690407369049858023391328),(11, 277823132832730739476040424313836019405058703490135654755274359505485936),(11, 321633921433960658133343259697867270840708361068179593484510049060064617799437705156247445176976),(11, 49865424166069015053861659219867941270085287171373304034960653284330047678195053259659903788986036977274017120320160432)],1654⟩,⟨#[(10, 1126369355376232448016),(8, 12727270062839335064),(7, 282587474960400),(9, 4279660982597505425888),(7, 31665954358825032)],#[(1, 0),(10, 1126369355376232448016),(11, 4031981094155247106940970465067491939122443141288),(11, 609295795639550874677769363932032069424677716435776595717954273362034872),(11, 334159664608632334383655962952157121273069299305671579368846423809746971265608876922339106931352),(11, 54911961346263673515632759397032670483593924632382860540996057437364458710191614173082210958925772063680483488961987296)],1774⟩⟩
private def Root61x25t39Band5 : Band 8 := ⟨12,4,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩
private def Root61x25t39Band6 : Band 8 := ⟨13,12,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 74415337101272803147792),(8, 10378545962167603344),(6, 3350078884880),(7, 45179482709430352)],#[(1, 0),(11, 74415337101272803147792),(11, 3301230449842035726809596063570665440007227179168),(11, 498867840933299427853676016802771474052239627041206313189433533907894448),(11, 117125653791376075983227058270899471170120533566199146827971905848994564006877764365949843472640)],1328⟩,⟨#[(11, 75596505464355000680464),(7, 36312488333541440),(7, 282583146438672),(10, 623370823116804688757344)],#[(1, 0),(11, 75596505464355000680464),(11, 1473639430712686071278632580158107814426243629136),(11, 222690107763606221304718553430118507837513410875463137338969340818653280),(11, 309128566533378261564741603787011112322925647166643491684133503254984535055811434001853454844608)],1808⟩⟩
private def Root61x25t39Band7 : Band 8 := ⟨14,6,0,(-2),#[13],{41,27,55},#[1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(11, 177775869054904695540203520)],#[(1, 0),(11, 177775869054904695540203520)],0⟩,⟨#[(10, 1020723345785769317892120)],#[(1, 0),(10, 1020723345785769317892120)],0⟩⟩
private def Root61x25t39Band8 : Band 8 := ⟨15,8,0,(-2),#[],{59,29,44,14},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root61x25t39Band9 : Band 8 := ⟨16,8,(-2),2,#[],{47,15,31,63},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-32)⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root61x25t39Band10 : Band 8 := ⟨17,16,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 74415337101272803147792),(8, 67818912035696656),(7, 354592501278736)],#[(1, 0),(11, 74415337101272803147792),(11, 11246373785404202458117127670418111319074930720),(11, 1699503968647736667241517601035269648215719408734691740916889025544240)],1360⟩,⟨#[(11, 75596505464355000680464),(9, 4619584944388309008),(6, 72568312825888)],#[(1, 0),(11, 75596505464355000680464),(11, 11424954056676461361163563182838849932560990240),(11, 56967434134840536048177982752367094571788222842255672433984735916687424)],1344⟩⟩
private def Root61x25t39Band11 : Band 8 := ⟨18,6,3,(-5),#[],{35,53,17},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-54)⟩,⟨#[],#[(1, 0)],(-150)⟩⟩
private def Root61x25t39Band12 : Band 8 := ⟨19,18,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[(10, 997097908406494003216),(7, 425523987099664),(6, 70368748372000)],#[(1, 0),(10, 997097908406494003216),(10, 1177293166324097057686118008379535992406048),(10, 27743711506088377984511593852285550092367675467831244874664788032)],974⟩,⟨#[(10, 1015562684488095744016),(7, 495347304249360),(6, 72568312825888)],#[(1, 0),(10, 1015562684488095744016),(10, 1199113814681881576946330495425013993046048),(11, 56724557533558940729287026689445060483591097629539534984431027930071104)],1006⟩⟩
private def Root61x25t39Band13 : Band 8 := ⟨20,8,(-5),3,#[],{59,39,19},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-200)⟩,⟨#[],#[(1, 0)],(-72)⟩⟩
private def Root61x25t39Band14 : Band 8 := ⟨21,12,(-7),3,#[20],{41,62},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩,⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩⟩
private def Root61x25t39Band15 : Band 8 := ⟨22,10,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(8, 11303428632895544),(8, 6354623055361239184)],#[(1, 0),(8, 11303428632895544),(9, 7507521380550197937567614274525261324488)],144⟩,⟨#[(8, 11347478092208208),(8, 8658170456768553160)],#[(1, 0),(8, 11347478092208208),(9, 10235120623720053992833622640001642807576)],200⟩⟩
private def Root61x25t39Band16 : Band 8 := ⟨23,22,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 81504654812449964458000),(9, 6061578495927164944)],#[(1, 0),(11, 81504654812449964458000),(11, 12317855583303615328502037871660027763474235424)],1464⟩,⟨#[(11, 82685823175532161990672),(9, 6350372923695611920)],#[(1, 0),(11, 82685823175532161990672),(11, 12496435854575874231548473384080766376960294944)],1496⟩⟩
private def Root61x25t39Band17 : Band 8 := ⟨24,8,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root61x25t39Band18 : Band 8 := ⟨25,20,(-6),0,#[49],{24},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(11, 193481269291895372749865680)],#[(1, 0),(11, 193481269291895372749865680)],0⟩,⟨#[(12, 75837430127903553083062681600)],#[(1, 0),(12, 75837430127903553083062681600)],0⟩⟩
private def Root61x25t39Band19 : Band 8 := ⟨26,12,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(8, 13660781697067064),(8, 6931092603887693976)],#[(1, 0),(8, 13660781697067064),(9, 8190778325403654032606295261124524900560)],152⟩,⟨#[(8, 13599312396181552),(8, 8667203871830472872)],#[(1, 0),(8, 13599312396181552),(9, 10236449856796209316609553571087854473432)],168⟩⟩
private def Root61x25t39Band20 : Band 8 := ⟨27,18,(-2),0,#[],{53,26},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-72)⟩,⟨#[],#[(1, 0)],0⟩⟩
private def Root61x25t39Band21 : Band 8 := ⟨29,28,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[(10, 941829874654397644816),(8, 9272982001504268432)],#[(1, 0),(10, 941829874654397644816),(11, 2933534978785371388597128899039973618874480197792)],992⟩,⟨#[(10, 960222593141961457680),(8, 8120060496900567168)],#[(1, 0),(10, 960222593141961457680),(11, 2568159308115808643099060871315502803624090534032)],1008⟩⟩
private def Root61x25t39Band22 : Band 8 := ⟨31,30,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[(10, 830969125351950336016),(9, 2437567668814771986640)],#[(1, 0),(10, 830969125351950336016),(11, 6039671842370297443328994848539488929606314819808)],864⟩,⟨#[(10, 849433901433585631248),(9, 1625909803671644872968)],#[(1, 0),(10, 849433901433585631248),(11, 4029303872016369837630213874949705722106652606744)],880⟩⟩
private def data : Array (Band 8) := #[Root61x25t39Band0,Root61x25t39Band1,Root61x25t39Band2,Root61x25t39Band3,Root61x25t39Band4,Root61x25t39Band5,Root61x25t39Band6,Root61x25t39Band7,Root61x25t39Band8,Root61x25t39Band9,Root61x25t39Band10,Root61x25t39Band11,Root61x25t39Band12,Root61x25t39Band13,Root61x25t39Band14,Root61x25t39Band15,Root61x25t39Band16,Root61x25t39Band17,Root61x25t39Band18,Root61x25t39Band19,Root61x25t39Band20,Root61x25t39Band21,Root61x25t39Band22]
private def bank (j : J) := data[j.val]?.getD Root61x25t39Band0

private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
private theorem trueData : ∀ j, (bank j).accurate pins 1 := by decide +kernel
private theorem unique : Function.Injective (fun j => (bank j).d) := by
  unfold Function.Injective;decide +kernel
private theorem bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
private theorem item0 : (bank 0).verify = true := by decide +kernel
private theorem item1 : (bank 1).verify = true := by decide +kernel
private theorem item2 : (bank 2).verify = true := by decide +kernel
private theorem item3 : (bank 3).verify = true := by decide +kernel
private theorem item4 : (bank 4).verify = true := by decide +kernel
private theorem item5 : (bank 5).verify = true := by decide +kernel
private theorem item6 : (bank 6).verify = true := by decide +kernel
private theorem item7 : (bank 7).verify = true := by decide +kernel
private theorem item8 : (bank 8).verify = true := by decide +kernel
private theorem item9 : (bank 9).verify = true := by decide +kernel
private theorem item10 : (bank 10).verify = true := by decide +kernel
private theorem item11 : (bank 11).verify = true := by decide +kernel
private theorem item12 : (bank 12).verify = true := by decide +kernel
private theorem item13 : (bank 13).verify = true := by decide +kernel
private theorem item14 : (bank 14).verify = true := by decide +kernel
private theorem item15 : (bank 15).verify = true := by decide +kernel
private theorem item16 : (bank 16).verify = true := by decide +kernel
private theorem item17 : (bank 17).verify = true := by decide +kernel
private theorem item18 : (bank 18).verify = true := by decide +kernel
private theorem item19 : (bank 19).verify = true := by decide +kernel
private theorem item20 : (bank 20).verify = true := by decide +kernel
private theorem item21 : (bank 21).verify = true := by decide +kernel
private theorem item22 : (bank 22).verify = true := by decide +kernel
private theorem checked (j : J) : (bank j).verify = true := by
  fin_cases j
  · exact item0
  · exact item1
  · exact item2
  · exact item3
  · exact item4
  · exact item5
  · exact item6
  · exact item7
  · exact item8
  · exact item9
  · exact item10
  · exact item11
  · exact item12
  · exact item13
  · exact item14
  · exact item15
  · exact item16
  · exact item17
  · exact item18
  · exact item19
  · exact item20
  · exact item21
  · exact item22

private def test := oneRow pins free more 1 W R row col bank menu
private def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
private theorem lines0 : page 0 = true := by decide +kernel
private theorem lines1 : page 1 = true := by decide +kernel
private theorem lines2 : page 2 = true := by decide +kernel
private theorem lines3 : page 3 = true := by decide +kernel
private theorem lines4 : page 4 = true := by decide +kernel
private theorem lines5 : page 5 = true := by decide +kernel
private theorem lines6 : page 6 = true := by decide +kernel
private theorem lines7 : page 7 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
  have t : page a = true := by
    fin_cases a
    · exact lines0
    · exact lines1
    · exact lines2
    · exact lines3
    · exact lines4
    · exact lines5
    · exact lines6
    · exact lines7
  exact List.all_eq_true.mp t b (List.mem_finRange b)

private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 1 * parityCharge 8 (bank j).d)) -
      1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137608:ℤ)+1)) := by
  decide +kernel

theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (7,6)) (h53 : q 53 = (0,1)) (h17 : q 17 = (5,7)) (h62 : q 62 = (0,6)) (h44 : q 44 = (6,0)) (h39 : q 39 = (1,7)) (h19 : q 19 = (7,5)) (h27 : q 27 = (6,7)) (h55 : q 55 = (1,0)) (h15 : q 15 = (6,1)) (h31 : q 31 = (0,5)) (h63 : q 63 = (7,2)) (h26 : q 26 = (6,6)) (h14 : q 14 = (1,6)) (h8 : q 8 = (1,5)) (h24 : q 24 = (4,7))  :
    siteScore q ≤ 137608 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41,53,17,62,44,39,19,27,55,15,31,63,26,14,8,24} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h27]; exact Option.some.inj ((show seat pins 27 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (6,1) by decide +kernel).symm.trans eq)
    · rw [h31]; exact Option.some.inj ((show seat pins 31 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h63]; exact Option.some.inj ((show seat pins 63 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h26]; exact Option.some.inj ((show seat pins 26 = some (6,6) by decide +kernel).symm.trans eq)
    · rw [h14]; exact Option.some.inj ((show seat pins 14 = some (1,6) by decide +kernel).symm.trans eq)
    · rw [h8]; exact Option.some.inj ((show seat pins 8 = some (1,5) by decide +kernel).symm.trans eq)
    · rw [h24]; exact Option.some.inj ((show seat pins 24 = some (4,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end DelacorteRadialBound.Pack.Root61x25t39
#check DelacorteRadialBound.Pack.Root61x25t39.cap
#print axioms DelacorteRadialBound.Pack.Root61x25t39.cap
