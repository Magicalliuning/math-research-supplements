import PackedPrice
namespace DelacorteRadialBound.Pack.Root58x50n
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 24
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[6160,6480,6580,7008,6640,7844,5068,7968,7528,7872,4772,12180,4576,6748,9300,9600,4576,12644,5068,12992,5208,8020,4184,19092,5168,7944,9200,17020,5040,27244,5296,12992,7800,6992,8116,26460,6160,7428,7692,18944,6160,20128,6160,9052,16872,6816,6160,28420,5068,6560,7652,8600,6160,18796,8036,19388,7928,7456,6160,34692,6160,7520,17612,12992]
private def cols : Array ℤ := #[0,0,0,(-16),(-16),1344,0,0,0,24,(-2528),(-3680),(-3680),(-2496),0,0,1368,(-2528),(-4624),(-5520),(-5520),(-4624),0,0,(-16),(-3680),(-5520),(-6032),(-6032),(-5520),(-3680),(-16),112,(-3680),(-5520),(-6032),(-6032),(-5520),(-3680),(-16),1368,(-2528),(-4624),(-5520),(-5520),(-4624),(-2528),0,0,0,(-2528),(-3680),(-3680),(-2528),0,0,0,0,0,8,0,0,0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,some (1,6),some (6,1),none,some (5,7),none,some (7,2),none,none,none,some (7,1),some (2,6),none,some (6,6),some (6,7),none,some (7,7),none,some (0,2),none,none,none,some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,some (6,0),none,none,some (0,7),none,none,none,none,none,some (0,1),none,some (1,0),none,none,none,some (0,0),none,none,some (0,6),some (7,5)]
private def emptySeats : Array Bool := #[false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (i : I) (s : S) : Bool := (i != 49 || !([40] : List ℕ).contains (ix s))
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[],#[],#[11],#[],#[13],#[],#[1,15],#[5,16],#[17],#[],#[],#[7,20],#[],#[],#[22],#[],#[23],#[],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[22],#[],#[],#[],#[23],#[],#[]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Root58x50nBand0 : Band 8 := ⟨6,2,0,2,#[5],{59,29,47,35,23,11,41,53,17},#[1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(9, 3620757030897985785856)],#[(1, 0),(9, 3620757030897985785856)],0⟩,⟨#[(9, 4655506900436895412224)],#[(1, 0),(9, 4655506900436895412224)],(-8)⟩⟩
private def Root58x50nBand1 : Band 8 := ⟨7,6,(-35),(-25),#[6,13,20,34,48],{41,62,27,55},#[5,5,5,5,5,5,0,5,5,5,5,5,5,1,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],⟨#[(10, 978633132324892262416),(11, 25996086760981311866024),(11, 33103277710967100325912),(7, 54045149974378608),(10, 978633132324892262416)],#[(1, 0),(10, 978633132324892262416),(11, 9462053343440944122126910489068956430442153144),(12, 1498845578239905442117034954171821833623120668438743504287965058201188107472),(12, 13470742020251132507763910898251315506547222083970294326048939602665751084797440720930186868140884362560),(13, 8942117600018963340275769486065550373696883151985806339573176798577921536503895395048768189883487769390081208443009215048304369230171735376)],4290⟩,⟨#[(10, 960168356243290521600),(10, 477998017636147912),(12, 3249595250997725836071275848),(7, 49541543854217304),(10, 960168356243290521600)],#[(1, 0),(10, 960168356243290521600),(11, 9281643182285794290211820050521734513985340104),(13, 2551606113815583260441579709039190135535065023043858572770924511319063973410625949712),(13, 9624622407137730708062009314235835491284695835319741667404078752175017180532225272448810067658188655707083313256),(13, 23829410881598075668410758836242940480124487500613955201637601446000630082892791229565643462132345865245680111776132495014345037567812243560)],5858⟩⟩
private def Root58x50nBand2 : Band 8 := ⟨8,4,(-12),(-10),#[7],{47,23,39,55,15,31,63},#[1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(10, 18889484016400722182720)],#[(1, 0),(10, 18889484016400722182720)],0⟩,⟨#[(9, 590584041842996806032)],#[(1, 0),(9, 590584041842996806032)],0⟩⟩
private def Root58x50nBand3 : Band 8 := ⟨9,6,(-1),(-9),#[8],{35,53,17,62,44,26},#[1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(10, 1190866997915236826087424)],#[(1, 0),(10, 1190866997915236826087424)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩
private def Root58x50nBand4 : Band 8 := ⟨10,4,(-12),(-10),#[9,49],{59,29,39,19},#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(9, 3695986582980860764576),(10, 1002101493499755659001888)],#[(1, 0),(9, 3695986582980860764576),(11, 28513025723863347142709077977076246583964959834560)],1248⟩,⟨#[(9, 1625623270965043716600),(12, 2532166661854303803574896)],#[(1, 0),(9, 1625623270965043716600),(12, 65914477441994754843701662044424068112310454032665704)],2784⟩⟩
private def Root58x50nBand5 : Band 8 := ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[(10, 1089439803213028966416),(7, 58549846949366856),(6, 2233655756816),(8, 6944708955089178768),(6, 140738306247216)],#[(1, 0),(10, 1089439803213028966416),(11, 2386631546901184686325244184171217284047780692056),(11, 360657575552784755660552921638907812915473381178597821685447692998688872),(11, 104587684418373740552913605344564308221232885658406386616988952824974536864369562059880488288504),(11, 18327804324168328311763954736604553125794087809812658362283929049233388684714450322345783941908414377483947251658539304)],1278⟩,⟨#[(10, 1070975027131427225600),(7, 63053719324340336),(1, 0),(10, 944474198068683873018656),(6, 140738033614880)],#[(1, 0),(10, 1070975027131427225600),(11, 2569230005009332425128660106765510559685989662832),(11, 388251061204481518515548022335094832398769308256232914089226903039803504),(11, 476059612612033601090202585566932672314877508324825051084960723523930295711459143484005227791248),(11, 74463054981086693581720058006088699901035093051969270750877976675695444162159712743374585503197415090730059177110700976)],1878⟩⟩
private def Root58x50nBand6 : Band 8 := ⟨12,4,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩
private def Root58x50nBand7 : Band 8 := ⟨13,12,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 73234168738190605631504),(7, 68084541236188160),(7, 283676198838296),(10, 727245132541401114305128)],#[(1, 0),(11, 73234168738190605631504),(11, 2752721103051871502622990849728806196379194966032),(11, 415979465149443759558777998507117684749148572163486545976700792410734632),(11, 384250393200494721663289771393887743443740960049686904895110424287435498527053532213773853737616)],1840⟩,⟨#[(11, 72053000375108408082432),(8, 11536138226662119568),(5, 567212515584),(10, 868916262267592553177816)],#[(1, 0),(11, 72053000375108408082432),(11, 3666427366058331204413950821525460534642130223248),(11, 609295782462655771669188378720289168495886360895580809557519109674172560),(11, 476071844779215381013491501900292930303652334572613748574795896198879933448869894164341581267816)],1920⟩⟩
private def Root58x50nBand8 : Band 8 := ⟨14,6,0,(-2),#[13],{41,27,55},#[1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(11, 177775869054904695540203520)],#[(1, 0),(11, 177775869054904695540203520)],0⟩,⟨#[(10, 1020723345785769317892120)],#[(1, 0),(10, 1020723345785769317892120)],0⟩⟩
private def Root58x50nBand9 : Band 8 := ⟨15,8,0,(-2),#[],{59,29,44,14},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root58x50nBand10 : Band 8 := ⟨16,8,(-2),2,#[],{47,15,31,63},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-32)⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root58x50nBand11 : Band 8 := ⟨17,16,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 73234168738190605615120),(8, 63297651233316880),(7, 283691315109904)],#[(1, 0),(11, 73234168738190605615120),(11, 11067793514131943555070692157997372705588871200),(11, 1672517674614992104706627004477840882358813424961524883035882642210864)],1312⟩,⟨#[(11, 72053000375108408082432),(8, 58776390430937088),(6, 3350892579840)],#[(1, 0),(11, 72053000375108408082432),(11, 10889213242859684652024256645576634092102778880),(11, 1645531380582247542171736407920412116501907441188358025154876191703040)],1264⟩⟩
private def Root58x50nBand12 : Band 8 := ⟨18,6,3,(-5),#[],{35,53,17},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-54)⟩,⟨#[],#[(1, 0)],(-150)⟩⟩
private def Root58x50nBand13 : Band 8 := ⟨19,18,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[(10, 978633132324892262416),(7, 390062673374232),(6, 105596747513896)],#[(1, 0),(10, 978633132324892262416),(10, 1155483162185023652825544649376519200546856),(10, 40894867327377084198969734517825942144109974143371932705278017616)],958⟩,⟨#[(10, 960168356243290521600),(7, 27518046727583744),(6, 211150000262192)],#[(1, 0),(10, 960168356243290521600),(10, 68101285544961484315155650545115331258286080),(10, 159461234250860131740422932128621123652370541736502615280223895600)],974⟩⟩
private def Root58x50nBand14 : Band 8 := ⟨20,8,(-5),(-3),#[],{59,39,19},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-200)⟩,⟨#[],#[(1, 0)],(-72)⟩⟩
private def Root58x50nBand15 : Band 8 := ⟨21,12,(-7),3,#[20],{41,62},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩,⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩⟩
private def Root58x50nBand16 : Band 8 := ⟨22,10,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(7, 176768137439288),(7, 13512173272306768)],#[(1, 0),(7, 176768137439288),(8, 125917034084008464725627961733587080)],80⟩,⟨#[(7, 177317842525200),(7, 36136555601597520)],#[(1, 0),(7, 177317842525200),(8, 334424653985504978249936630282487904)],80⟩⟩
private def Root58x50nBand17 : Band 8 := ⟨23,22,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 80323486449367766925328),(9, 5772784068158717968)],#[(1, 0),(11, 80323486449367766925328),(11, 12139275312031356425455602359239289149988175904)],1432⟩,⟨#[(11, 79142318086285569392640),(9, 5483989640390270976)],#[(1, 0),(11, 79142318086285569392640),(11, 11960695040759097522409166846818550536502083584)],1400⟩⟩
private def Root58x50nBand18 : Band 8 := ⟨24,8,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩
private def Root58x50nBand19 : Band 8 := ⟨25,20,(-10),(-2),#[49],{24},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(11, 48362935744098880729909200)],#[(1, 0),(11, 48362935744098880729909200)],0⟩,⟨#[(12, 55716747976750061532458516560)],#[(1, 0),(12, 55716747976750061532458516560)],0⟩⟩
private def Root58x50nBand20 : Band 8 := ⟨26,12,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(8, 13669956420944016),(8, 3458817290381844672)],#[(1, 0),(8, 13669956420944016),(9, 4099401598978742026319496431266739454288)],192⟩,⟨#[(8, 13687754495930432),(8, 8088588282221330672)],#[(1, 0),(8, 13687754495930432),(9, 9554579326232262244650747742524618785072)],240⟩⟩
private def Root58x50nBand21 : Band 8 := ⟨27,18,(-2),0,#[],{53,26},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[(1, 0)],(-72)⟩,⟨#[],#[(1, 0)],0⟩⟩
private def Root58x50nBand22 : Band 8 := ⟨29,28,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[(10, 923365098572795904016),(8, 10425903506111115424)],#[(1, 0),(10, 923365098572795904016),(11, 3298910388118076338814456986892745926526883463344)],976⟩,⟨#[(10, 904828264897089126400),(8, 11578877787279241376)],#[(1, 0),(10, 904828264897089126400),(11, 3664285449001637561990798488249920223910863667360)],960⟩⟩
private def Root58x50nBand23 : Band 8 := ⟨31,30,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[(10, 812585493305838206992),(9, 2586439502522061271336)],#[(1, 0),(10, 812585493305838206992),(11, 6405047643899812224472678319927803039730678841656)],920⟩,⟨#[(10, 794066674028733186048),(9, 2734012610686813843752)],#[(1, 0),(10, 794066674028733186048),(11, 6770422791895680148596700607219390961633007157544)],904⟩⟩
private def data : Array (Band 8) := #[Root58x50nBand0,Root58x50nBand1,Root58x50nBand2,Root58x50nBand3,Root58x50nBand4,Root58x50nBand5,Root58x50nBand6,Root58x50nBand7,Root58x50nBand8,Root58x50nBand9,Root58x50nBand10,Root58x50nBand11,Root58x50nBand12,Root58x50nBand13,Root58x50nBand14,Root58x50nBand15,Root58x50nBand16,Root58x50nBand17,Root58x50nBand18,Root58x50nBand19,Root58x50nBand20,Root58x50nBand21,Root58x50nBand22,Root58x50nBand23]
private def bank (j : J) := data[j.val]?.getD Root58x50nBand0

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
private theorem item23 : (bank 23).verify = true := by decide +kernel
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
  · exact item23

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
      1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137560:ℤ)+1)) := by
  decide +kernel

theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (7,6)) (h53 : q 53 = (0,1)) (h17 : q 17 = (5,7)) (h62 : q 62 = (0,6)) (h44 : q 44 = (6,0)) (h39 : q 39 = (1,7)) (h19 : q 19 = (7,2)) (h27 : q 27 = (6,7)) (h55 : q 55 = (1,0)) (h15 : q 15 = (6,1)) (h31 : q 31 = (0,2)) (h63 : q 63 = (7,5)) (h26 : q 26 = (6,6)) (h14 : q 14 = (1,6)) (h24 : q 24 = (2,6)) (m49 : ([40] : List ℕ).contains (ix (q 49)) = false) :
    siteScore q ≤ 137560 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41,53,17,62,44,39,19,27,55,15,31,63,26,14,24} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h27]; exact Option.some.inj ((show seat pins 27 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (6,1) by decide +kernel).symm.trans eq)
    · rw [h31]; exact Option.some.inj ((show seat pins 31 = some (0,2) by decide +kernel).symm.trans eq)
    · rw [h63]; exact Option.some.inj ((show seat pins 63 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h26]; exact Option.some.inj ((show seat pins 26 = some (6,6) by decide +kernel).symm.trans eq)
    · rw [h14]; exact Option.some.inj ((show seat pins 14 = some (1,6) by decide +kernel).symm.trans eq)
    · rw [h24]; exact Option.some.inj ((show seat pins 24 = some (2,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e49 : i = 49
    · subst i; unfold more; rw [m49]; decide +kernel
    simp [more,e49]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end DelacorteRadialBound.Pack.Root58x50n
#check DelacorteRadialBound.Pack.Root58x50n.cap
#print axioms DelacorteRadialBound.Pack.Root58x50n.cap
