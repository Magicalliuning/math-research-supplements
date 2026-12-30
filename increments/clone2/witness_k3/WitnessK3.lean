import witness_k3.Cayley

/-!
# Exact Gaussian-Rational `d = (1, 1)` Obstruction Witness for Degree `k = 3` (`h = 64`)

Auto-generated from `search_r2/out_b/exact_rational_d1_k2_k3.json` by `witness_k3/gen_witness.py`.
-/

namespace Clone2.WitnessK3.K3
open Matrix Set Polynomial
open Clone2.Duality Clone2.Normal Clone2.Physical Clone2.WitnessK3
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def hScale : ℤ := 64
def d0 : GI := ⟨-30777663, -30670784⟩
def d1 : GI := ⟨86689429, 74029120⟩
def d2 : GI := ⟨120333464, -48376576⟩
def d3 : GI := ⟨-35067443, 32385728⟩

def K0 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, -34⟩
  | 0, 1 => ⟨22, 7⟩
  | 0, 2 => ⟨-6, 1⟩
  | 0, 3 => ⟨1, 0⟩
  | 1, 0 => ⟨-22, 7⟩
  | 1, 1 => ⟨0, -64⟩
  | 1, 2 => ⟨4, 21⟩
  | 1, 3 => ⟨1, -3⟩
  | 2, 0 => ⟨6, 1⟩
  | 2, 1 => ⟨-4, 21⟩
  | 2, 2 => ⟨0, -53⟩
  | 2, 3 => ⟨14, 9⟩
  | 3, 0 => ⟨-1, 0⟩
  | 3, 1 => ⟨-1, -3⟩
  | 3, 2 => ⟨-14, 9⟩
  | 3, 3 => ⟨0, -41⟩

def K1 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, 23⟩
  | 0, 1 => ⟨-28, 14⟩
  | 0, 2 => ⟨26, -25⟩
  | 0, 3 => ⟨3, 13⟩
  | 1, 0 => ⟨28, 14⟩
  | 1, 1 => ⟨0, -64⟩
  | 1, 2 => ⟨-37, 100⟩
  | 1, 3 => ⟨-27, -30⟩
  | 2, 0 => ⟨-26, -25⟩
  | 2, 1 => ⟨37, 100⟩
  | 2, 2 => ⟨0, -40⟩
  | 2, 3 => ⟨20, -15⟩
  | 3, 0 => ⟨-3, 13⟩
  | 3, 1 => ⟨27, -30⟩
  | 3, 2 => ⟨-20, -15⟩
  | 3, 3 => ⟨0, 66⟩

def K2 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, -47⟩
  | 0, 1 => ⟨9, -4⟩
  | 0, 2 => ⟨-16, -8⟩
  | 0, 3 => ⟨-1, -3⟩
  | 1, 0 => ⟨-9, -4⟩
  | 1, 1 => ⟨0, 106⟩
  | 1, 2 => ⟨22, -155⟩
  | 1, 3 => ⟨16, -24⟩
  | 2, 0 => ⟨16, -8⟩
  | 2, 1 => ⟨-22, -155⟩
  | 2, 2 => ⟨0, 122⟩
  | 2, 3 => ⟨-20, 19⟩
  | 3, 0 => ⟨1, -3⟩
  | 3, 1 => ⟨-16, -24⟩
  | 3, 2 => ⟨20, 19⟩
  | 3, 3 => ⟨0, -31⟩

def K3 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, 43⟩
  | 0, 1 => ⟨-17, -24⟩
  | 0, 2 => ⟨1, 9⟩
  | 0, 3 => ⟨-2, 2⟩
  | 1, 0 => ⟨17, -24⟩
  | 1, 1 => ⟨0, 60⟩
  | 1, 2 => ⟨0, -22⟩
  | 1, 3 => ⟨4, -4⟩
  | 2, 0 => ⟨-1, 9⟩
  | 2, 1 => ⟨0, -22⟩
  | 2, 2 => ⟨0, 60⟩
  | 2, 3 => ⟨-20, -11⟩
  | 3, 0 => ⟨2, 2⟩
  | 3, 1 => ⟨-4, -4⟩
  | 3, 2 => ⟨20, -11⟩
  | 3, 3 => ⟨0, 40⟩

def R0 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-214336, -544953⟩
  | 0, 1 => ⟨-95713, 108381⟩
  | 0, 2 => ⟨18178, -7731⟩
  | 0, 3 => ⟨-4425, -1365⟩
  | 1, 0 => ⟨11745, -139299⟩
  | 1, 1 => ⟨-61312, -461314⟩
  | 1, 2 => ⟨-103918, -43647⟩
  | 1, 3 => ⟨13715, 39458⟩
  | 2, 0 => ⟨-40962, 9037⟩
  | 2, 1 => ⟨-80018, -80383⟩
  | 2, 2 => ⟨-99456, -502267⟩
  | 2, 3 => ⟨-85702, 66318⟩
  | 3, 0 => ⟨-1975, -3669⟩
  | 3, 1 => ⟨-147, -14814⟩
  | 3, 2 => ⟨-18874, -113650⟩
  | 3, 3 => ⟨-143808, -543561⟩

def R1 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨1409472, 412956⟩
  | 0, 1 => ⟨368296, 303259⟩
  | 0, 2 => ⟨-16945, -29702⟩
  | 0, 3 => ⟨21095, -21524⟩
  | 1, 0 => ⟨181720, -37733⟩
  | 1, 1 => ⟨527488, 363655⟩
  | 1, 2 => ⟨731614, 76397⟩
  | 1, 3 => ⟨154361, 353947⟩
  | 2, 0 => ⟨-18767, 440698⟩
  | 2, 1 => ⟨557090, -430739⟩
  | 2, 2 => ⟨707904, 318111⟩
  | 2, 3 => ⟨176722, -53167⟩
  | 3, 0 => ⟨-25063, -6676⟩
  | 3, 1 => ⟨-4345, 33691⟩
  | 3, 2 => ⟨189742, 382417⟩
  | 3, 3 => ⟨1124992, -60897⟩

def R2 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨1557376, 397379⟩
  | 0, 1 => ⟨-63844, 190449⟩
  | 0, 2 => ⟨14577, 53972⟩
  | 0, 3 => ⟨-31552, 4913⟩
  | 1, 0 => ⟨-103580, -53903⟩
  | 1, 1 => ⟨847744, -45117⟩
  | 1, 2 => ⟨768587, 475752⟩
  | 1, 3 => ⟨55996, 271107⟩
  | 2, 0 => ⟨-140657, 100308⟩
  | 2, 1 => ⟨892597, 261224⟩
  | 2, 2 => ⟨758144, -81653⟩
  | 2, 3 => ⟨-98827, -34068⟩
  | 3, 0 => ⟨10560, 30001⟩
  | 3, 1 => ⟨33860, -29565⟩
  | 3, 2 => ⟨-284021, 69868⟩
  | 3, 3 => ⟨1715584, 202307⟩

def R3 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-209088, 562316⟩
  | 0, 1 => ⟨-101619, 168636⟩
  | 0, 2 => ⟨5836, -17140⟩
  | 0, 3 => ⟨9642, -3164⟩
  | 1, 0 => ⟨-178189, -46148⟩
  | 1, 1 => ⟨-127552, 508243⟩
  | 1, 2 => ⟨-100674, 62006⟩
  | 1, 3 => ⟨-67511, 8657⟩
  | 2, 0 => ⟨39476, -60148⟩
  | 2, 1 => ⟨-98622, 61366⟩
  | 2, 2 => ⟨-108736, 518216⟩
  | 2, 3 => ⟨-28784, 148131⟩
  | 3, 0 => ⟨10198, -5852⟩
  | 3, 1 => ⟨-14409, -5423⟩
  | 3, 2 => ⟨-129552, -101725⟩
  | 3, 3 => ⟨-206912, 580228⟩

def Wn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨3342655, -39083200⟩
  | 0, 1 => ⟨-12251264, 13872768⟩
  | 0, 2 => ⟨2326784, -989568⟩
  | 0, 3 => ⟨-566400, -174720⟩
  | 1, 0 => ⟨1503360, -17830272⟩
  | 1, 1 => ⟨22929727, -28377408⟩
  | 1, 2 => ⟨-13301504, -5586816⟩
  | 1, 3 => ⟨1755520, 5050624⟩
  | 2, 0 => ⟨-5243136, 1156736⟩
  | 2, 1 => ⟨-10242304, -10289024⟩
  | 2, 2 => ⟨18047295, -33619392⟩
  | 2, 3 => ⟨-10969856, 8488704⟩
  | 3, 0 => ⟨-252800, -469632⟩
  | 3, 1 => ⟨-18816, -1896192⟩
  | 3, 2 => ⟨-2415872, -14547200⟩
  | 3, 3 => ⟨12370239, -38905024⟩

def Xn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨93722987, -21170752⟩
  | 0, 1 => ⟨47141888, 38817152⟩
  | 0, 2 => ⟨-2168960, -3801856⟩
  | 0, 3 => ⟨2700160, -2755072⟩
  | 1, 0 => ⟨23260160, -4829824⟩
  | 1, 1 => ⟨-19170965, -27481280⟩
  | 1, 2 => ⟨93646592, 9778816⟩
  | 1, 3 => ⟨19758208, 45305216⟩
  | 2, 0 => ⟨-2402176, 56409344⟩
  | 2, 1 => ⟨71307520, -55134592⟩
  | 2, 2 => ⟨3922283, -33310912⟩
  | 2, 3 => ⟨22620416, -6805376⟩
  | 3, 0 => ⟨-3208064, -854528⟩
  | 3, 1 => ⟨-556160, 4312448⟩
  | 3, 2 => ⟨24286976, 48949376⟩
  | 3, 3 => ⟨57309547, -81823936⟩

def Yn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨79010664, 99241088⟩
  | 0, 1 => ⟨-8172032, 24377472⟩
  | 0, 2 => ⟨1865856, 6908416⟩
  | 0, 3 => ⟨-4038656, 628864⟩
  | 1, 0 => ⟨-13258240, -6899584⟩
  | 1, 1 => ⟨-11822232, 42601600⟩
  | 1, 2 => ⟨98379136, 60896256⟩
  | 1, 3 => ⟨7167488, 34701696⟩
  | 2, 0 => ⟨-18004096, 12839424⟩
  | 2, 1 => ⟨114252416, 33436672⟩
  | 2, 2 => ⟨-23291032, 37924992⟩
  | 2, 3 => ⟨-12649856, -4360704⟩
  | 3, 0 => ⟨1351680, 3840128⟩
  | 3, 1 => ⟨4334080, -3784320⟩
  | 3, 2 => ⟨-36354688, 8943104⟩
  | 3, 3 => ⟨99261288, 74271872⟩

def Zn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨8304179, 39590720⟩
  | 0, 1 => ⟨-13007232, 21585408⟩
  | 0, 2 => ⟨747008, -2193920⟩
  | 0, 3 => ⟨1234176, -404992⟩
  | 1, 0 => ⟨-22808192, -5906944⟩
  | 1, 1 => ⟨18740787, 32669376⟩
  | 1, 2 => ⟨-12886272, 7936768⟩
  | 1, 3 => ⟨-8641408, 1108096⟩
  | 2, 0 => ⟨5052928, -7698944⟩
  | 2, 1 => ⟨-12623616, 7854848⟩
  | 2, 2 => ⟨21149235, 33945920⟩
  | 2, 3 => ⟨-3684352, 18960768⟩
  | 3, 0 => ⟨1305344, -749056⟩
  | 3, 1 => ⟨-1844352, -694144⟩
  | 3, 2 => ⟨-16582656, -13020800⟩
  | 3, 3 => ⟨8582707, 41883456⟩

def B00n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨344446176630954, 7193050730733312⟩
  | 0, 1 => ⟨377552637962240, 4835346813524736⟩
  | 0, 2 => ⟨2967620846409088, -1284640468255360⟩
  | 0, 3 => ⟨1431948164720384, 616061521488896⟩
  | 1, 0 => ⟨3738803996743680, 2681950827485952⟩
  | 1, 1 => ⟨-959187509684054, -124893261952512⟩
  | 1, 2 => ⟨-2724145731772928, 7089749597646080⟩
  | 1, 3 => ⟨-2399917933248640, 1648195609173632⟩
  | 2, 0 => ⟨-2035305881867648, -2599120038412928⟩
  | 2, 1 => ⟨3531539043738112, 5323293246713088⟩
  | 2, 2 => ⟨-3308397464192854, 2803379137769600⟩
  | 2, 3 => ⟨4244365832262144, -41930561236736⟩
  | 3, 0 => ⟨-2052748484142848, 126143015627776⟩
  | 3, 1 => ⟨4805402337411200, -479347401793920⟩
  | 3, 2 => ⟨-82332175831552, -1112641946103552⟩
  | 3, 3 => ⟨-3565806376421206, 6856884286533760⟩

def B01n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨336259367333205, 7137591555612800⟩
  | 0, 1 => ⟨376081640695168, 4881672525312128⟩
  | 0, 2 => ⟨2967830827435392, -1442152837706240⟩
  | 0, 3 => ⟨1427086448779648, 658010612867968⟩
  | 1, 0 => ⟨3675129630399104, 2779426023351168⟩
  | 1, 1 => ⟨-875462895688960, -36813814887808⟩
  | 1, 2 => ⟨-2731345963603115, 7159437817564416⟩
  | 1, 3 => ⟨-2280491257749248, 1592828484621056⟩
  | 2, 0 => ⟨-2131463767860608, -2675401423867776⟩
  | 2, 1 => ⟨3479351603047765, 5282785736303104⟩
  | 2, 2 => ⟨-3170740183868160, 2781166820985472⟩
  | 2, 3 => ⟨4344576892770304, -96809531823488⟩
  | 3, 0 => ⟨-2083398933356928, 47414491374464⟩
  | 3, 1 => ⟨4838691558197248, -439614623727616⟩
  | 3, 2 => ⟨-67984357236992, -1044263981640960⟩
  | 3, 3 => ⟨-3579097591559339, 6826498076203520⟩

def B10n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-4859693418561992, -8488329617886080⟩
  | 0, 1 => ⟨-2572419088901120, 5412403541118976⟩
  | 0, 2 => ⟨240151681083136, 1941126796423168⟩
  | 0, 3 => ⟨1536545505671168, -422742113210368⟩
  | 1, 0 => ⟨-5822246746332160, -1794985968693248⟩
  | 1, 1 => ⟨-1461563346223560, -8547847466579840⟩
  | 1, 2 => ⟨-3709891779074048, 1739081214953472⟩
  | 1, 3 => ⟨-1594883924901120, 2508264378346496⟩
  | 2, 0 => ⟨-1951528337460224, -62860524568064⟩
  | 2, 1 => ⟨-3234364221450240, 1034908083030016⟩
  | 2, 2 => ⟨1309157201169720, -9832129133656960⟩
  | 2, 3 => ⟨-2095230565220352, 4488341873271808⟩
  | 3, 0 => ⟨-955047020918784, 743679978647552⟩
  | 3, 1 => ⟨-3913315934922752, -380212485538304⟩
  | 3, 2 => ⟨-3280273263656960, -2897864346000384⟩
  | 3, 3 => ⟨-2635818318803656, -9758857217960832⟩

def B11n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-4913459284849808, -8425722796117760⟩
  | 0, 1 => ⟨-2605737055294464, 5439032990907648⟩
  | 0, 2 => ⟨160837847374080, 1998846759565312⟩
  | 0, 3 => ⟨1358736252518400, -548338662703872⟩
  | 1, 0 => ⟨-5806720027744512, -1874956243847168⟩
  | 1, 1 => ⟨-1350873836932864, -8575935737362432⟩
  | 1, 2 => ⟨-3683880594797712, 1644476673785088⟩
  | 1, 3 => ⟨-1838335015522048, 2475280462298112⟩
  | 2, 0 => ⟨-1862342562868224, -168727160472320⟩
  | 2, 1 => ⟨-3106492228220048, 1117198267183360⟩
  | 2, 2 => ⟨1322053463232256, -9797767992162304⟩
  | 2, 3 => ⟨-2098247698241536, 4597171731979008⟩
  | 3, 0 => ⟨-1009242896695296, 1022153749888256⟩
  | 3, 1 => ⟨-3921269089626112, -292093626852608⟩
  | 3, 2 => ⟨-3283318418436352, -3012155289420800⟩
  | 3, 3 => ⟨-2743916144063632, -9668473842969344⟩

def AYn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-3404359751580008, 3126118865830272⟩
  | 0, 1 => ⟨-2317119054477824, -689132555828352⟩
  | 0, 2 => ⟨-1030685892477056, 1750453366739456⟩
  | 0, 3 => ⟨-644736184249344, 89562533432192⟩
  | 1, 0 => ⟨345543802501632, -3160624513989760⟩
  | 1, 1 => ⟨-2548847252846952, 1297439360226688⟩
  | 1, 2 => ⟨432777471644288, 3380372964227072⟩
  | 1, 3 => ⟨-730463288416768, 1148748050577024⟩
  | 2, 0 => ⟨-515171273604992, -36381489622528⟩
  | 2, 1 => ⟨858515596471680, 3932649747904512⟩
  | 2, 2 => ⟨-3388925699602792, -891516006709888⟩
  | 2, 3 => ⟨-1701171553084032, 336488488178176⟩
  | 3, 0 => ⟨53599390034944, 124519871728512⟩
  | 3, 1 => ⟨-573875968255488, -1095583482169728⟩
  | 3, 2 => ⟨257792216949376, -1915631054319104⟩
  | 3, 3 => ⟨-1369887226591592, 4959398189597056⟩

def CZn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-1011843490164143, 3375790571712128⟩
  | 0, 1 => ⟨-918008652326016, 3291957624256896⟩
  | 0, 2 => ⟨1706776570069888, -1314391277651200⟩
  | 0, 3 => ⟨932982692365440, 7463518184448⟩
  | 1, 0 => ⟨3308692760454272, 754866102925696⟩
  | 1, 1 => ⟨-2367576946937263, 1283649479466112⟩
  | 1, 2 => ⟨-431440497330176, 3026698297453952⟩
  | 1, 3 => ⟨-954596359261184, 762884211178752⟩
  | 2, 0 => ⟨-2090887123157888, -328395333747968⟩
  | 2, 1 => ⟨1630689010337792, 2463569503776128⟩
  | 2, 2 => ⟨-3210341397319087, 2209982916488192⟩
  | 2, 3 => ⟨813025789832448, 742587435073280⟩
  | 3, 0 => ⟨-502124121998464, 970513409270784⟩
  | 3, 1 => ⟨1367878520343552, -280040624407296⟩
  | 3, 2 => ⟨475487141712640, -454509229457664⟩
  | 3, 3 => ⟨-3263662856678831, 3922121365370368⟩

def M23n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨7544187076161380887886865976368, -21989432146730004058454643526912⟩
  | 0, 1 => ⟨-15732540573998014922177160508416, -17040720910121320894991601529856⟩
  | 0, 2 => ⟨17400454001511479845423843736448, -6356425117996806139366888141440⟩
  | 0, 3 => ⟨2262383096268663560455250165760, -5751724955998610855860261240832⟩
  | 1, 0 => ⟨-16489299149919880073992954678272, 5467113783644467679341318999040⟩
  | 1, 1 => ⟨18204068165842696434572244274224, -19828746709012521129487998389504⟩
  | 1, 2 => ⟨-19838907051299711176529315872768, -2864981697503077555918293712896⟩
  | 1, 3 => ⟨5926332131746825349403646245760, -11909262739332102238624866054784⟩
  | 2, 0 => ⟨14186240947783226296659019334784, 4016063545276985338373629037952⟩
  | 2, 1 => ⟨4146564705529143113000723169280, 9368061365829958251532999475200⟩
  | 2, 2 => ⟨-8878172307787363016731612541904, -32143609199666959345935345974528⟩
  | 2, 3 => ⟨-11276210548344629588522598102016, -7519639937254908651281269158912⟩
  | 3, 0 => ⟨-1116962851928909190500481843200, -12393567220899172445779393626112⟩
  | 3, 1 => ⟨11303491810801075035192902108288, 19614413347772376314735173045632⟩
  | 3, 2 => ⟨-4994515115006919782382712491008, 2799537426852875559338223307776⟩
  | 3, 3 => ⟨-9905242572035858175245099987920, -25518335324053789211223307697408⟩

def v0gi : Fin 4 → GI
  | 0 => ⟨-3, 3⟩
  | 1 => ⟨32, -2⟩
  | 2 => ⟨-32, 1⟩
  | 3 => ⟨-4, -3⟩

def y2gi : Fin 4 → GI
  | 0 => ⟨-196305290204211325, 348006985145007101⟩
  | 1 => ⟨91113097322641696, -456000013103524223⟩
  | 2 => ⟨440860399599094240, 118299525469523968⟩
  | 3 => ⟨395257648285991812, -26052231773663741⟩

def y3gi : Fin 4 → GI
  | 0 => ⟨-95202516025078904, 248545294010933368⟩
  | 1 => ⟨183551839049745408, -691515409199263232⟩
  | 2 => ⟨-207005208198359936, 677828565520305240⟩
  | 3 => ⟨-72274066312024864, 259370567797846024⟩

def z3gi : Fin 4 → GI
  | 0 => ⟨-7889615103495409879383764142753254105458401755776, 25832794051564110945459586813188490272103886291584⟩
  | 1 => ⟨-1450180704428565618900376740987199683102091746304, -31303282064511669285665815329003059291900531323904⟩
  | 2 => ⟨31281564130970487296713334726835250813403599110144, 250469113893182472351330700982943294825852213376⟩
  | 3 => ⟨25296027748328856353281829100408398217990724760064, -8003752576018138763361645614724659607984670187136⟩

def z2gi : Fin 4 → GI
  | 0 => ⟨-6518192654608488996054581814869707624376549740656, 10165236700584348289448323606721942172202749634160⟩
  | 1 => ⟨14751714563104742424905146031155032083152197952384, -27001313191928770087207350060780644799133607545936⟩
  | 2 => ⟨-15892696894512026825695553818760308343640178190336, 26259399402376262833270121248607975205964624654592⟩
  | 3 => ⟨-5586285613082132685087271504914069932596154556608, 10366425363426448803066016095866053365593854247952⟩

def u3gi : Fin 4 → GI
  | 0 => ⟨-580488198315191355594461779440120956554633888481101569661327122046109945416672512, 1006969019992503649362767020494012770919473260341858155516960452906348126049920256⟩
  | 1 => ⟨265921674849948746580048860862495373907989855260247490986556280674413274248323072, -1334757162714915714972434361327784915742290645582467755179888465364407389219354368⟩
  | 2 => ⟨1306939902407279734967392300895740555835681860323924518738068167745857386796474368, 347087323096254208887335251741610133366610811852397619439867445267546746128433152⟩
  | 3 => ⟨1155354502094614763923480114228540596449629355371590526341451363879221308160910336, -82207843803771154121511557511313391550527025816693254155716121796408238021862656⟩

def Rchol : Fin 16 → Fin 16 → GI
  | 0, 0 => ⟨9332, 0⟩
  | 0, 4 => ⟨-1798, 0⟩
  | 0, 8 => ⟨-2592, -334⟩
  | 0, 9 => ⟨-861, -1431⟩
  | 0, 10 => ⟨881, 812⟩
  | 0, 11 => ⟨-105, 739⟩
  | 0, 12 => ⟨-2832, -219⟩
  | 0, 13 => ⟨-1196, -1304⟩
  | 0, 14 => ⟨-259, -504⟩
  | 0, 15 => ⟨76, -343⟩
  | 1, 1 => ⟨9332, 0⟩
  | 1, 5 => ⟨-1798, 0⟩
  | 1, 8 => ⟨-1738, -277⟩
  | 1, 9 => ⟨17, 351⟩
  | 1, 10 => ⟨-1823, -1433⟩
  | 1, 11 => ⟨313, -1725⟩
  | 1, 12 => ⟨1100, -1348⟩
  | 1, 13 => ⟨-2425, 680⟩
  | 1, 14 => ⟨-131, -977⟩
  | 1, 15 => ⟨-587, -979⟩
  | 2, 2 => ⟨9332, 0⟩
  | 2, 6 => ⟨-1798, 0⟩
  | 2, 8 => ⟨551, -1036⟩
  | 2, 9 => ⟨-2644, 779⟩
  | 2, 10 => ⟨-1111, 1115⟩
  | 2, 11 => ⟨400, 62⟩
  | 2, 12 => ⟨539, -179⟩
  | 2, 13 => ⟨-5, -1190⟩
  | 2, 14 => ⟨-2417, 1567⟩
  | 2, 15 => ⟨-1169, -500⟩
  | 3, 3 => ⟨9332, 0⟩
  | 3, 7 => ⟨-1798, 0⟩
  | 3, 8 => ⟨-181, -536⟩
  | 3, 9 => ⟨-666, 820⟩
  | 3, 10 => ⟨139, -1534⟩
  | 3, 11 => ⟨-2585, 1090⟩
  | 3, 12 => ⟨80, 456⟩
  | 3, 13 => ⟨460, -731⟩
  | 3, 14 => ⟨917, -1108⟩
  | 3, 15 => ⟨-2889, 523⟩
  | 4, 4 => ⟨9157, 0⟩
  | 4, 8 => ⟨-3130, -401⟩
  | 4, 9 => ⟨-1085, -1718⟩
  | 4, 10 => ⟨1096, 1025⟩
  | 4, 11 => ⟨-100, 912⟩
  | 4, 12 => ⟨-3432, -288⟩
  | 4, 13 => ⟨-1472, -1571⟩
  | 4, 14 => ⟨-332, -576⟩
  | 4, 15 => ⟨160, -467⟩
  | 5, 5 => ⟨9157, 0⟩
  | 5, 8 => ⟨-2130, -338⟩
  | 5, 9 => ⟨-9, 393⟩
  | 5, 10 => ⟨-2202, -1721⟩
  | 5, 11 => ⟨367, -2109⟩
  | 5, 12 => ⟨1340, -1651⟩
  | 5, 13 => ⟨-2940, 860⟩
  | 5, 14 => ⟨-121, -1164⟩
  | 5, 15 => ⟨-691, -1204⟩
  | 6, 6 => ⟨9157, 0⟩
  | 6, 8 => ⟨728, -1255⟩
  | 6, 9 => ⟨-3240, 947⟩
  | 6, 10 => ⟨-1338, 1305⟩
  | 6, 11 => ⟨462, 68⟩
  | 6, 12 => ⟨661, -246⟩
  | 6, 13 => ⟨-29, -1427⟩
  | 6, 14 => ⟨-2927, 1904⟩
  | 6, 15 => ⟨-1451, -594⟩
  | 7, 7 => ⟨9157, 0⟩
  | 7, 8 => ⟨-236, -651⟩
  | 7, 9 => ⟨-786, 955⟩
  | 7, 10 => ⟨192, -1900⟩
  | 7, 11 => ⟨-3130, 1331⟩
  | 7, 12 => ⟨41, 522⟩
  | 7, 13 => ⟨519, -949⟩
  | 7, 14 => ⟨1143, -1362⟩
  | 7, 15 => ⟨-3500, 595⟩
  | 8, 8 => ⟨7633, 0⟩
  | 8, 9 => ⟨1, 1⟩
  | 8, 10 => ⟨-7, 2⟩
  | 8, 12 => ⟨-2298, -2518⟩
  | 8, 13 => ⟨-4545, -734⟩
  | 8, 14 => ⟨1268, -1649⟩
  | 8, 15 => ⟨-461, -243⟩
  | 9, 9 => ⟨7633, 0⟩
  | 9, 11 => ⟨-7, 2⟩
  | 9, 12 => ⟨-1181, 2367⟩
  | 9, 13 => ⟨-19, -3031⟩
  | 9, 14 => ⟨-3519, 1252⟩
  | 9, 15 => ⟨-1728, -2535⟩
  | 10, 10 => ⟨7631, 0⟩
  | 10, 11 => ⟨2, 1⟩
  | 10, 12 => ⟨2411, -2190⟩
  | 10, 13 => ⟨190, 1399⟩
  | 10, 14 => ⟨-4032, -2835⟩
  | 10, 15 => ⟨-1553, 589⟩
  | 11, 11 => ⟨7630, 0⟩
  | 11, 12 => ⟨-1591, -1481⟩
  | 11, 13 => ⟨2979, 1439⟩
  | 11, 14 => ⟨816, -414⟩
  | 11, 15 => ⟨-4370, -1358⟩
  | 12, 12 => ⟨4935, 0⟩
  | 12, 13 => ⟨878, 44⟩
  | 12, 14 => ⟨-845, -13⟩
  | 12, 15 => ⟨-332, -39⟩
  | 13, 13 => ⟨3760, 0⟩
  | 13, 14 => ⟨3170, -122⟩
  | 13, 15 => ⟨1262, -31⟩
  | 14, 14 => ⟨2022, 0⟩
  | 14, 15 => ⟨-4255, -201⟩
  | 15, 15 => ⟨2228, 0⟩
  | _, _ => 0

def normV2Int : ℤ := 4192
def N01Int : ℤ := 24534754313419934299190626055225
def N23Int : ℤ := 38326387640764185652717590131776
def DGInt : ℤ := 940328504487043563293378194869920344122281768192812846803329600
def m0Int : ℤ := 56804834062173350801572318882505876940004128350687337355073702213120
def m1Int : ℤ := 97416659660648661302448396152828764104843653357084436593859666268928
def m2Int : ℤ := 166569015535259623935621221994503215656744683560247480382402707434861729609971233931222965243391056818068821794982461162931146326016
def m3Int : ℤ := 285686414098856253600049952768205810621377972918913418414393617859926186644932284344590092336269367126901501932564180585515720572928

private def Pgi (K : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=
  fun i j => (if i = j then GI.ofInt hScale else 0) + K i j
private def Qgi (K : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=
  fun i j => (if i = j then GI.ofInt hScale else 0) - K i j

private theorem hskew_all : (∀ i j : Fin 4, K0 i j = -(GI.conj (K0 j i))) ∧
    (∀ i j : Fin 4, K1 i j = -(GI.conj (K1 j i))) ∧
    (∀ i j : Fin 4, K2 i j = -(GI.conj (K2 j i))) ∧
    (∀ i j : Fin 4, K3 i j = -(GI.conj (K3 j i))) := by decide +kernel

private theorem hd_ne : d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ d3 ≠ 0 := by decide +kernel

private theorem hinv_0 : GI.mat4Mul (Pgi K0) R0 = GI.mat4Scale d0 GI.mat4Id := by
  funext i j; revert i j; decide +kernel
private theorem hinv_1 : GI.mat4Mul (Pgi K1) R1 = GI.mat4Scale d1 GI.mat4Id := by
  funext i j; revert i j; decide +kernel
private theorem hinv_2 : GI.mat4Mul (Pgi K2) R2 = GI.mat4Scale d2 GI.mat4Id := by
  funext i j; revert i j; decide +kernel
private theorem hinv_3 : GI.mat4Mul (Pgi K3) R3 = GI.mat4Scale d3 GI.mat4Id := by
  funext i j; revert i j; decide +kernel

private theorem hW_0 : GI.mat4Mul (Pgi K0) Wn = GI.mat4Scale d0 (Qgi K0) := by
  funext i j; revert i j; decide +kernel
private theorem hW_1 : GI.mat4Mul (Pgi K1) Xn = GI.mat4Scale d1 (Qgi K1) := by
  funext i j; revert i j; decide +kernel
private theorem hW_2 : GI.mat4Mul (Pgi K2) Yn = GI.mat4Scale d2 (Qgi K2) := by
  funext i j; revert i j; decide +kernel
private theorem hW_3 : GI.mat4Mul (Pgi K3) Zn = GI.mat4Scale d3 (Qgi K3) := by
  funext i j; revert i j; decide +kernel

private theorem hB00_gi : ∀ q p : Fin 4, B00n q p =
    GI.sum4 (fun r => GI.conj (Wn r ⟨2 * (r.val / 2) + q.val / 2, by omega⟩) *
      GI.conj (Xn p ⟨2 * (r.val % 2) + q.val % 2, by omega⟩)) := by decide +kernel
private theorem hB01_gi : ∀ q p : Fin 4, B01n q p =
    GI.sum4 (fun r => GI.conj (Wn p ⟨2 * (r.val / 2) + q.val / 2, by omega⟩) *
      GI.conj (Xn r ⟨2 * (r.val % 2) + q.val % 2, by omega⟩)) := by decide +kernel
private theorem hB10_gi : ∀ q p : Fin 4, B10n q p =
    GI.sum4 (fun r => GI.conj (Yn r ⟨2 * (r.val % 2) + q.val / 2, by omega⟩) *
      GI.conj (Zn p ⟨2 * (r.val / 2) + q.val % 2, by omega⟩)) := by decide +kernel
private theorem hB11_gi : ∀ q p : Fin 4, B11n q p =
    GI.sum4 (fun r => GI.conj (Yn p ⟨2 * (r.val % 2) + q.val / 2, by omega⟩) *
      GI.conj (Zn r ⟨2 * (r.val / 2) + q.val % 2, by omega⟩)) := by decide +kernel
private theorem hAY_gi : AYn = GI.mat4Mul (GI.mat4ConjT Wn) Yn := by
  funext i j; revert i j; decide +kernel
private theorem hCZ_gi : CZn = GI.mat4Mul (GI.mat4ConjT Xn) Zn := by
  funext i j; revert i j; decide +kernel
private theorem hM23_gi : ∀ q p : Fin 4, M23n q p =
    GI.sum4 (fun r => AYn ⟨2 * (r.val / 2) + q.val / 2, by omega⟩
        ⟨2 * (r.val % 2) + p.val / 2, by omega⟩ *
      CZn ⟨2 * (r.val % 2) + q.val % 2, by omega⟩
        ⟨2 * (r.val / 2) + p.val % 2, by omega⟩) := by decide +kernel

private theorem hy2_gi : ∀ i : Fin 4, y2gi i = GI.mat4Vec B00n v0gi i + GI.mat4Vec B01n v0gi i := by
  decide +kernel
private theorem hy3_gi : ∀ i : Fin 4, y3gi i = GI.mat4Vec B10n v0gi i + GI.mat4Vec B11n v0gi i := by
  decide +kernel
private theorem hz3_gi : z3gi = GI.mat4Vec M23n y3gi := by funext i; revert i; decide +kernel
private theorem hz2_gi : z2gi = GI.mat4Vec (GI.mat4ConjT M23n) y2gi := by funext i; revert i; decide +kernel
private theorem hu3_gi : u3gi = GI.mat4Vec M23n z2gi := by funext i; revert i; decide +kernel

private theorem hnorm_gi : 2 * (GI.dot4 v0gi v0gi).re = normV2Int := by decide +kernel
private theorem hN_gi : d0.normSq * d1.normSq = N01Int ∧ d2.normSq * d3.normSq = N23Int ∧
    N01Int * N23Int = DGInt := by decide +kernel
private theorem hm0_gi : N23Int * (GI.dot4 y2gi y2gi).re + N01Int * (GI.dot4 y3gi y3gi).re = m0Int := by
  decide +kernel
private theorem hm1_gi : 2 * (GI.dot4 y2gi z3gi).re = m1Int := by decide +kernel
private theorem hm2_gi : N01Int * (GI.dot4 z3gi z3gi).re + N23Int * (GI.dot4 z2gi z2gi).re = m2Int := by
  decide +kernel
private theorem hm3_gi : 2 * (GI.dot4 z3gi u3gi).re = m3Int := by decide +kernel

def Gnum : Fin 16 → Fin 16 → GI := fun i j =>
  let scB0 := GI.smulInt N23Int (d0 * d1)
  let scB1 := GI.smulInt N01Int (d2 * d3)
  let scM  := (d0 * d1) * (GI.conj d2 * GI.conj d3)
  if hi1 : i.val < 4 then
    if hj1 : 4 ≤ j.val ∧ j.val < 8 then if i.val = j.val - 4 then GI.ofInt DGInt else 0
    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scB0 * B00n ⟨j.val - 8, by omega⟩ ⟨i.val, hi1⟩)
    else if hj3 : 12 ≤ j.val then GI.conj (scB1 * B10n ⟨j.val - 12, by omega⟩ ⟨i.val, hi1⟩)
    else 0
  else if hi2 : i.val < 8 then
    if hj0 : j.val < 4 then if i.val - 4 = j.val then GI.ofInt DGInt else 0
    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scB0 * B01n ⟨j.val - 8, by omega⟩ ⟨i.val - 4, by omega⟩)
    else if hj3 : 12 ≤ j.val then GI.conj (scB1 * B11n ⟨j.val - 12, by omega⟩ ⟨i.val - 4, by omega⟩)
    else 0
  else if hi3 : i.val < 12 then
    if hj0 : j.val < 4 then scB0 * B00n ⟨i.val - 8, by omega⟩ ⟨j.val, hj0⟩
    else if hj1 : j.val < 8 then scB0 * B01n ⟨i.val - 8, by omega⟩ ⟨j.val - 4, by omega⟩
    else if hj3 : 12 ≤ j.val then scM * M23n ⟨i.val - 8, by omega⟩ ⟨j.val - 12, by omega⟩
    else 0
  else
    if hj0 : j.val < 4 then scB1 * B10n ⟨i.val - 12, by omega⟩ ⟨j.val, hj0⟩
    else if hj1 : j.val < 8 then scB1 * B11n ⟨i.val - 12, by omega⟩ ⟨j.val - 4, by omega⟩
    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scM * M23n ⟨j.val - 8, by omega⟩ ⟨i.val - 12, by omega⟩)
    else 0

private theorem hGnum_herm : ∀ i j : Fin 16, Gnum i j = GI.conj (Gnum j i) := by decide +kernel

private theorem hGnum_dd : ∀ i : Fin 16,
    let Delta : Fin 16 → Fin 16 → GI := fun a b =>
      GI.smulInt (4096 * 4096) ((if a = b then GI.ofInt (5197 * DGInt) else 0) -
        GI.smulInt 1000 (Gnum a b)) -
      GI.smulInt (1000 * DGInt) (GI.mat16Mul (GI.mat16ConjT Rchol) Rchol a b)
    GI.sum16Int (fun j => if j = i then 0 else GI.l1 (Delta i j)) ≤ (Delta i i).re := by
  decide +kernel

noncomputable def Wmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d0)⁻¹ • GI.mat4ToC Wn
noncomputable def Xmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d1)⁻¹ • GI.mat4ToC Xn
noncomputable def Ymat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d2)⁻¹ • GI.mat4ToC Yn
noncomputable def Zmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d3)⁻¹ • GI.mat4ToC Zn

theorem Wmat_unitary : Wmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  cayley_unitary_of_int hScale K0 R0 Wn d0 hskew_all.1 hd_ne.1 hinv_0 hW_0
theorem Xmat_unitary : Xmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  cayley_unitary_of_int hScale K1 R1 Xn d1 hskew_all.2.1 hd_ne.2.1 hinv_1 hW_1
theorem Ymat_unitary : Ymat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  cayley_unitary_of_int hScale K2 R2 Yn d2 hskew_all.2.2.1 hd_ne.2.2.1 hinv_2 hW_2
theorem Zmat_unitary : Zmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  cayley_unitary_of_int hScale K3 R3 Zn d3 hskew_all.2.2.2 hd_ne.2.2.2 hinv_3 hW_3

noncomputable def Ustrat : Challenge → Matrix (Reg 1) (Reg 1) ℂ := stratU Wmat Xmat Ymat Zmat
noncomputable def Vstrat : Challenge → Matrix (Reg 1) (Reg 1) ℂ := stratV Wmat Xmat Ymat Zmat

theorem Ustrat_unitary : ∀ x, Ustrat x ∈ Matrix.unitaryGroup (Reg 1) ℂ :=
  stratU_unitary Wmat_unitary Ymat_unitary
theorem Vstrat_unitary : ∀ x, Vstrat x ∈ Matrix.unitaryGroup (Reg 1) ℂ :=
  stratV_unitary Xmat_unitary Zmat_unitary

noncomputable def vVec : EndSpace 1 1 := WithLp.toLp 2 fun t => match t with
  | .inl f => GI.toC (v0gi (fin4EquivFree1.symm f))
  | .inr f => GI.toC (v0gi (fin4EquivFree1.symm f))

private theorem hB00_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (B00n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B00_eq, hB00_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Wmat, Xmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB01_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (B01n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B01_eq, hB01_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Wmat, Xmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB10_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (B10n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B10_eq, hB10_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Ymat, Zmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB11_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (B11n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B11_eq, hB11_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Ymat, Zmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hM23_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) := by
  have hWY : Wmatᴴ * Ymat = (star (GI.toC d0) * GI.toC d2)⁻¹ • GI.mat4ToC AYn := by
    rw [hAY_gi, GI.mat4ToC_mul, GI.mat4ToC_conjT]
    simp only [Wmat, Ymat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, _root_.mul_inv_rev]
  have hXZ : Xmatᴴ * Zmat = (star (GI.toC d1) * GI.toC d3)⁻¹ • GI.mat4ToC CZn := by
    rw [hCZ_gi, GI.mat4ToC_mul, GI.mat4ToC_conjT]
    simp only [Xmat, Zmat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, _root_.mul_inv_rev]
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_M23_eq, hWY, hXZ, hM23_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, GI.toC_mul, star_mul', _root_.mul_inv_rev, pair4]
  ring

private theorem hE01_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    if q = p then 1 else 0 :=
  block_E01_eq Wmat Xmat Ymat Zmat q p

private theorem hE10_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    if q = p then 1 else 0 := by
  have h := congrArg star (hE01_eq p q)
  have hl : star (((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 p) (fin4EquivFree1 q)) =
      ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
        (fin4EquivFree1 q) (fin4EquivFree1 p) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hl] at h
  by_cases hqp : q = p
  · subst hqp; simpa using h
  · have hpq : p ≠ q := Ne.symm hqp
    simpa [hqp, hpq] using h

private theorem hM32_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (GI.toC d0 * GI.toC d1 * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (GI.mat4ConjT M23n q p) := by
  have h := congrArg star (hM23_eq p q)
  have hl : star (((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
      (fin4EquivFree1 p) (fin4EquivFree1 q)) =
      ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
        (fin4EquivFree1 q) (fin4EquivFree1 p) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hl] at h
  simpa [GI.mat4ConjT, GI.toC_conj, star_mul', star_inv₀, star_star, mul_comm, mul_left_comm,
    mul_assoc] using h

private theorem hN01_eq_C :
    (GI.toC d0 * GI.toC d1) * star (GI.toC d0 * GI.toC d1) = (N01Int : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.1
  simp only [Int.cast_mul] at h
  rw [← h, ← GI.toC_mul_conj d0, ← GI.toC_mul_conj d1]
  simp only [star_mul', star_intCast]; ring

private theorem hN23_eq_C :
    (GI.toC d2 * GI.toC d3) * star (GI.toC d2 * GI.toC d3) = (N23Int : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.2.1
  simp only [Int.cast_mul] at h
  rw [← h, ← GI.toC_mul_conj d2, ← GI.toC_mul_conj d3]
  simp only [star_mul', star_intCast]; ring

private theorem hDG_eq_C : (N01Int : ℂ) * (N23Int : ℂ) = (DGInt : ℂ) := by
  have := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.2.2
  simpa [Int.cast_mul] using this

private theorem hnorm_vVec : ‖vVec‖ ^ 2 = (normV2Int : ℝ) := by
  have h1 : ⟪vVec, vVec⟫_ℂ = ((2 * (GI.dot4 v0gi v0gi).re : ℤ) : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, vVec]
    have hs : ∀ f : FreeIdx 1 1,
        star (GI.toC (v0gi (fin4EquivFree1.symm f))) * GI.toC (v0gi (fin4EquivFree1.symm f)) =
        star (GI.toC (v0gi (fin4EquivFree1.symm f))) * GI.toC (v0gi (fin4EquivFree1.symm f)) := fun _ => rfl
    have hsum : (∑ f : FreeIdx 1 1,
        GI.toC (v0gi (fin4EquivFree1.symm f)) * star (GI.toC (v0gi (fin4EquivFree1.symm f)))) =
        GI.toC (GI.dot4 v0gi v0gi) := by
      rw [GI.dot4_toC]
      refine (Equiv.sum_comp fin4EquivFree1.symm
        (fun i => GI.toC (v0gi i) * star (GI.toC (v0gi i)))).trans ?_
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hre : (GI.dot4 v0gi v0gi).im = 0 := by decide +kernel
    rw [hsum, show GI.toC (GI.dot4 v0gi v0gi) = ((GI.dot4 v0gi v0gi).re : ℂ) from
      Complex.ext rfl (by simp [GI.toC_im, hre])]
    push_cast; ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, hnorm_gi] at h2
  simpa using h2

private theorem hvVec_ne : ‖vVec‖ ≠ 0 := by
  intro h
  have h1 := hnorm_vVec
  rw [h] at h1
  have hpos : (0 : ℤ) < normV2Int := by decide +kernel
  have : (0 : ℝ) < (normV2Int : ℝ) := by exact_mod_cast hpos
  linarith

private theorem he0_vVec : (⟪vVec, (Emat Ustrat Vstrat).toEuclideanLin vVec⟫_ℂ).re = ‖vVec‖ ^ 2 := by
  have hEv : (Emat Ustrat Vstrat).toEuclideanLin vVec = vVec := by
    ext t
    rw [Matrix.toEuclideanLin_apply]
    rcases t with f | f
    · let q := fin4EquivFree1.symm f
      have hf : f = fin4EquivFree1 q := (fin4EquivFree1.apply_symm_apply f).symm
      rw [hf]
      simp only [Emat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, vVec]
      rw [show (∑ g : FreeIdx 1 1,
          ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
            GI.toC (v0gi (fin4EquivFree1.symm g))) =
          ∑ p : Fin 4,
          ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
            (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) by
        exact (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
      simp_rw [hE01_eq]
      simp [Finset.sum_ite_eq]
    · let q := fin4EquivFree1.symm f
      have hf : f = fin4EquivFree1 q := (fin4EquivFree1.apply_symm_apply f).symm
      rw [hf]
      simp only [Emat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, vVec]
      rw [show (∑ g : FreeIdx 1 1,
          ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
            GI.toC (v0gi (fin4EquivFree1.symm g))) =
          ∑ p : Fin 4,
          ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
            (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) by
        exact (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
      simp_rw [hE10_eq]
      simp [Finset.sum_ite_eq]
  rw [hEv, re_inner_self_eq_norm_sq]

private noncomputable def hVec : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with
  | .inl f => (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f))
  | .inr f => (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f))

private noncomputable def w1Vec : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with
  | .inl f => (star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))
  | .inr f => ((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))

private theorem hBmat_vVec : (Bmat Ustrat Vstrat).toEuclideanLin vVec = hVec := by
  ext t
  rw [Matrix.toEuclideanLin_apply]
  rcases t with f | f
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Bmat, hVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, vVec, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hB00_eq, hB01_eq, mul_assoc, ← Finset.mul_sum, ← mul_add, ← GI.toC_mul,
      ← GI.toC_sum4, ← GI.toC_add]
    rw [hy2_gi q]; rfl
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Bmat, hVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, vVec, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hB10_eq, hB11_eq, mul_assoc, ← Finset.mul_sum, ← mul_add, ← GI.toC_mul,
      ← GI.toC_sum4, ← GI.toC_add]
    rw [hy3_gi q]; rfl

private theorem hMmat_hVec : (Mmat Ustrat Vstrat).toEuclideanLin hVec = w1Vec := by
  ext t
  rw [Matrix.toEuclideanLin_apply]
  rcases t with f | f
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Mmat, hVec, w1Vec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0)) (fin4EquivFree1 q) g *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm g)))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi p)) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hM23_eq]
    have hfac : ∀ p : Fin 4,
        (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi p)) =
        (star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ *
          GI.toC (M23n q p * y3gi p) := fun p => by
      rw [GI.toC_mul, ← hN23_eq_C]
      simp only [_root_.mul_inv_rev]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
    rw [hz3_gi]; rfl
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Mmat, hVec, w1Vec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1)) (fin4EquivFree1 q) g *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm g)))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi p)) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hM32_eq]
    have hfac : ∀ p : Fin 4,
        (GI.toC d0 * GI.toC d1 * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (GI.mat4ConjT M23n q p) *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi p)) =
        ((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ *
          GI.toC (GI.mat4ConjT M23n q p * y2gi p) := fun p => by
      rw [GI.toC_mul, ← hN01_eq_C]
      simp only [_root_.mul_inv_rev]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
    rw [hz2_gi]; rfl

private theorem hN_pos : (0 : ℤ) < N01Int ∧ (0 : ℤ) < N23Int ∧ (0 : ℤ) < DGInt := by decide +kernel

private theorem hm0_eq : ‖hVec‖ ^ 2 = (m0Int : ℝ) / (DGInt : ℝ) := by
  have h1 : ⟪hVec, hVec⟫_ℂ = Complex.ofReal ((m0Int : ℝ) / (DGInt : ℝ)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, hVec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f)))) =
        (N01Int : ℂ)⁻¹ * GI.toC (GI.dot4 y2gi y2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) *
          star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN01_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f)))) =
        (N23Int : ℂ)⁻¹ * GI.toC (GI.dot4 y3gi y3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) *
          star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN23_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    rw [hs1, hs2]
    have him1 : (GI.dot4 y2gi y2gi).im = 0 := by decide +kernel
    have him2 : (GI.dot4 y3gi y3gi).im = 0 := by decide +kernel
    rw [show GI.toC (GI.dot4 y2gi y2gi) = (((GI.dot4 y2gi y2gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him1]),
        show GI.toC (GI.dot4 y3gi y3gi) = (((GI.dot4 y3gi y3gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him2])]
    have h0ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
    have h2ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
    have hm : (m0Int : ℂ) = (N23Int : ℂ) * ((GI.dot4 y2gi y2gi).re : ℂ) +
        (N01Int : ℂ) * ((GI.dot4 y3gi y3gi).re : ℂ) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hm0_gi; simpa [Int.cast_add, Int.cast_mul] using this.symm
    simp only [Complex.ofReal_div, Complex.ofReal_intCast]
    rw [hm, ← hDG_eq_C]
    field_simp [h0ne, h2ne]
    try ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, Complex.ofReal_re] at h2
  exact h2

private theorem hm1_eq : (⟪hVec, w1Vec⟫_ℂ).re = (m1Int : ℝ) / (DGInt : ℝ) := by
  have hsym : ⟪hVec, w1Vec⟫_ℂ =
      (DGInt : ℂ)⁻¹ * (GI.toC (GI.dot4 y2gi z3gi) + GI.toC (GI.dot4 y3gi z2gi)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, hVec, w1Vec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f)))) =
        (DGInt : ℂ)⁻¹ * GI.toC (GI.dot4 y2gi z3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) *
          star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f)))) =
        (DGInt : ℂ)⁻¹ * GI.toC (GI.dot4 y3gi z2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) *
          star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    rw [hs1, hs2, mul_add]
  have hconj : (GI.dot4 y3gi z2gi).re = (GI.dot4 y2gi z3gi).re := by decide +kernel
  rw [hsym, show (DGInt : ℂ)⁻¹ = (((DGInt : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    GI.toC_re, hconj]
  rw [← hm1_gi]
  push_cast; ring

private theorem hm2_eq : ‖w1Vec‖ ^ 2 = (m2Int : ℝ) / ((DGInt : ℝ) ^ 2) := by
  have h1 : ⟪w1Vec, w1Vec⟫_ℂ = Complex.ofReal ((m2Int : ℝ) / ((DGInt : ℝ) ^ 2)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, w1Vec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f)))) =
        ((N01Int : ℂ) * (N23Int : ℂ) ^ 2)⁻¹ * GI.toC (GI.dot4 z3gi z3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) *
          star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN01_eq_C]
      simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))) *
        star (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f)))) =
        ((N01Int : ℂ) ^ 2 * (N23Int : ℂ))⁻¹ * GI.toC (GI.dot4 z2gi z2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) *
          star (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN23_eq_C]
      simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
    rw [hs1, hs2]
    have him1 : (GI.dot4 z3gi z3gi).im = 0 := by decide +kernel
    have him2 : (GI.dot4 z2gi z2gi).im = 0 := by decide +kernel
    rw [show GI.toC (GI.dot4 z3gi z3gi) = (((GI.dot4 z3gi z3gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him1]),
        show GI.toC (GI.dot4 z2gi z2gi) = (((GI.dot4 z2gi z2gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him2])]
    have h0ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
    have h2ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
    have hm : (m2Int : ℂ) = (N01Int : ℂ) * ((GI.dot4 z3gi z3gi).re : ℂ) +
        (N23Int : ℂ) * ((GI.dot4 z2gi z2gi).re : ℂ) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hm2_gi; simpa [Int.cast_add, Int.cast_mul] using this.symm
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast]
    rw [hm, ← hDG_eq_C]
    field_simp [h0ne, h2ne]
    try ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, Complex.ofReal_re] at h2
  exact h2

private noncomputable def w2L (f : FreeIdx 1 1) : ℂ :=
  (star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (u3gi (fin4EquivFree1.symm f))

private theorem hMmat_w1Vec_inl (f : FreeIdx 1 1) :
    (Mmat Ustrat Vstrat).toEuclideanLin w1Vec (.inl f) = w2L f := by
  let q := fin4EquivFree1.symm f
  rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm,
      Matrix.toEuclideanLin_apply]
  simp only [Mmat, w1Vec, w2L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Equiv.symm_apply_apply]
  rw [show (∑ g : FreeIdx 1 1,
      ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0)) (fin4EquivFree1 q) g *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm g)))) =
      ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
        (fin4EquivFree1 q) (fin4EquivFree1 p) *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi p)) from
      (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
        refine Finset.sum_congr rfl fun p _ => by simp)]
  simp_rw [hM23_eq]
  have hfac : ∀ p : Fin 4,
      (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi p)) =
      (star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (M23n q p * z2gi p) := fun p => by
    rw [GI.toC_mul, ← hDG_eq_C, ← hN23_eq_C]; simp only [_root_.mul_inv_rev]; ring
  simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
  rw [hu3_gi]; rfl

private theorem hm3_eq :
    (⟪w1Vec, (Mmat Ustrat Vstrat).toEuclideanLin w1Vec⟫_ℂ).re = (m3Int : ℝ) / ((DGInt : ℝ) ^ 2) := by
  let w2 := (Mmat Ustrat Vstrat).toEuclideanLin w1Vec
  let w2_L : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with | .inl f => w1Vec (.inl f) | .inr _ => 0
  let w2_R : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with | .inl _ => 0 | .inr f => w1Vec (.inr f)
  have hsplit : ⟪w1Vec, w2⟫_ℂ = ⟪w2_L, w2⟫_ℂ + ⟪w2_R, w2⟫_ℂ := by
    have : w1Vec = w2_L + w2_R := by ext (f | f) <;> simp [w2_L, w2_R]
    conv_lhs => rw [this]
    rw [inner_add_left]
  have hR_eq : (⟪w2_R, w2⟫_ℂ).re = (⟪w2_L, w2⟫_ℂ).re := by
    have hM := Mmat_isHermitian Ustrat Vstrat
    have he1 : ⟪w2_R, (Mmat Ustrat Vstrat).toEuclideanLin w1Vec⟫_ℂ =
        ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w1Vec⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
    have he2 : ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w1Vec⟫_ℂ =
        ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w2_L⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply]
      have hzero : ∀ f : FreeIdx 1 1, (Mmat Ustrat Vstrat *ᵥ w2_R.ofLp) (.inr f) = 0 := by
        intro f
        simp [Mmat, w2_R, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [w2_L, Matrix.toEuclideanLin_apply, hzero]
    have he3 : (Mmat Ustrat Vstrat).toEuclideanLin w2_R =
        WithLp.toLp 2 fun t => match t with | .inl f => w2 (.inl f) | .inr _ => 0 := by
      ext (f | f) <;> simp only [w2, Matrix.toEuclideanLin_apply, Mmat, w2_R, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    have hL_ip : ⟪w2_L, w2⟫_ℂ = ⟪w2_L, (Mmat Ustrat Vstrat).toEuclideanLin w2_R⟫_ℂ := by
      rw [he3]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, w2_L]
    have : ⟪w2_R, w2⟫_ℂ = star ⟪w2_L, w2⟫_ℂ := by
      rw [show w2 = (Mmat Ustrat Vstrat).toEuclideanLin w1Vec from rfl, he1, he2, hL_ip,
          Complex.star_def, inner_conj_symm]
    rw [this, Complex.star_def, Complex.conj_re]
  have hL_val : ⟪w2_L, w2⟫_ℂ = ((DGInt : ℂ) ^ 2)⁻¹ * GI.toC (GI.dot4 z3gi u3gi) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, w2_L,
      zero_mul, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [show ∀ f, w2 (.inl f) = w2L f from hMmat_w1Vec_inl, w1Vec, w2L]
    rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
        ((star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (u3gi i)) *
        star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) from
      Equiv.sum_comp fin4EquivFree1.symm _]
    rw [GI.dot4_toC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hDG_eq_C, ← hN01_eq_C]
    simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
  rw [hsplit, Complex.add_re, hR_eq, hL_val,
      show ((DGInt : ℂ) ^ 2)⁻¹ = ((((DGInt : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, GI.toC_re]
  rw [← hm3_gi]; push_cast; ring

private theorem hGnum_eq (i j : Fin 16) :
    (Gmat Ustrat Vstrat - (4 : ℂ) • 1) (totIdxEquivFin16.symm i) (totIdxEquivFin16.symm j) =
    (DGInt : ℂ)⁻¹ * GI.toC (Gnum i j) := by
  have hd0c : GI.toC d0 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.1
  have hd1c : GI.toC d1 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.1
  have hd2c : GI.toC d2 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.2.1
  have hd3c : GI.toC d3 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.2.2
  have h01ne : GI.toC d0 * GI.toC d1 ≠ 0 := mul_ne_zero hd0c hd1c
  have h23ne : GI.toC d2 * GI.toC d3 ≠ 0 := mul_ne_zero hd2c hd3c
  have h01sne : star (GI.toC d0 * GI.toC d1) ≠ 0 := star_ne_zero.mpr h01ne
  have h23sne : star (GI.toC d2 * GI.toC d3) ≠ 0 := star_ne_zero.mpr h23ne
  have hN01ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
  have hN23ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
  have hDGne : (DGInt : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.2.ne'
  have hGsub := Gmat_sub_four Ustrat_unitary Vstrat_unitary
  rw [hGsub]
  have hrev_b : ∀ (x y : Challenge) (q p : Fin 4),
      ((Cmat Ustrat Vstrat y)ᴴ * Cmat Ustrat Vstrat x) (fin4EquivFree1 q) (fin4EquivFree1 p) =
      star (((Cmat Ustrat Vstrat x)ᴴ * Cmat Ustrat Vstrat y) (fin4EquivFree1 p) (fin4EquivFree1 q)) := by
    intro x y q p
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  have htot_eq : ∀ k : Fin 16,
      totIdxEquivFin16.symm k =
        if h1 : k.val < 4 then .inl (.inl (fin4EquivFree1 ⟨k.val, h1⟩))
        else if h2 : k.val < 8 then .inl (.inr (fin4EquivFree1 ⟨k.val - 4, by omega⟩))
        else if h3 : k.val < 12 then .inr (.inl (fin4EquivFree1 ⟨k.val - 8, by omega⟩))
        else .inr (.inr (fin4EquivFree1 ⟨k.val - 12, by omega⟩)) := fun _ => rfl
  rw [htot_eq i, htot_eq j]
  dsimp only [Gnum]
  by_cases hi1 : i.val < 4 <;> by_cases hj1 : j.val < 4
  · simp [hi1, hj1, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
      show ¬(8 ≤ j.val ∧ j.val < 12) by omega, show ¬(12 ≤ j.val) by omega, Emat]
  · by_cases hj2 : j.val < 8
    · simp only [hi1, hj1, hj2, show 4 ≤ j.val ∧ j.val < 8 by omega, ↓reduceDIte, ↓reduceIte,
        Matrix.fromBlocks_apply₁₁, Emat, Matrix.fromBlocks_apply₁₂, hE01_eq]
      by_cases heq : i.val = j.val - 4
      · have hfeq : (⟨i.val, hi1⟩ : Fin 4) = ⟨j.val - 4, by omega⟩ := Fin.ext heq
        simp [heq, hfeq, hDGne]
      · have hfne : (⟨i.val, hi1⟩ : Fin 4) ≠ ⟨j.val - 4, by omega⟩ := fun h => heq (congrArg Fin.val h)
        simp [heq, hfne]
    · by_cases hj3 : j.val < 12
      · simp only [hi1, hj1, hj2, hj3, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
          show 8 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
          hB00_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c, h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hj1, hj2, hj3, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
          show ¬(8 ≤ j.val ∧ j.val < 12) by omega, show 12 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₁,
          hB10_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd2c, hd3c, star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
  · by_cases hi2 : i.val < 8
    · simp only [hi1, hi2, hj1, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
        Emat, Matrix.fromBlocks_apply₂₁, hE10_eq]
      by_cases heq : i.val - 4 = j.val
      · have hfeq : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨j.val, hj1⟩ := Fin.ext heq
        simp [heq, hfeq, hDGne]
      · have hfne : (⟨i.val - 4, by omega⟩ : Fin 4) ≠ ⟨j.val, hj1⟩ := fun h => heq (congrArg Fin.val h)
        simp [heq, hfne]
    · by_cases hi3 : i.val < 12
      · simp only [hi1, hi2, hi3, hj1, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₁₁, hB00_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN01_eq_C]; field_simp [h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₂₁, hB10_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN23_eq_C]; field_simp [h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
  · by_cases hi2 : i.val < 8 <;> by_cases hj2 : j.val < 8
    · simp [hi1, hi2, hj1, hj2, show ¬(8 ≤ j.val ∧ j.val < 12) by omega,
        show ¬(12 ≤ j.val) by omega, Emat]
    · by_cases hj3 : j.val < 12
      · simp only [hi1, hi2, hj1, hj2, hj3, show 8 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂,
          hB01_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c, h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hj1, hj2, hj3, show ¬(8 ≤ j.val ∧ j.val < 12) by omega,
          show 12 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂,
          hB11_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd2c, hd3c, star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
    · by_cases hi3 : i.val < 12
      · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₁₂, hB01_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN01_eq_C]; field_simp [h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₂₂, hB11_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN23_eq_C]; field_simp [h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
    · by_cases hi3 : i.val < 12 <;> by_cases hj3 : j.val < 12
      · simp [hi1, hi2, hi3, hj1, hj2, hj3, show ¬(12 ≤ j.val) by omega, Mmat]
      · simp only [hi1, hi2, hi3, hj1, hj2, hj3, show 12 ≤ j.val by omega, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂, Mmat, Matrix.fromBlocks_apply₁₂, hM23_eq,
          GI.toC_mul, GI.toC_conj, star_mul']
        rw [← hDG_eq_C, ← hN01_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, hd2c, hd3c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c,
          star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h01ne, h01sne, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, hj2, hj3, show 8 ≤ j.val by omega, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂, Mmat, Matrix.fromBlocks_apply₂₁, hM32_eq,
          GI.mat4ConjT, GI.toC_conj, GI.toC_mul, star_mul', star_star]
        rw [← hDG_eq_C, ← hN01_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, hd2c, hd3c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c,
          star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h01ne, h01sne, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
      · simp [hi1, hi2, hi3, hj1, hj2, hj3, show ¬(8 ≤ j.val ∧ j.val < 12) by omega, Mmat]

theorem k3_negative_control :
    ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat Ustrat Vstrat - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re ≤
        (5197 / 1000 : ℝ) * ‖w‖ ^ 2 := by
  have := gram_le_of_gi_cert Ustrat Vstrat Ustrat_unitary Vstrat_unitary
    DGInt hN_pos.2.2 Gnum hGnum_eq Rchol 4096 (by norm_num) 5197 1000 (by norm_num)
    hGnum_herm hGnum_dd
  simpa using this

theorem k3_true_excess_neg {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    ∀ v : EndSpace 1 1, ‖v‖ = 1 →
      lin (Clone2.Duality.Phase.inverse s)
        (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin v)) <
      s - (⟪v, (Emat Ustrat Vstrat).toEuclideanLin v⟫_ℂ).re :=
  true_excess_neg_of_gram_le Ustrat_unitary Vstrat_unitary
    (by linarith [(cubic_root_bounds hs hc).1]) k3_negative_control


theorem no_degree3_interval_majorant {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    let vhat : EndSpace 1 1 := ((‖vVec‖ : ℝ)⁻¹ : ℂ) • vVec
    let z : Datum Pt :=
      (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin vhat),
       s - (⟪vhat, (Emat Ustrat Vstrat).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  refine no_deg3_of_witness hs hc Ustrat_unitary Vstrat_unitary vVec hvVec_ne he0_vVec ?_
  dsimp only
  rw [hBmat_vVec, hMmat_hVec, hm0_eq, hm1_eq, hm2_eq, hm3_eq, hnorm_vVec]
  obtain ⟨hlo, hhi⟩ := cubic_root_bounds hs hc
  have hden_pos : 0 < q3Den s := by unfold q3Den; nlinarith
  have hDG_pos : (0 : ℝ) < (DGInt : ℝ) := by exact_mod_cast hN_pos.2.2
  have hv_pos : (0 : ℝ) < (normV2Int : ℝ) := by
    have : (0 : ℤ) < normV2Int := by decide +kernel
    exact_mod_cast this
  rw [lt_div_iff₀ hv_pos, lt_div_iff₀ hden_pos]
  have hD2 : (0 : ℝ) < (DGInt : ℝ) ^ 2 := by positivity
  rw [show q3c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
        q3c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
        q3c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) +
        q3c3 s * ((m3Int : ℝ) / (DGInt : ℝ) ^ 2) =
      (q3c0 s * (m0Int : ℝ) * (DGInt : ℝ) + q3c1 s * (m1Int : ℝ) * (DGInt : ℝ) +
        q3c2 s * (m2Int : ℝ) + q3c3 s * (m3Int : ℝ)) / (DGInt : ℝ) ^ 2 by
      field_simp [hDG_pos.ne']]
  rw [lt_div_iff₀ hD2]
  have hm_pos : (0 : ℝ) < (m0Int : ℝ) ∧ (0 : ℝ) < (m1Int : ℝ) ∧ (0 : ℝ) < (m2Int : ℝ) := by
    refine ⟨?_, ?_, ?_⟩ <;> exact_mod_cast (by decide +kernel : (0 : ℤ) < _)
  have hq_lo : (519704 / 100000 : ℝ) ^ 3 + 2 * (519704 / 100000) ^ 2 - 3 * (519704 / 100000) - 8 < q3c0 s ∧
      (519704 / 100000 : ℝ) ^ 2 + 2 * (519704 / 100000) - 3 < q3c1 s ∧
      (519704 / 100000 : ℝ) + 2 < q3c2 s ∧ q3c3 s = 1 := by
    unfold q3c0 q3c1 q3c2 q3c3
    exact ⟨by nlinarith, by nlinarith, by linarith, rfl⟩
  have hlhs_hi : (s - 1) * q3Den s <
      (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2 * (519705 / 100000 + 2)) := by
    unfold q3Den; nlinarith
  have hnum_gap :
      (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2 * (519705 / 100000 + 2)) *
        (normV2Int : ℝ) * (DGInt : ℝ) ^ 2 <
      ((519704 / 100000 : ℝ) ^ 3 + 2 * (519704 / 100000) ^ 2 - 3 * (519704 / 100000) - 8) *
        (m0Int : ℝ) * (DGInt : ℝ) +
      ((519704 / 100000 : ℝ) ^ 2 + 2 * (519704 / 100000) - 3) * (m1Int : ℝ) * (DGInt : ℝ) +
      ((519704 / 100000 : ℝ) + 2) * (m2Int : ℝ) + (m3Int : ℝ) := by
    norm_num [normV2Int, DGInt, m0Int, m1Int, m2Int, m3Int]
  nlinarith [mul_pos hv_pos hD2, mul_pos hm_pos.1 hDG_pos, mul_pos hm_pos.2.1 hDG_pos, hm_pos.2.2]

end Clone2.WitnessK3.K3
