import witness_k3.Cayley

/-!
# Exact Gaussian-Rational `d = (1, 1)` Obstruction Witness for Degree `k = 2` (`h = 40`)

Auto-generated from `search_r2/out_b/exact_rational_d1_k2_k3.json` by `witness_k3/gen_witness.py`.
-/

namespace Clone2.WitnessK3.K2
open Matrix Set Polynomial
open Clone2.Duality Clone2.Normal Clone2.Physical Clone2.WitnessK3
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def hScale : ℤ := 40
def d0 : GI := ⟨2294316, 1682400⟩
def d1 : GI := ⟨3195565, 7859680⟩
def d2 : GI := ⟨3041801, -6556320⟩
def d3 : GI := ⟨2429395, -1441120⟩

def K0 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, 12⟩
  | 0, 1 => ⟨0, 0⟩
  | 0, 2 => ⟨-1, 1⟩
  | 0, 3 => ⟨0, 0⟩
  | 1, 0 => ⟨0, 0⟩
  | 1, 1 => ⟨0, 1⟩
  | 1, 2 => ⟨-1, 7⟩
  | 1, 3 => ⟨1, -1⟩
  | 2, 0 => ⟨1, 1⟩
  | 2, 1 => ⟨1, 7⟩
  | 2, 2 => ⟨0, 5⟩
  | 2, 3 => ⟨0, 2⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨-1, -1⟩
  | 3, 2 => ⟨0, 2⟩
  | 3, 3 => ⟨0, 8⟩

def K1 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, 7⟩
  | 0, 1 => ⟨-6, -5⟩
  | 0, 2 => ⟨5, 4⟩
  | 0, 3 => ⟨0, 0⟩
  | 1, 0 => ⟨6, -5⟩
  | 1, 1 => ⟨0, 49⟩
  | 1, 2 => ⟨-19, -57⟩
  | 1, 3 => ⟨3, -3⟩
  | 2, 0 => ⟨-5, 4⟩
  | 2, 1 => ⟨19, -57⟩
  | 2, 2 => ⟨0, 70⟩
  | 2, 3 => ⟨-6, 2⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨-3, -3⟩
  | 3, 2 => ⟨6, 2⟩
  | 3, 3 => ⟨0, -7⟩

def K2 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, -2⟩
  | 0, 1 => ⟨3, 3⟩
  | 0, 2 => ⟨-2, 1⟩
  | 0, 3 => ⟨0, 1⟩
  | 1, 0 => ⟨-3, 3⟩
  | 1, 1 => ⟨0, -52⟩
  | 1, 2 => ⟨-7, 51⟩
  | 1, 3 => ⟨9, 0⟩
  | 2, 0 => ⟨2, 1⟩
  | 2, 1 => ⟨7, 51⟩
  | 2, 2 => ⟨0, -49⟩
  | 2, 3 => ⟨-8, 5⟩
  | 3, 0 => ⟨0, 1⟩
  | 3, 1 => ⟨-9, 0⟩
  | 3, 2 => ⟨8, 5⟩
  | 3, 3 => ⟨0, 2⟩

def K3 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨0, -9⟩
  | 0, 1 => ⟨-2, -2⟩
  | 0, 2 => ⟨0, -1⟩
  | 0, 3 => ⟨0, 0⟩
  | 1, 0 => ⟨2, -2⟩
  | 1, 1 => ⟨0, -2⟩
  | 1, 2 => ⟨1, -7⟩
  | 1, 3 => ⟨0, 1⟩
  | 2, 0 => ⟨0, -1⟩
  | 2, 1 => ⟨-1, -7⟩
  | 2, 2 => ⟨0, -2⟩
  | 2, 3 => ⟨-3, -3⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨0, 1⟩
  | 3, 2 => ⟨3, -3⟩
  | 3, 3 => ⟨0, -9⟩

def R0 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨64120, 22806⟩
  | 0, 1 => ⟨-272, -308⟩
  | 0, 2 => ⟨1954, -1234⟩
  | 0, 3 => ⟨-64, -84⟩
  | 1, 0 => ⟨-368, 172⟩
  | 1, 1 => ⟨56400, 39584⟩
  | 1, 2 => ⟨7160, -9624⟩
  | 1, 3 => ⟨-2758, 614⟩
  | 2, 0 => ⟨-1234, -1954⟩
  | 2, 1 => ⟨4200, -11384⟩
  | 2, 2 => ⟨59440, 33528⟩
  | 2, 3 => ⟨1288, -2840⟩
  | 3, 0 => ⟨-96, 76⟩
  | 3, 1 => ⟨278, 2134⟩
  | 3, 2 => ⟨1432, -3320⟩
  | 3, 3 => ⟨63000, 29342⟩

def R1 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨106840, 177968⟩
  | 0, 1 => ⟨11565, 14993⟩
  | 0, 2 => ⟨-6662, 2481⟩
  | 0, 3 => ⟨-2858, -52⟩
  | 1, 0 => ⟨-10925, 1473⟩
  | 1, 1 => ⟨69200, 115423⟩
  | 1, 2 => ⟨34368, 93291⟩
  | 1, 3 => ⟨-5403, 7863⟩
  | 2, 0 => ⟨6422, -15679⟩
  | 2, 1 => ⟨-28448, 94331⟩
  | 2, 2 => ⟨69120, 80500⟩
  | 2, 3 => ⟨9271, 1033⟩
  | 3, 0 => ⟨-2822, 828⟩
  | 3, 1 => ⟨5163, 2023⟩
  | 3, 2 => ⟨-9431, -7607⟩
  | 3, 3 => ⟨41960, 203401⟩

def R2 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨82960, -158819⟩
  | 0, 1 => ⟨-13310, -3974⟩
  | 0, 2 => ⟨-5978, -687⟩
  | 0, 3 => ⟨-2280, -456⟩
  | 1, 0 => ⟨-3170, -6934⟩
  | 1, 1 => ⟨67960, -78791⟩
  | 1, 2 => ⟨14361, -80496⟩
  | 1, 3 => ⟨-22602, 1043⟩
  | 2, 0 => ⟨-12342, -3887⟩
  | 2, 1 => ⟨-8361, -83376⟩
  | 2, 2 => ⟨68160, -83532⟩
  | 2, 3 => ⟨4655, -6391⟩
  | 3, 0 => ⟨-2760, -1176⟩
  | 3, 1 => ⟨6442, 3⟩
  | 3, 2 => ⟨-21295, -8711⟩
  | 3, 3 => ⟨60920, -165966⟩

def R3 : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨65160, -21300⟩
  | 0, 1 => ⟨3812, 2426⟩
  | 0, 2 => ⟨-92, 2219⟩
  | 0, 3 => ⟨-121, 37⟩
  | 1, 0 => ⟨-2612, 4106⟩
  | 1, 1 => ⟨60080, -32009⟩
  | 1, 2 => ⟨3570, 11384⟩
  | 1, 3 => ⟨-1238, -659⟩
  | 2, 0 => ⟨-308, 1259⟩
  | 2, 1 => ⟨6590, 9864⟩
  | 2, 2 => ⟨59680, -31919⟩
  | 2, 3 => ⟨6363, 3349⟩
  | 3, 0 => ⟨41, -43⟩
  | 3, 1 => ⟨-1562, -2099⟩
  | 3, 2 => ⟨-3163, 6069⟩
  | 3, 3 => ⟨64760, -21200⟩

def Wn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨2835284, 142080⟩
  | 0, 1 => ⟨-21760, -24640⟩
  | 0, 2 => ⟨156320, -98720⟩
  | 0, 3 => ⟨-5120, -6720⟩
  | 1, 0 => ⟨-29440, 13760⟩
  | 1, 1 => ⟨2217684, 1484320⟩
  | 1, 2 => ⟨572800, -769920⟩
  | 1, 3 => ⟨-220640, 49120⟩
  | 2, 0 => ⟨-98720, -156320⟩
  | 2, 1 => ⟨336000, -910720⟩
  | 2, 2 => ⟨2460884, 999840⟩
  | 2, 3 => ⟨103040, -227200⟩
  | 3, 0 => ⟨-7680, 6080⟩
  | 3, 1 => ⟨22240, 170720⟩
  | 3, 2 => ⟨114560, -265600⟩
  | 3, 3 => ⟨2745684, 664960⟩

def Xn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨5351635, 6377760⟩
  | 0, 1 => ⟨925200, 1199440⟩
  | 0, 2 => ⟨-532960, 198480⟩
  | 0, 3 => ⟨-228640, -4160⟩
  | 1, 0 => ⟨-874000, 117840⟩
  | 1, 1 => ⟨2340435, 1374160⟩
  | 1, 2 => ⟨2749440, 7463280⟩
  | 1, 3 => ⟨-432240, 629040⟩
  | 2, 0 => ⟨513760, -1254320⟩
  | 2, 1 => ⟨-2275840, 7546480⟩
  | 2, 2 => ⟨2334035, -1419680⟩
  | 2, 3 => ⟨741680, 82640⟩
  | 3, 0 => ⟨-225760, 66240⟩
  | 3, 1 => ⟨413040, 161840⟩
  | 3, 2 => ⟨-754480, -608560⟩
  | 3, 3 => ⟨161235, 8412400⟩

def Yn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨3594999, -6149200⟩
  | 0, 1 => ⟨-1064800, -317920⟩
  | 0, 2 => ⟨-478240, -54960⟩
  | 0, 3 => ⟨-182400, -36480⟩
  | 1, 0 => ⟨-253600, -554720⟩
  | 1, 1 => ⟨2394999, 253040⟩
  | 1, 2 => ⟨1148880, -6439680⟩
  | 1, 3 => ⟨-1808160, 83440⟩
  | 2, 0 => ⟨-987360, -310960⟩
  | 2, 1 => ⟨-668880, -6670080⟩
  | 2, 2 => ⟨2410999, -126240⟩
  | 2, 3 => ⟨372400, -511280⟩
  | 3, 0 => ⟨-220800, -94080⟩
  | 3, 1 => ⟨515360, 240⟩
  | 3, 2 => ⟨-1703600, -696880⟩
  | 3, 3 => ⟨1831799, -6720960⟩

def Zn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨2783405, -262880⟩
  | 0, 1 => ⟨304960, 194080⟩
  | 0, 2 => ⟨-7360, 177520⟩
  | 0, 3 => ⟨-9680, 2960⟩
  | 1, 0 => ⟨-208960, 328480⟩
  | 1, 1 => ⟨2377005, -1119600⟩
  | 1, 2 => ⟨285600, 910720⟩
  | 1, 3 => ⟨-99040, -52720⟩
  | 2, 0 => ⟨-24640, 100720⟩
  | 2, 1 => ⟨527200, 789120⟩
  | 2, 2 => ⟨2345005, -1112400⟩
  | 2, 3 => ⟨509040, 267920⟩
  | 3, 0 => ⟨3280, -3440⟩
  | 3, 1 => ⟨-124960, -167920⟩
  | 3, 2 => ⟨-253040, 485520⟩
  | 3, 3 => ⟨2751405, -254880⟩

def B00n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨21064885983480, -40039942726880⟩
  | 0, 1 => ⟨-2649829916800, 431082218880⟩
  | 0, 2 => ⟨3994433214080, 6765063162560⟩
  | 0, 3 => ⟨-1488784756480, -231225925120⟩
  | 1, 0 => ⟨3509840617600, -7466166728320⟩
  | 1, 1 => ⟨10947781330680, -10112770960480⟩
  | 1, 2 => ⟨-20586763563520, -37188848301440⟩
  | 1, 3 => ⟨4135024037120, -2004248531520⟩
  | 2, 0 => ⟨-1030709732480, 989722413760⟩
  | 2, 1 => ⟨-2435557818880, -43182007725440⟩
  | 2, 2 => ⟨14361834924280, 2261235985440⟩
  | 2, 3 => ⟨-2438463943040, 4579856618880⟩
  | 3, 0 => ⟨-748616229120, 647570874880⟩
  | 3, 1 => ⟨-2961050264320, -1715428793920⟩
  | 3, 2 => ⟨5219139527040, -3190776161920⟩
  | 3, 3 => ⟨-17206004755720, -42009510485600⟩

def B01n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨20780780503100, -40126838468160⟩
  | 0, 1 => ⟨-2001101344000, 1177731947200⟩
  | 0, 2 => ⟨2634091191520, 7457760583520⟩
  | 0, 3 => ⟨-668727590400, 206520952000⟩
  | 1, 0 => ⟨2382796742240, -7957745772320⟩
  | 1, 1 => ⟨11036142518400, -10722275824000⟩
  | 1, 2 => ⟨-20922961207620, -36901118733920⟩
  | 1, 3 => ⟨3981526288000, -2378842851200⟩
  | 2, 0 => ⟨153477766400, 489635934400⟩
  | 2, 1 => ⟨-2434290956100, -43118842272160⟩
  | 2, 2 => ⟨14879223024000, 2864481155200⟩
  | 2, 3 => ⟨-1604974808480, 3584108727520⟩
  | 3, 0 => ⟨152397388800, 119433579200⟩
  | 3, 1 => ⟨-1938153667360, -1161664546720⟩
  | 3, 2 => ⟨5238836502400, -2290262000000⟩
  | 3, 3 => ⟨-16719248634820, -42536737259520⟩

def B10n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨10093488975995, 36757303964720⟩
  | 0, 1 => ⟨3293236215360, -1450291543520⟩
  | 0, 2 => ⟨-6280373055760, -1418027560880⟩
  | 0, 3 => ⟨1142501171120, 1109101535760⟩
  | 1, 0 => ⟨3918974869440, 2916622158880⟩
  | 1, 1 => ⟨-2604906592005, 34993393748000⟩
  | 1, 2 => ⟨11335324208800, 4127360616320⟩
  | 1, 3 => ⟨-10367518907440, 1310589847280⟩
  | 2, 0 => ⟨-5689632994240, -407590355680⟩
  | 2, 1 => ⟨13204973327200, 3660100392320⟩
  | 2, 2 => ⟨-12074735466405, 32979273794800⟩
  | 2, 3 => ⟨6197122797040, -3962203082480⟩
  | 3, 0 => ⟨-802249580720, 496023590160⟩
  | 3, 1 => ⟨-7912715219360, -3924145395520⟩
  | 3, 2 => ⟨2850108070160, 8895733794320⟩
  | 3, 3 => ⟨106184075995, 36628851141920⟩

def B11n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨10245441365590, 36843644836720⟩
  | 0, 1 => ⟨2647656862400, -1414259892800⟩
  | 0, 2 => ⟨-6502366144400, -1784042153200⟩
  | 0, 3 => ⟨92584249600, 1243590828800⟩
  | 1, 0 => ⟨3239107366800, 2969085360400⟩
  | 1, 1 => ⟨-2909433445600, 35173137171200⟩
  | 1, 2 => ⟨11531029506390, 4670562143920⟩
  | 1, 3 => ⟨-9830873138400, 1410912952800⟩
  | 2, 0 => ⟨-5783996465600, 297645803200⟩
  | 2, 1 => ⟨13397987432790, 3506492878320⟩
  | 2, 2 => ⟨-12359385383200, 32747662726400⟩
  | 2, 3 => ⟨7267877746800, -3888634423600⟩
  | 3, 0 => ⟨-1705431174400, 687103724800⟩
  | 3, 1 => ⟨-7325674508400, -4225658385200⟩
  | 3, 2 => ⟨3744184389600, 8872377496800⟩
  | 3, 3 => ⟨575783368790, 36747317883120⟩

def AYn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨9466203029516, -18047266483520⟩
  | 0, 1 => ⟨-2026465183360, -239735645120⟩
  | 0, 2 => ⟨-1695621327840, 490956423840⟩
  | 0, 3 => ⟨-479730206720, 94074804160⟩
  | 1, 0 => ⟨-1382024941440, -1599471171520⟩
  | 1, 1 => ⟨11579281048716, -5951387084320⟩
  | 1, 2 => ⟨-6230726767680, -13568400416640⟩
  | 1, 3 => ⟨-4397111709280, 2570394245280⟩
  | 2, 0 => ⟨-1290148662560, -966796721760⟩
  | 2, 1 => ⟨-7214102582720, -13774528429440⟩
  | 2, 2 => ⟨11343680037516, -6113492183520⟩
  | 2, 3 => ⟨1275305240640, -3282021747520⟩
  | 3, 0 => ⟨-648271239680, -177367743040⟩
  | 3, 1 => ⟨2353281021280, -1360290202720⟩
  | 3, 2 => ⟨-5430821567040, 1115670425280⟩
  | 3, 3 => ⟨1119136584716, -19570410743680⟩

def CZn : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨13300558676375, -19399795745600⟩
  | 0, 1 => ⟨-41472541200, 904990526800⟩
  | 0, 2 => ⟨3639859258400, 2444368596800⟩
  | 0, 3 => ⟨-665150690000, 786759983600⟩
  | 1, 0 => ⟨3039180502800, -2571042337200⟩
  | 1, 1 => ⟨9216118266775, -11896503890400⟩
  | 1, 2 => ⟨-11631481268000, -13011307492400⟩
  | 1, 3 => ⟨1648901878800, -4974708008000⟩
  | 2, 0 => ⟨140513240800, 2255011918400⟩
  | 2, 1 => ⟨-1637791557600, -18341556618800⟩
  | 2, 2 => ⟨14569376525975, 491777994800⟩
  | 2, 3 => ⟨-1773035866400, 3809261952800⟩
  | 3, 0 => ⟨-376717508400, 109736790000⟩
  | 3, 1 => ⟨-2778774813200, 511444497600⟩
  | 3, 2 => ⟨6141279988000, 574198240800⟩
  | 3, 3 => ⟨-1288997048425, -22946000387600⟩

def M23n : Fin 4 → Fin 4 → GI
  | 0, 0 => ⟨-59608789969241369319117400, -517599592658850713058160800⟩
  | 0, 1 => ⟨32515918903921523291582400, 93290058219724881347617600⟩
  | 0, 2 => ⟨-4277354913626268901848000, -79905300143486473822496000⟩
  | 0, 3 => ⟨28688809288670469465472000, 20984418344487202706944000⟩
  | 1, 0 => ⟨58556229976454618910836800, -82557280272375135972190400⟩
  | 1, 1 => ⟨-284836100444715083575245400, -528759790220466514426420000⟩
  | 1, 2 => ⟨-92202152902342929449984000, 239052984139512465136512000⟩
  | 1, 3 => ⟨-177615951822164158817624000, 9534220689788109811552000⟩
  | 2, 0 => ⟨-101288123164543915066408000, 933894857177712779296000⟩
  | 2, 1 => ⟨-231206226001611933584384000, 112261450852332781644928000⟩
  | 2, 2 => ⟨69961173111997484101426600, -597124120039970805941472800⟩
  | 2, 3 => ⟨131321797884975561729022400, 128884452068136337957473600⟩
  | 3, 0 => ⟨-33236598051493519080064000, 17351059364067659432448000⟩
  | 3, 1 => ⟨23137448606373946650712000, 162327244042978266304416000⟩
  | 3, 2 => ⟨-5696412496925622252363200, -183650837412667835064222400⟩
  | 3, 3 => ⟨-406572640069331178462285400, -216396452476573841237412000⟩

def v0gi : Fin 4 → GI
  | 0 => ⟨4, 1⟩
  | 1 => ⟨20, 1⟩
  | 2 => ⟨-20, 2⟩
  | 3 => ⟨4, -1⟩

def y2gi : Fin 4 → GI
  | 0 => ⟨-16748882205520, -520436839888780⟩
  | 1 => ⟨1505965525117360, 922610950825680⟩
  | 2 => ⟨-619166794621040, -1733179574079540⟩
  | 3 => ⟨-516703570680560, -233692294061140⟩

def y3gi : Fin 4 → GI
  | 0 => ⟨398789143035220, 310044189817505⟩
  | 1 => ⟨-710701695453180, 1329375846131495⟩
  | 2 => ⟨882345757261260, -1250253904188340⟩
  | 3 => ⟨-399149874083180, -225360569084945⟩

def z3gi : Fin 4 → GI
  | 0 => ⟨-120817354274367349858983513490280766368000, -327967559535365369904243072132428183343000⟩
  | 1 => ⟨1244868757394220211217820625730362092520000, 344793856140606690625785230566162101023000⟩
  | 2 => ⟨-733799580629392361194891077081476894396000, -1113553874350852267156480844401146443428000⟩
  | 3 => ⟨-371991922419870344023484968177439621616000, -64914799207712174499006649551342065873000⟩

def z2gi : Fin 4 → GI
  | 0 => ⟨356605984793881314441622878553674106848000, 393567666651927902123136979526450953524000⟩
  | 1 => ⟨-1067192972865067105405460781521669337840000, 1066839625957118229621759998836022202768000⟩
  | 2 => ⟨1160823775111044077457893619612416929536000, -1028721039490997693396505605580074999892000⟩
  | 3 => ⟨-314130971727050787970880467700782790976000, -357411088934580938508792850750328218836000⟩

def Rchol : Fin 16 → Fin 16 → GI
  | 0, 0 => ⟨9332, 0⟩
  | 0, 4 => ⟨-1798, 0⟩
  | 0, 8 => ⟨-2509, 2249⟩
  | 0, 9 => ⟨-475, 389⟩
  | 0, 10 => ⟨53, -92⟩
  | 0, 11 => ⟨33, -66⟩
  | 0, 12 => ⟨-3131, -1211⟩
  | 0, 13 => ⟨-221, -369⟩
  | 0, 14 => ⟨-15, 502⟩
  | 0, 15 => ⟨-51, 66⟩
  | 1, 1 => ⟨9332, 0⟩
  | 1, 5 => ⟨-1798, 0⟩
  | 1, 8 => ⟨-17, -199⟩
  | 1, 9 => ⟨-531, 975⟩
  | 1, 10 => ⟨-3163, 609⟩
  | 1, 11 => ⟨-178, -183⟩
  | 1, 12 => ⟨156, -276⟩
  | 1, 13 => ⟨-3089, -83⟩
  | 1, 14 => ⟨-203, -1189⟩
  | 1, 15 => ⟨274, 728⟩
  | 2, 2 => ⟨9332, 0⟩
  | 2, 6 => ⟨-1798, 0⟩
  | 2, 8 => ⟨561, 166⟩
  | 2, 9 => ⟨-3060, -811⟩
  | 2, 10 => ⟨424, 996⟩
  | 2, 11 => ⟨-136, 435⟩
  | 2, 12 => ⟨68, 563⟩
  | 2, 13 => ⟨-261, -1030⟩
  | 2, 14 => ⟨-2997, 765⟩
  | 2, 15 => ⟨-754, -329⟩
  | 3, 3 => ⟨9332, 0⟩
  | 3, 7 => ⟨-1798, 0⟩
  | 3, 8 => ⟨-44, -103⟩
  | 3, 9 => ⟨-70, 335⟩
  | 3, 10 => ⟨286, -259⟩
  | 3, 11 => ⟨-3347, -479⟩
  | 3, 12 => ⟨-87, -110⟩
  | 3, 13 => ⟨-207, 897⟩
  | 3, 14 => ⟨402, -508⟩
  | 3, 15 => ⟨-3208, -335⟩
  | 4, 4 => ⟨9157, 0⟩
  | 4, 8 => ⟨-3061, 2714⟩
  | 4, 9 => ⟨-635, 399⟩
  | 4, 10 => ⟨49, -16⟩
  | 4, 11 => ⟨18, -4⟩
  | 4, 12 => ⟨-3811, -1486⟩
  | 4, 13 => ⟨-279, -389⟩
  | 4, 14 => ⟨-82, 612⟩
  | 4, 15 => ⟨-87, 159⟩
  | 5, 5 => ⟨9157, 0⟩
  | 5, 8 => ⟨46, -208⟩
  | 5, 9 => ⟨-689, 1202⟩
  | 5, 10 => ⟨-3840, 739⟩
  | 5, 11 => ⟨-156, -157⟩
  | 5, 12 => ⟨181, -278⟩
  | 5, 13 => ⟨-3773, -75⟩
  | 5, 14 => ⟨-232, -1461⟩
  | 5, 15 => ⟨365, 835⟩
  | 6, 6 => ⟨9157, 0⟩
  | 6, 8 => ⟨708, 88⟩
  | 6, 9 => ⟨-3704, -1016⟩
  | 6, 10 => ⟨570, 1238⟩
  | 6, 11 => ⟨-98, 513⟩
  | 6, 12 => ⟨114, 707⟩
  | 6, 13 => ⟨-364, -1274⟩
  | 6, 14 => ⟨-3624, 957⟩
  | 6, 15 => ⟨-906, -479⟩
  | 7, 7 => ⟨9157, 0⟩
  | 7, 8 => ⟨-6, -73⟩
  | 7, 9 => ⟨-115, 403⟩
  | 7, 10 => ⟨290, -235⟩
  | 7, 11 => ⟨-4098, -537⟩
  | 7, 12 => ⟨-127, -41⟩
  | 7, 13 => ⟨-256, 1041⟩
  | 7, 14 => ⟨492, -713⟩
  | 7, 15 => ⟨-3905, -450⟩
  | 8, 8 => ⟨7619, 0⟩
  | 8, 9 => ⟨-1, -1⟩
  | 8, 10 => ⟨-2, 0⟩
  | 8, 12 => ⟨-1192, -5654⟩
  | 8, 13 => ⟨180, 379⟩
  | 8, 14 => ⟨148, -213⟩
  | 8, 15 => ⟨123, 272⟩
  | 9, 9 => ⟨7611, 0⟩
  | 9, 11 => ⟨-2, -1⟩
  | 9, 12 => ⟨345, -278⟩
  | 9, 13 => ⟨-1587, -4699⟩
  | 9, 14 => ⟨-3158, 2269⟩
  | 9, 15 => ⟨-1850, -523⟩
  | 10, 10 => ⟨7622, 0⟩
  | 10, 11 => ⟨0, -2⟩
  | 10, 12 => ⟨-391, -356⟩
  | 10, 13 => ⟨-3849, -556⟩
  | 10, 14 => ⟨1355, -4754⟩
  | 10, 15 => ⟨990, 1589⟩
  | 11, 11 => ⟨7615, 0⟩
  | 11, 12 => ⟨-353, 15⟩
  | 11, 13 => ⟨-269, 1782⟩
  | 11, 14 => ⟨342, -1888⟩
  | 11, 15 => ⟨-4869, -1537⟩
  | 12, 12 => ⟨4901, 0⟩
  | 12, 13 => ⟨-52, 673⟩
  | 12, 14 => ⟨-60, -815⟩
  | 12, 15 => ⟨292, -6⟩
  | 13, 13 => ⟨3795, 0⟩
  | 13, 14 => ⟨3237, -131⟩
  | 13, 15 => ⟨171, 1196⟩
  | 14, 14 => ⟨1887, 0⟩
  | 14, 15 => ⟨-27, -3796⟩
  | 15, 15 => ⟨2954, 0⟩
  | _, _ => 0

def normV2Int : ℤ := 1678
def N01Int : ℤ := 582681949457258851546986000
def N23Int : ℤ := 416794955711030600744970425
def DGInt : ℤ := 242858897317655174019722965353397029743570067889050000
def m0Int : ℤ := 5918491980720789860335047020975780435816731308266457660000
def m1Int : ℤ := 9914525564217004711127960170780502113722477660255551760000
def m2Int : ℤ := 4326508980812711437588343837134535568237402062583136293807865830279264337093565875426875023721512631304800000000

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

private theorem hnorm_gi : 2 * (GI.dot4 v0gi v0gi).re = normV2Int := by decide +kernel
private theorem hN_gi : d0.normSq * d1.normSq = N01Int ∧ d2.normSq * d3.normSq = N23Int ∧
    N01Int * N23Int = DGInt := by decide +kernel
private theorem hm0_gi : N23Int * (GI.dot4 y2gi y2gi).re + N01Int * (GI.dot4 y3gi y3gi).re = m0Int := by
  decide +kernel
private theorem hm1_gi : 2 * (GI.dot4 y2gi z3gi).re = m1Int := by decide +kernel
private theorem hm2_gi : N01Int * (GI.dot4 z3gi z3gi).re + N23Int * (GI.dot4 z2gi z2gi).re = m2Int := by
  decide +kernel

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

theorem k2_negative_control :
    ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat Ustrat Vstrat - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re ≤
        (5197 / 1000 : ℝ) * ‖w‖ ^ 2 := by
  have := gram_le_of_gi_cert Ustrat Vstrat Ustrat_unitary Vstrat_unitary
    DGInt hN_pos.2.2 Gnum hGnum_eq Rchol 4096 (by norm_num) 5197 1000 (by norm_num)
    hGnum_herm hGnum_dd
  simpa using this

theorem k2_true_excess_neg {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    ∀ v : EndSpace 1 1, ‖v‖ = 1 →
      lin (Clone2.Duality.Phase.inverse s)
        (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin v)) <
      s - (⟪v, (Emat Ustrat Vstrat).toEuclideanLin v⟫_ℂ).re :=
  true_excess_neg_of_gram_le Ustrat_unitary Vstrat_unitary
    (by linarith [(cubic_root_bounds hs hc).1]) k2_negative_control


theorem no_degree2_interval_majorant {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    let vhat : EndSpace 1 1 := ((‖vVec‖ : ℝ)⁻¹ : ℂ) • vVec
    let z : Datum Pt :=
      (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin vhat),
       s - (⟪vhat, (Emat Ustrat Vstrat).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) 1) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  refine no_deg2_of_witness hs hc Ustrat_unitary Vstrat_unitary vVec hvVec_ne he0_vVec ?_
  dsimp only
  rw [hBmat_vVec, hMmat_hVec, hm0_eq, hm1_eq, hm2_eq, hnorm_vVec]
  obtain ⟨hlo, hhi⟩ := cubic_root_bounds hs hc
  have hden_pos : 0 < q2Den s := by unfold q2Den; nlinarith
  have hDG_pos : (0 : ℝ) < (DGInt : ℝ) := by exact_mod_cast hN_pos.2.2
  have hv_pos : (0 : ℝ) < (normV2Int : ℝ) := by
    have : (0 : ℤ) < normV2Int := by decide +kernel
    exact_mod_cast this
  rw [lt_div_iff₀ hv_pos, lt_div_iff₀ hden_pos]
  have hclear : (s - 1) * (normV2Int : ℝ) * q2Den s <
      q2c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
      q2c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
      q2c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) := by
    have hD2 : (0 : ℝ) < (DGInt : ℝ) ^ 2 := by positivity
    rw [show q2c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
          q2c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
          q2c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) =
        (q2c0 s * (m0Int : ℝ) * (DGInt : ℝ) + q2c1 s * (m1Int : ℝ) * (DGInt : ℝ) +
          q2c2 s * (m2Int : ℝ)) / (DGInt : ℝ) ^ 2 by field_simp [hDG_pos.ne']]
    rw [lt_div_iff₀ hD2]
    have hm_pos : (0 : ℝ) < (m0Int : ℝ) ∧ (0 : ℝ) < (m1Int : ℝ) := by
      constructor <;> exact_mod_cast (by decide +kernel : (0 : ℤ) < _)
    have hq_lo : (519704 / 100000 : ℝ) ^ 2 - 3 < q2c0 s ∧
        (519704 / 100000 : ℝ) < q2c1 s ∧ q2c2 s = 1 := by
      unfold q2c0 q2c1 q2c2; exact ⟨by nlinarith, by linarith, rfl⟩
    have hlhs_hi : (s - 1) * q2Den s <
        (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2) := by
      unfold q2Den; nlinarith
    have hnum_gap : (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2) *
          (normV2Int : ℝ) * (DGInt : ℝ) ^ 2 <
        ((519704 / 100000 : ℝ) ^ 2 - 3) * (m0Int : ℝ) * (DGInt : ℝ) +
        (519704 / 100000 : ℝ) * (m1Int : ℝ) * (DGInt : ℝ) + (m2Int : ℝ) := by
      norm_num [normV2Int, DGInt, m0Int, m1Int, m2Int]
    nlinarith [mul_pos hv_pos hD2, mul_pos hm_pos.1 hDG_pos, mul_pos hm_pos.2 hDG_pos]
  exact hclear

end Clone2.WitnessK3.K2
