import ThabitSmoothPowerGap
import ThabitDyadicPowerBracket

/-! One-sided separation of powers through the first 53715832 powers of three. -/
namespace ThabitFrontierPowerGap
open ThabitDyadicPowerBracket

private structure Cert (e a l u : ℕ) : Prop where
  bounds : Bounds e a l u

private theorem update {e a l u b s L U : ℕ} (h : Cert e a l u)
    (low : L*(M*2^s) ≤ l^2*3^b) (high : u^2*3^b ≤ U*(M*2^s)) :
    Cert (2*e+b) (2*a+s) L U := ⟨step h.bounds low high⟩

private theorem origin : Cert 0 0 M M := ⟨start⟩

private theorem lowPower {e a l u : ℕ} (h : Cert e a l u) (edge : M ≤ l) : 2^a ≤ (3:ℕ)^e := by
  simpa only [one_mul] using lower h.bounds (k:=1) (j:=1) (by simpa only [mul_one,one_mul] using edge)

private theorem transfer {p q r s k a b : ℕ} (det : q*r=p*s+1) (sp : 0<s)
    (down : (2:ℕ)^p ≤ 3^q) (up : (3:ℕ)^s ≤ 2^r) (width : b<q+s) (above : (2:ℕ)^a<3^b)
    (base : (k+1)*2^p ≤ k*3^q) : (k+1)*2^a ≤ k*3^b := by
  have cross := ThabitSmoothPowerGap.gap det sp down up width above
  have combined := (Nat.mul_le_mul_right (2^a) base).trans (show (k*3^q)*(2:ℕ)^a ≤ k*(2^p*3^b) by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left k cross)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos p)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combined

private theorem loQ : Cert 42934559 68049666 1208925838570068329423939 1208925838570068330060454 := by
  have h0 : Cert 1 1 1813388729421943762059264 1813388729421943762059264 := update (b:=1) (s:=1) origin (by decide) (by decide)
  have h1 : Cert 2 3 1360041547066457821544448 1360041547066457821544448 := update (b:=0) (s:=1) h0 (by decide) (by decide)
  have h2 : Cert 5 7 2295070110674647573856256 2295070110674647573856256 := update (b:=1) (s:=1) h1 (by decide) (by decide)
  have h3 : Cert 10 15 2178523581616950626746368 2178523581616950626746368 := update (b:=0) (s:=1) h2 (by decide) (by decide)
  have h4 : Cert 20 31 1962885116133107262554112 1962885116133107262554112 := update (b:=0) (s:=1) h3 (by decide) (by decide)
  have h5 : Cert 40 63 1593529527049509771804672 1593529527049509771804672 := update (b:=0) (s:=1) h4 (by decide) (by decide)
  have h6 : Cert 81 128 1575367350323509789505215 1575367350323509789505216 := update (b:=1) (s:=2) h5 (by decide) (by decide)
  have h7 : Cert 163 258 1539661645196996200849726 1539661645196996200849728 := update (b:=1) (s:=2) h6 (by decide) (by decide)
  have h8 : Cert 327 518 1470659702540549679104451 1470659702540549679104456 := update (b:=1) (s:=2) h7 (by decide) (by decide)
  have h9 : Cert 655 1038 1341794462645013229715995 1341794462645013229716005 := update (b:=1) (s:=2) h8 (by decide) (by decide)
  have h10 : Cert 1310 2076 1489266215323897668094254 1489266215323897668094277 := update (b:=0) (s:=0) h9 (by decide) (by decide)
  have h11 : Cert 2620 4152 1834615345391641286373809 1834615345391641286373867 := update (b:=0) (s:=0) h10 (by decide) (by decide)
  have h12 : Cert 5241 8306 2088101733127481657752361 2088101733127481657752494 := update (b:=1) (s:=2) h11 (by decide) (by decide)
  have h13 : Cert 10482 16613 1803323569216136526165989 1803323569216136526166220 := update (b:=0) (s:=1) h12 (by decide) (by decide)
  have h14 : Cert 20964 33227 1344985706537007559336299 1344985706537007559336644 := update (b:=0) (s:=1) h13 (by decide) (by decide)
  have h15 : Cert 41928 66454 1496358603181712479905975 1496358603181712479906744 := update (b:=0) (s:=0) h14 (by decide) (by decide)
  have h16 : Cert 83856 132908 1852131067917536042358887 1852131067917536042360791 := update (b:=0) (s:=0) h15 (by decide) (by decide)
  have h17 : Cert 167713 265818 2128163761428427929681550 2128163761428427929685926 := update (b:=1) (s:=2) h16 (by decide) (by decide)
  have h18 : Cert 335426 531637 1873183996062279335906656 1873183996062279335914360 := update (b:=0) (s:=1) h17 (by decide) (by decide)
  have h19 : Cert 670852 1063275 1451213228377552481095132 1451213228377552481107070 := update (b:=0) (s:=1) h18 (by decide) (by decide)
  have h20 : Cert 1341704 2126550 1742058776517269622232327 1742058776517269622260989 := update (b:=0) (s:=0) h19 (by decide) (by decide)
  have h21 : Cert 2683409 4253102 1882726424319552208418575 1882726424319552208480529 := update (b:=1) (s:=2) h20 (by decide) (by decide)
  have h22 : Cert 5366819 8506206 2199054771177578508553502 2199054771177578508698229 := update (b:=1) (s:=2) h21 (by decide) (by decide)
  have h23 : Cert 10733639 17012415 1500042995249824238420767 1500042995249824238618214 := update (b:=1) (s:=3) h22 (by decide) (by decide)
  have h24 : Cert 21467279 34024832 1395947305713518081947112 1395947305713518082314603 := update (b:=1) (s:=2) h23 (by decide) (by decide)
  have h25 : Cert 42934559 68049666 1208925838570068329423939 1208925838570068330060454 := update (b:=1) (s:=2) h24 (by decide) (by decide)
  exact h25

private theorem hiQ : Cert 10781274 17087915 1208925804857292601372026 1208925804857292601532271 := by
  have h0 : Cert 1 1 1813388729421943762059264 1813388729421943762059264 := update (b:=1) (s:=1) origin (by decide) (by decide)
  have h1 : Cert 2 3 1360041547066457821544448 1360041547066457821544448 := update (b:=0) (s:=1) h0 (by decide) (by decide)
  have h2 : Cert 5 7 2295070110674647573856256 2295070110674647573856256 := update (b:=1) (s:=1) h1 (by decide) (by decide)
  have h3 : Cert 10 15 2178523581616950626746368 2178523581616950626746368 := update (b:=0) (s:=1) h2 (by decide) (by decide)
  have h4 : Cert 20 31 1962885116133107262554112 1962885116133107262554112 := update (b:=0) (s:=1) h3 (by decide) (by decide)
  have h5 : Cert 41 64 2390294290574264657707008 2390294290574264657707008 := update (b:=1) (s:=2) h4 (by decide) (by decide)
  have h6 : Cert 82 129 2363051025485264684257822 2363051025485264684257823 := update (b:=0) (s:=1) h5 (by decide) (by decide)
  have h7 : Cert 164 259 2309492467795494301274588 2309492467795494301274591 := update (b:=0) (s:=1) h6 (by decide) (by decide)
  have h8 : Cert 329 521 1654492165358118388992506 1654492165358118388992512 := update (b:=1) (s:=3) h7 (by decide) (by decide)
  have h9 : Cert 658 1042 2264278155713459825145739 2264278155713459825145756 := update (b:=0) (s:=0) h8 (by decide) (by decide)
  have h10 : Cert 1316 2085 2120459122990471484454509 2120459122990471484454542 := update (b:=0) (s:=1) h9 (by decide) (by decide)
  have h11 : Cert 2632 4171 1859645488300856088393743 1859645488300856088393802 := update (b:=0) (s:=1) h10 (by decide) (by decide)
  have h12 : Cert 5264 8343 1430311639493368680224674 1430311639493368680224766 := update (b:=0) (s:=1) h11 (by decide) (by decide)
  have h13 : Cert 10528 16686 1692238971885262390805789 1692238971885262390806007 := update (b:=0) (s:=0) h12 (by decide) (by decide)
  have h14 : Cert 21057 33374 1776580927157391563827266 1776580927157391563827725 := update (b:=1) (s:=2) h13 (by decide) (by decide)
  have h15 : Cert 42114 66749 1305390181734035432003520 1305390181734035432004195 := update (b:=0) (s:=1) h14 (by decide) (by decide)
  have h16 : Cert 84228 133498 1409551768123223789365173 1409551768123223789366632 := update (b:=0) (s:=0) h15 (by decide) (by decide)
  have h17 : Cert 168457 266998 1232604280665863817972968 1232604280665863817975520 := update (b:=1) (s:=2) h16 (by decide) (by decide)
  have h18 : Cert 336914 533996 1256746516672234717114185 1256746516672234717119390 := update (b:=0) (s:=0) h17 (by decide) (by decide)
  have h19 : Cert 673829 1067993 1959688239189812303566748 1959688239189812303582982 := update (b:=1) (s:=1) h18 (by decide) (by decide)
  have h20 : Cert 1347659 2135988 2382514666642078909780750 2382514666642078909820225 := update (b:=1) (s:=2) h19 (by decide) (by decide)
  have h21 : Cert 2695318 4271977 2347694144945172093076033 2347694144945172093153830 := update (b:=0) (s:=1) h20 (by decide) (by decide)
  have h22 : Cert 5390637 8543957 1709679279567005635035252 1709679279567005635148562 := update (b:=1) (s:=3) h21 (by decide) (by decide)
  have h23 : Cert 10781274 17087915 1208925804857292601372026 1208925804857292601532271 := update (b:=0) (s:=1) h22 (by decide) (by decide)
  exact h23

private theorem heightQ : Cert 53715833 85137581 1208925823812731524467035 1208925823812731525182731 := by
  have h0 : Cert 1 1 1813388729421943762059264 1813388729421943762059264 := update (b:=1) (s:=1) origin (by decide) (by decide)
  have h1 : Cert 3 4 2040062320599686732316672 2040062320599686732316672 := update (b:=1) (s:=2) h0 (by decide) (by decide)
  have h2 : Cert 6 9 1721302583005985680392192 1721302583005985680392192 := update (b:=0) (s:=1) h1 (by decide) (by decide)
  have h3 : Cert 12 19 1225419514659534727544832 1225419514659534727544832 := update (b:=0) (s:=1) h2 (by decide) (by decide)
  have h4 : Cert 25 39 1863207356329472909377536 1863207356329472909377536 := update (b:=1) (s:=1) h3 (by decide) (by decide)
  have h5 : Cert 51 80 2153693963075557766310747 2153693963075557766310747 := update (b:=1) (s:=2) h4 (by decide) (by decide)
  have h6 : Cert 102 161 1918396319828246337460904 1918396319828246337460905 := update (b:=0) (s:=1) h5 (by decide) (by decide)
  have h7 : Cert 204 323 1522113425083317115907403 1522113425083317115907406 := update (b:=0) (s:=1) h6 (by decide) (by decide)
  have h8 : Cert 409 648 1437327196525634705758834 1437327196525634705758840 := update (b:=1) (s:=2) h7 (by decide) (by decide)
  have h9 : Cert 819 1298 1281660195576015446626441 1281660195576015446626452 := update (b:=1) (s:=2) h8 (by decide) (by decide)
  have h10 : Cert 1639 2597 2038155894603501037075445 2038155894603501037075481 := update (b:=1) (s:=1) h9 (by decide) (by decide)
  have h11 : Cert 3278 5195 1718086992314879515177785 1718086992314879515177846 := update (b:=0) (s:=1) h10 (by decide) (by decide)
  have h12 : Cert 6557 10392 1831268014092799269198183 1831268014092799269198314 := update (b:=1) (s:=2) h11 (by decide) (by decide)
  have h13 : Cert 13114 20785 1386992685998053170449350 1386992685998053170449550 := update (b:=0) (s:=1) h12 (by decide) (by decide)
  have h14 : Cert 26228 41570 1591287637173081429695970 1591287637173081429696429 := update (b:=0) (s:=0) h13 (by decide) (by decide)
  have h15 : Cert 52456 83140 2094583723116344645193595 2094583723116344645194805 := update (b:=0) (s:=0) h14 (by decide) (by decide)
  have h16 : Cert 104913 166283 1360902661052789124046574 1360902661052789124048147 := update (b:=1) (s:=3) h15 (by decide) (by decide)
  have h17 : Cert 209827 332567 2297977290431614211519447 2297977290431614211524760 := update (b:=1) (s:=1) h16 (by decide) (by decide)
  have h18 : Cert 419654 665135 2184046176225584613304036 2184046176225584613314136 := update (b:=0) (s:=1) h17 (by decide) (by decide)
  have h19 : Cert 839309 1330273 1479637218789245514830423 1479637218789245514844109 := update (b:=1) (s:=3) h18 (by decide) (by decide)
  have h20 : Cert 1678619 2660548 1358226201954393655579330 1358226201954393655604457 := update (b:=1) (s:=2) h19 (by decide) (by decide)
  have h21 : Cert 3357239 5321097 2288947409854543070710620 2288947409854543070795311 := update (b:=1) (s:=1) h20 (by decide) (by decide)
  have h22 : Cert 6714479 10642197 1625186640923288914785879 1625186640923288914906144 := update (b:=1) (s:=3) h21 (by decide) (by decide)
  have h23 : Cert 13428958 21284394 2184775587535612392200440 2184775587535612392523791 := update (b:=0) (s:=0) h22 (by decide) (by decide)
  have h24 : Cert 26857916 42568789 1974167600048923399218003 1974167600048923399802365 := update (b:=0) (s:=1) h23 (by decide) (by decide)
  have h25 : Cert 53715833 85137581 1208925823812731524467035 1208925823812731525182731 := update (b:=1) (s:=3) h24 (by decide) (by decide)
  exact h25

theorem frontier {a b : ℕ} (range : b < 53715833) (above : 2^a < (3:ℕ)^b) :
    100000001*2^a ≤ (100000000:ℕ)*3^b :=
  transfer (p:=68049666) (q:=42934559) (r:=17087915) (s:=10781274) (k:=100000000)
    (by decide) (by decide) (lowPower loQ (by decide)) (upper hiQ.bounds (by decide)) range above
    (lower loQ.bounds (by decide))

private theorem under {e a l u k : ℕ} (h : Cert e a l u) (edge : M ≤ l) (lt : k < a) : (2:ℕ)^k < 3^e :=
  (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).trans_le (lowPower h edge)

theorem height : (2:ℕ)^85000005 < 3^53715833 := under heightQ (by decide) (by decide)

#print axioms frontier
#print axioms height
end ThabitFrontierPowerGap
