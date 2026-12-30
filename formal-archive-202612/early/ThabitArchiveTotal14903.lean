import ThabitHighDistinct2048
import ThabitThirdWideFactor

/-! Distinct certified exclusions from the archived 2019 negative-sign input.
The added factors were recovered by the third-entry sieve to 2^32-1 and by
its order-filtered continuation through 8*2^30-1. -/
namespace ThabitArchiveTotal14903
open ThabitIntervalSieve (Triple)
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def rows : List (ℕ × ℕ) := [
  (26230036, 6480559873), (26685307, 5163620249), (26823787, 7452162169), (26826911, 8383810111),
  (26832967, 5737768457), (26856287, 2272184209), (26986156, 4423018207), (27047404, 3807266951),
  (27051367, 2737628071), (27133867, 6425724911), (27226288, 2558356583), (27227735, 2100186383),
  (27284236, 5725288993), (27292447, 4169750609), (27308071, 5054362343), (27322091, 7807483601),
  (27348871, 2526143167), (27418027, 7121770529), (27419651, 3222939431), (27444095, 5229229807),
  (27514511, 2747630167), (27676039, 2266601329), (27716287, 2397096001), (27716851, 3603487087),
  (27727235, 7329052103), (27804811, 3109437127), (27808847, 3927453631), (27828088, 3549206201),
  (27904384, 2410330217), (27942460, 4298135447), (28069516, 2249746801), (28196911, 5887014481),
  (28252907, 4067150671), (28267516, 7843380871), (28287784, 3384586721), (28290988, 3367864393),
  (28328356, 6887964311), (28330771, 6717818759), (28372319, 4369206607), (28496699, 2125103753),
  (28600415, 5266287527), (28682347, 2168232433), (28760347, 3623774263), (28765699, 3829320281),
  (28850464, 5508195233), (28902076, 3127270681), (28930535, 4437620569), (28996387, 4977021953),
  (29000248, 4115710633), (29006671, 8480456729), (29024788, 2550780503), (29055311, 3837161719),
  (29128879, 4681865623), (29134819, 7671032071), (29180827, 4533622111), (29205076, 3507122383),
  (29257228, 3340049737), (29274340, 3374227057), (29292400, 2347440577), (29307124, 4577167999),
  (29324008, 3596018521), (29382991, 2488988897), (29409979, 5989334807), (29438959, 5893800593),
  (29484071, 4828770703), (29490160, 3699638801), (29579791, 2415706649), (29628928, 8180260097),
  (29657591, 2496609889), (29733667, 6183150497), (29741824, 5622463079), (29869900, 5479145417),
  (29872960, 2994995767), (29943019, 4298287039), (29991247, 5418380647), (30134587, 5808524287),
  (30269356, 2161403327), (30318859, 8125221751), (30322151, 8065878167), (30368911, 3705833737),
  (30374599, 2353800577), (30411427, 2672303063), (30413555, 5188808321), (30464776, 6968264143),
  (30469447, 4195269887), (30493471, 3088541647), (30495779, 2940999463), (30504487, 8507284657),
  (30557671, 5100867463), (30573967, 7622660993), (30589000, 6958311007), (30590675, 5144607617),
  (30697519, 2490269641), (30723787, 6429275833), (30757051, 4365825889), (30945487, 6079473167),
  (30972064, 2647758937), (30972556, 6645914039), (31057471, 6295809967), (31128259, 3854803649),
  (31157524, 8266242599), (31230424, 3586425023), (31234480, 5730027673), (31244980, 5608405273),
  (31260844, 7200526111), (31390171, 5244437201), (31460500, 4054757983), (31554139, 6406920007),
  (31622227, 5953638329), (31674727, 4078983833)]

def indices := ThabitHighDistinct2048.indices ++ rows.map Prod.fst

private def lookup (n : ℕ) : Bool :=
  (if n≤29180827 then (if n≤27808847 then (if n≤27284236 then (if n≤26856287 then (if n≤26823787 then (if n≤26230036 then (n==26230036) else (if n≤26685307 then (n==26685307) else (n==26823787))) else (if n≤26826911 then (n==26826911) else (if n≤26832967 then (n==26832967) else (n==26856287)))) else (if n≤27051367 then (if n≤26986156 then (n==26986156) else (if n≤27047404 then (n==27047404) else (n==27051367))) else (if n≤27226288 then (if n≤27133867 then (n==27133867) else (n==27226288)) else (if n≤27227735 then (n==27227735) else (n==27284236))))) else (if n≤27444095 then (if n≤27322091 then (if n≤27292447 then (n==27292447) else (if n≤27308071 then (n==27308071) else (n==27322091))) else (if n≤27418027 then (if n≤27348871 then (n==27348871) else (n==27418027)) else (if n≤27419651 then (n==27419651) else (n==27444095)))) else (if n≤27716287 then (if n≤27514511 then (n==27514511) else (if n≤27676039 then (n==27676039) else (n==27716287))) else (if n≤27727235 then (if n≤27716851 then (n==27716851) else (n==27727235)) else (if n≤27804811 then (n==27804811) else (n==27808847)))))) else (if n≤28600415 then (if n≤28267516 then (if n≤27942460 then (if n≤27828088 then (n==27828088) else (if n≤27904384 then (n==27904384) else (n==27942460))) else (if n≤28196911 then (if n≤28069516 then (n==28069516) else (n==28196911)) else (if n≤28252907 then (n==28252907) else (n==28267516)))) else (if n≤28328356 then (if n≤28287784 then (n==28287784) else (if n≤28290988 then (n==28290988) else (n==28328356))) else (if n≤28372319 then (if n≤28330771 then (n==28330771) else (n==28372319)) else (if n≤28496699 then (n==28496699) else (n==28600415))))) else (if n≤28996387 then (if n≤28765699 then (if n≤28682347 then (n==28682347) else (if n≤28760347 then (n==28760347) else (n==28765699))) else (if n≤28902076 then (if n≤28850464 then (n==28850464) else (n==28902076)) else (if n≤28930535 then (n==28930535) else (n==28996387)))) else (if n≤29024788 then (if n≤29000248 then (n==29000248) else (if n≤29006671 then (n==29006671) else (n==29024788))) else (if n≤29128879 then (if n≤29055311 then (n==29055311) else (n==29128879)) else (if n≤29134819 then (n==29134819) else (n==29180827))))))) else (if n≤30411427 then (if n≤29628928 then (if n≤29324008 then (if n≤29274340 then (if n≤29205076 then (n==29205076) else (if n≤29257228 then (n==29257228) else (n==29274340))) else (if n≤29292400 then (n==29292400) else (if n≤29307124 then (n==29307124) else (n==29324008)))) else (if n≤29438959 then (if n≤29382991 then (n==29382991) else (if n≤29409979 then (n==29409979) else (n==29438959))) else (if n≤29490160 then (if n≤29484071 then (n==29484071) else (n==29490160)) else (if n≤29579791 then (n==29579791) else (n==29628928))))) else (if n≤29991247 then (if n≤29741824 then (if n≤29657591 then (n==29657591) else (if n≤29733667 then (n==29733667) else (n==29741824))) else (if n≤29872960 then (if n≤29869900 then (n==29869900) else (n==29872960)) else (if n≤29943019 then (n==29943019) else (n==29991247)))) else (if n≤30318859 then (if n≤30134587 then (n==30134587) else (if n≤30269356 then (n==30269356) else (n==30318859))) else (if n≤30368911 then (if n≤30322151 then (n==30322151) else (n==30368911)) else (if n≤30374599 then (n==30374599) else (n==30411427)))))) else (if n≤30945487 then (if n≤30557671 then (if n≤30469447 then (if n≤30413555 then (n==30413555) else (if n≤30464776 then (n==30464776) else (n==30469447))) else (if n≤30495779 then (if n≤30493471 then (n==30493471) else (n==30495779)) else (if n≤30504487 then (n==30504487) else (n==30557671)))) else (if n≤30590675 then (if n≤30573967 then (n==30573967) else (if n≤30589000 then (n==30589000) else (n==30590675))) else (if n≤30723787 then (if n≤30697519 then (n==30697519) else (n==30723787)) else (if n≤30757051 then (n==30757051) else (n==30945487))))) else (if n≤31234480 then (if n≤31057471 then (if n≤30972064 then (n==30972064) else (if n≤30972556 then (n==30972556) else (n==31057471))) else (if n≤31157524 then (if n≤31128259 then (n==31128259) else (n==31157524)) else (if n≤31230424 then (n==31230424) else (n==31234480)))) else (if n≤31390171 then (if n≤31244980 then (n==31244980) else (if n≤31260844 then (n==31260844) else (n==31390171))) else (if n≤31554139 then (if n≤31460500 then (n==31460500) else (n==31554139)) else (if n≤31622227 then (n==31622227) else (n==31674727))))))))

private theorem valid : rows.all (ThabitThirdWideFactor.test 26 33)=true := by decide +kernel

theorem excluded {n : ℕ} (mem : n∈indices) : ¬Triple n := by
  rcases List.mem_append.mp mem with old | fresh
  · exact ThabitHighDistinct2048.excluded old
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp fresh
  exact ThabitThirdWideFactor.excluded (List.all_eq_true.mp valid _ h)

theorem count : indices.length=14903 := by
  have size : rows.length=110 := by decide +kernel
  simp only [indices,List.length_append,List.length_map,ThabitHighDistinct2048.count,size]

theorem distinct : indices.Nodup := by
  let fresh := rows.map Prod.fst
  have unique : fresh.Nodup := by decide +kernel
  have oldMiss : ThabitHighDistinct2048.indices.all (fun n => !lookup n)=true := by decide +kernel
  have newHit : fresh.all lookup=true := by decide +kernel
  apply List.Nodup.append ThabitHighDistinct2048.distinct unique
  intro n ho hf
  have no := List.all_eq_true.mp oldMiss n ho
  have yes := List.all_eq_true.mp newHit n hf
  simp [yes] at no

#print axioms excluded
#print axioms count
#print axioms distinct
end ThabitArchiveTotal14903
