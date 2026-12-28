import ThabitIndependentPeriods

/-! Independent odd periods sharpen the bound from the 55,440-period sieve. -/
namespace ThabitCoprimeWheel
open ThabitIndependentPeriods
open ThabitIntervalSieve (Triple)
set_option exponentiation.threshold 8000
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem wheel0 : Bound 55440 3649 := ⟨ThabitPeriodic55440.residues,ThabitPeriodic55440.residues_card.le,fun _ hn hp => ThabitPeriodic55440.residue_obstruction hn hp⟩

private theorem wheel1 : Bound 1275120 72980 :=
  combine (L:=55440) (M:=23) (A:=3649) (B:=20) (by decide) (by decide) (by decide +kernel) wheel0
    (from_period (L:=23) (d:=47) (c:=20) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

theorem interval1 {start : ℕ} (inds : Finset ℕ)
    (inside : ∀ n∈inds, start≤n ∧ n<start+1275120) (prime : ∀ n∈inds, 7<n ∧ Triple n) :
    inds.card≤72980 := interval wheel1 inds inside prime

private theorem wheel2 : Bound 54830160 2919200 :=
  combine (L:=1275120) (M:=43) (A:=72980) (B:=40) (by decide) (by decide) (by decide +kernel) wheel1
    (from_period (L:=43) (d:=431) (c:=40) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel3 : Bound 4550903280 233536000 :=
  combine (L:=54830160) (M:=83) (A:=2919200) (B:=80) (by decide) (by decide) (by decide +kernel) wheel2
    (from_period (L:=83) (d:=167) (c:=80) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel4 : Bound 596168329680 29892608000 :=
  combine (L:=4550903280) (M:=131) (A:=233536000) (B:=128) (by decide) (by decide) (by decide +kernel) wheel3
    (from_period (L:=131) (d:=263) (c:=128) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel5 : Bound 106714131012720 5261099008000 :=
  combine (L:=596168329680) (M:=179) (A:=29892608000) (B:=176) (by decide) (by decide) (by decide +kernel) wheel4
    (from_period (L:=179) (d:=359) (c:=176) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

theorem interval5 {start : ℕ} (inds : Finset ℕ)
    (inside : ∀ n∈inds, start≤n ∧ n<start+106714131012720) (prime : ∀ n∈inds, 7<n ∧ Triple n) :
    inds.card≤5261099008000 := interval wheel5 inds inside prime

private theorem wheel6 : Bound 20382399023429520 989086613504000 :=
  combine (L:=106714131012720) (M:=191) (A:=5261099008000) (B:=188) (by decide) (by decide) (by decide +kernel) wheel5
    (from_period (L:=191) (d:=383) (c:=188) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel7 : Bound 1487915128710354960 71214236172288000 :=
  combine (L:=20382399023429520) (M:=73) (A:=989086613504000) (B:=72) (by decide) (by decide) (by decide +kernel) wheel6
    (from_period (L:=73) (d:=439) (c:=72) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel8 : Bound 355611715761774835440 16806559736659968000 :=
  combine (L:=1487915128710354960) (M:=239) (A:=71214236172288000) (B:=236) (by decide) (by decide) (by decide +kernel) wheel7
    (from_period (L:=239) (d:=479) (c:=236) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel9 : Bound 89258540656205483695440 4168026814691672064000 :=
  combine (L:=355611715761774835440) (M:=251) (A:=16806559736659968000) (B:=248) (by decide) (by decide) (by decide +kernel) wheel8
    (from_period (L:=251) (d:=503) (c:=248) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel10 : Bound 32043816095577768646662960 1483817546030235254784000 :=
  combine (L:=89258540656205483695440) (M:=359) (A:=4168026814691672064000) (B:=356) (by decide) (by decide) (by decide +kernel) wheel9
    (from_period (L:=359) (d:=719) (c:=356) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel11 : Bound 13426358944047085062951780240 617268099148577865990144000 :=
  combine (L:=32043816095577768646662960) (M:=419) (A:=1483817546030235254784000) (B:=416) (by decide) (by decide) (by decide +kernel) wheel10
    (from_period (L:=419) (d:=839) (c:=416) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel12 : Bound 5786760704884293662132217283440 264190746435591326643781632000 :=
  combine (L:=13426358944047085062951780240) (M:=431) (A:=617268099148577865990144000) (B:=428) (by decide) (by decide) (by decide +kernel) wheel11
    (from_period (L:=431) (d:=863) (c:=428) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel13 : Bound 2563534992263742092324572256563920 116243928431660183723263918080000 :=
  combine (L:=5786760704884293662132217283440) (M:=443) (A:=264190746435591326643781632000) (B:=440) (by decide) (by decide) (by decide +kernel) wheel12
    (from_period (L:=443) (d:=887) (c:=440) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel14 : Bound 1186916701418112588746276954789094960 53472207078563684512701402316800000 :=
  combine (L:=2563534992263742092324572256563920) (M:=463) (A:=116243928431660183723263918080000) (B:=460) (by decide) (by decide) (by decide +kernel) wheel13
    (from_period (L:=463) (d:=11113) (c:=460) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem wheel15 : Bound 582776100396293281074421984801445625360 26094437054339078042198284330598400000 :=
  combine (L:=1186916701418112588746276954789094960) (M:=491) (A:=53472207078563684512701402316800000) (B:=488) (by decide) (by decide) (by decide +kernel) wheel14
    (from_period (L:=491) (d:=983) (c:=488) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

theorem interval15 {start : ℕ} (inds : Finset ℕ)
    (inside : ∀ n∈inds, start≤n ∧ n<start+582776100396293281074421984801445625360) (prime : ∀ n∈inds, 7<n ∧ Triple n) :
    inds.card≤26094437054339078042198284330598400000 := interval wheel15 inds inside prime

def period : ℕ := 582776100396293281074421984801445625360
def capacity : ℕ := 26094437054339078042198284330598400000

theorem uniform : Bound period capacity := wheel15
theorem fraction : 200*capacity<9*period := by decide +kernel

theorem prefix_count (X : ℕ) (indices : Finset ℕ) (inside : ∀ n∈indices, n≤X)
    (hp : ∀ n∈indices, 7<n ∧ Triple n) : indices.card≤(X/period+1)*capacity :=
  ThabitIndependentPeriods.prefix_bound uniform X indices inside hp

#print axioms prefix_count
#print axioms uniform
#print axioms fraction
end ThabitCoprimeWheel
