import YangMillsCurvatureBracket
import YangMillsCyclicSector
import YangMillsHaarContraction
import YangMillsHardSector
import YangMillsPlaquetteCurvature
import YangMillsSectorLimit
import YangMillsSectorSlab
import YangMillsSlicePressure
import YangMillsThermalPacking
import YangMillsTorusCycles
import YangMillsTwistMoment

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLightfrontWindow YangMillsHardSector

example {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (h : T.W0)
    {q d v : ℝ} (hq : 0 < q) (hd : 0 < d) (hv : q < v)
    (empty : T.energyMomentum.projection {p | |p 0-q|<d ∧ time p<v}=0) :
    T.energyMomentum.projection {p | 0<time p ∧ time p<Real.sqrt (v^2-q^2)}=0 :=
  band_of_box T h hq hd hv empty

example {ι : Type*} [Fintype ι] [DecidableEq ι] (C F : Finset ι) (hit : ι → ι → Bool)
    (l : ι → ℝ) (m : ι → ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i j, 0 ≤ m i j)
    (b h k : ℕ) {s t B : ℝ} (hs : 0 < s) (ht : 0 < t) (hB : 0 ≤ B)
    (dest : ∀ i j, hit i j = true → i ∉ C → j ∈ F)
    (balance : ∀ i j, hit i j = true → l i^(b+h*k) ≤ B*l j^(b+h*k)) :
    (∑ i, ∑ j, if hit i j then l i^(b+h*k)*m i j else 0) ≤
      (s*(∑ i ∈ C, l i^(b+h*(k+1))) + (∑ i, l i^b*(∑ j, m i j)^(k+1))/s^k) +
      B*(t*(∑ j ∈ F, l j^(b+h*(k+1))) + (∑ j, l j^b*(∑ i, m i j)^(k+1))/t^k) :=
  YangMillsSectorSlab.window_budget C F hit l m hl hm b h k hs ht hB dest balance

/-- info: (24, 576, 13824, 13824, 41472) -/
#guard_msgs in
#eval YangMillsHaarContraction.certificate

#print axioms YangMillsCurvatureBracket.ratios_below_one
#print axioms YangMillsCurvatureBracket.price_one
#print axioms YangMillsCurvatureBracket.price_two
#print axioms YangMillsCurvatureBracket.cayley_mono
#print axioms YangMillsCurvatureBracket.negative_at_one
#print axioms YangMillsCurvatureBracket.positive_at_two
#print axioms YangMillsCyclicSector.coefficient_mass
#print axioms YangMillsCyclicSector.recovery
#print axioms YangMillsCyclicSector.sector_error
#print axioms YangMillsCyclicSector.window_count
#print axioms YangMillsHaarContraction.covariance_contract
#print axioms YangMillsHardSector.box_open
#print axioms YangMillsHardSector.band_of_box
#print axioms YangMillsHardSector.velocity_support
#print axioms YangMillsPlaquetteCurvature.pair_sum
#print axioms YangMillsPlaquetteCurvature.connected
#print axioms YangMillsPlaquetteCurvature.scaled_cayley
#print axioms YangMillsPlaquetteCurvature.hard_coefficient
#print axioms YangMillsPlaquetteCurvature.degree_cap
#print axioms YangMillsSectorLimit.stack_bounded
#print axioms YangMillsSectorLimit.vanish_by_threshold
#print axioms YangMillsSectorSlab.split_power
#print axioms YangMillsSectorSlab.sector_moment
#print axioms YangMillsSectorSlab.endpoint_split
#print axioms YangMillsSectorSlab.window_budget
#print axioms YangMillsSlicePressure.one_link
#print axioms YangMillsSlicePressure.schur
#print axioms YangMillsSlicePressure.face_flip
#print axioms YangMillsSlicePressure.translation_gauge
#print axioms YangMillsThermalPacking.block_stochastic
#print axioms YangMillsThermalPacking.bound_of_matchings
#print axioms YangMillsThermalPacking.cover
#print axioms YangMillsTorusCycles.swap_iff
#print axioms YangMillsTorusCycles.bezout_swap
#print axioms YangMillsTorusCycles.swap_shift
#print axioms YangMillsTwistMoment.binomial_mass
#print axioms YangMillsTwistMoment.sector_price
#print axioms YangMillsTwistMoment.initial_price
#print axioms YangMillsTwistMoment.filter_stability
#print axioms YangMillsTwistMoment.rate_budget
#print axioms YangMillsTorusCycles.swapTorus
