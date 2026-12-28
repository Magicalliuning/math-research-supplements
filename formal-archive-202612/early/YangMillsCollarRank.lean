import YangMillsObserverGap
import YangMillsLocalSpectralSeed
import Mathlib.Algebra.Polynomial.Roots

namespace YangMillsCollarRank
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsDampedGradient YangMillsLightfrontWindow
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def interval (a b : ℝ) : Set Spacetime := {p | a < time p ∧ time p < b}

private theorem oi (a b : ℝ) : IsOpen (interval a b) := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  exact (isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)

/-- With even one visible positive energy below b, every energy in a
nonempty interval below b is attained in the visible joint spectrum. -/
theorem interval_of_band (T : WightmanTheory H L) (w : T.W0) {a b : ℝ}
    (hab : a < b) (present : T.energyMomentum.projection (band b) ≠ 0) :
    ∃ l ∈ Ioo a b, ∀ u ∈ Ioo l b, ∃ p ∈ visible T.energyMomentum, time p = u := by
  have witness := mt (open_zero T.energyMomentum (band_open b)).mpr present
  push Not at witness
  obtain ⟨p,hp,hlo,hhi⟩ := witness
  obtain ⟨l,hl,hlb⟩ := exists_between (max_lt hab hhi)
  refine ⟨l,⟨(le_max_left _ _).trans_lt hl,hlb⟩,?_⟩
  intro u hu
  have htu : time p < u := ((le_max_right _ _).trans_lt hl).trans hu.1
  have hu0 : 0 < u := hlo.trans htu
  have sqr : transverseSq p ≤ u^2 := by
    unfold transverseSq
    have hs := (sq_le_sq₀ hlo.le hu0.le).mpr htu.le
    linarith [sq_nonneg (p 0)]
  obtain ⟨q,hq,he,_⟩ := at_energy T w hp hlo hu0 sqr
  exact ⟨q,hq,he⟩

/-- The zeros of a nonzero polynomial may be omitted in a collar test.
Its energy variable is physical energy of this same theory. -/
theorem gap_of_polynomial (T : WightmanTheory H L) (w : T.W0) {a b : ℝ}
    (hab : a < b) (Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (kills : ∀ p ∈ visible T.energyMomentum, p ∈ interval a b → Q.eval (time p) = 0) :
    T.energyMomentum.projection (band b) = 0 := by
  by_contra hn
  obtain ⟨l,hl,h⟩ := interval_of_band T w hab hn
  apply hQ
  apply Q.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite hl.2).mono
  intro u hu
  obtain ⟨p,hp,he⟩ := h u hu
  have hit : p ∈ interval a b := ⟨he ▸ hl.1.trans hu.1, he ▸ hu.2⟩
  change Q.eval u = 0
  simpa only [he] using kills p hp hit

/-- The collar can have finitely many exceptional energies. A dense
family in the same Hilbert space supplies the scalar detecting measure. -/
theorem gap_of_seed (T : WightmanTheory H L) (w : T.W0) {a b : ℝ}
    (hab : a < b) (Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞) (weights : ∀ i, c i ≠ 0)
    (dense : Dense (Submodule.span ℂ (range v) : Set H.carrier))
    (null : YangMillsLocalSpectralSeed.seed T.energyMomentum v c
        (interval a b ∩ {p | Q.eval (time p) ≠ 0}) = 0) :
    T.energyMomentum.projection (band b) = 0 := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have om : IsOpen (interval a b ∩ {p | Q.eval (time p) ≠ 0}) :=
    (oi a b).inter (isOpen_ne_fun (Q.continuous.comp ct) continuous_const)
  have removed := (YangMillsLocalSpectralSeed.null_iff _ v c weights dense om.measurableSet).mp null
  apply gap_of_polynomial T w hab Q hQ
  intro p hp hin
  by_contra he
  exact (open_zero _ om).mp removed p hp ⟨hin,he⟩

/-- A singular finite Hankel form supplies such a polynomial. On a
bounded collar its squared norm is integrable for every finite seed. -/
theorem gap_of_moment_zero (T : WightmanTheory H L) (w : T.W0) {a b : ℝ}
    (hab : a < b) (Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞) (weights : ∀ i, c i ≠ 0)
    (dense : Dense (Submodule.span ℂ (range v) : Set H.carrier))
    (intg : IntegrableOn (fun p => (Q.eval (time p))^2) (interval a b)
      (YangMillsLocalSpectralSeed.seed T.energyMomentum v c))
    (zero : (∫ p in interval a b, (Q.eval (time p))^2
      ∂(YangMillsLocalSpectralSeed.seed T.energyMomentum v c)) = 0) :
    T.energyMomentum.projection (band b) = 0 := by
  apply gap_of_seed T w hab Q hQ v c weights dense
  let μ := YangMillsLocalSpectralSeed.seed T.energyMomentum v c
  have ha : (fun p => (Q.eval (time p))^2) =ᵐ[μ.restrict (interval a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) intg).mp zero
  have hz : ∀ᵐ p ∂μ.restrict (interval a b), Q.eval (time p) = 0 :=
    ha.mono fun p hp => by
      change (Q.eval (time p))^2 = 0 at hp
      exact (sq_eq_zero_iff).mp hp
  have ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have ms : MeasurableSet {p | Q.eval (time p) ≠ 0} :=
    (isOpen_ne_fun (Q.continuous.comp ct) continuous_const).measurableSet
  have hn := ae_iff.mp hz
  change (μ.restrict (interval a b)) {p | Q.eval (time p) ≠ 0} = 0 at hn
  rwa [Measure.restrict_apply ms,inter_comm] at hn

/-- If the normalized positive thermal spectrum has purity R, the
weight excluded by removing its largest level bounds the number k of
excited levels with energy below a physical threshold (Boltzmann
factor at least t relative to the largest level). -/
theorem thermal_count {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (o : ι) (modes : Finset ι) (positive : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (top : ∀ i, p i ≤ p o) (exc : o ∉ modes)
    {t : ℝ} (ht : 0 ≤ t) (inside : ∀ i ∈ modes, t * p o ≤ p i) :
    (modes.card : ℝ) * t * (∑ i, (p i)^2) ≤ 1 - ∑ i, (p i)^2 := by
  have purity : (∑ i,(p i)^2) ≤ p o := by
    calc
      _ ≤ ∑ i, p i * p o := Finset.sum_le_sum fun i _ => by
        simpa [pow_two] using mul_le_mul_of_nonneg_left (top i) (positive i)
      _ = p o := by rw [← Finset.sum_mul,norm,one_mul]
  have subset : insert o modes ⊆ Finset.univ := Finset.subset_univ _
  have budget := Finset.sum_le_sum_of_subset_of_nonneg (f := p) subset (fun i _ _ => positive i)
  rw [norm,Finset.sum_insert exc] at budget
  have lo := Finset.sum_le_sum (s := modes) inside
  simp only [Finset.sum_const,nsmul_eq_mul] at lo
  have prod := mul_le_mul_of_nonneg_left purity (mul_nonneg (Nat.cast_nonneg modes.card) ht)
  linarith only [purity, prod, budget, show (modes.card : ℝ) * t * p o ≤ ∑ i ∈ modes, p i by simpa only [mul_assoc] using lo]

end
end YangMillsCollarRank
