import PairError

/-!
# An unconditional limit law for short pairs of A301743

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
The inverse statistic converges to the decimal cutoff density, even
when it is zero. This does not assume existence of natural density
along unrestricted integer cutoffs.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open Sum301.StuckTransfer Sum301.PrefixDensityClosure
open Filter Topology
noncomputable section

def prefixFrac (a : ℕ → ℕ) (n : ℕ) : ℝ := (A a n:ℝ)/10^n
def valueFrac (a : ℕ → ℕ) (n : ℕ) : ℝ := (H a n:ℝ)/10^n
def delta (a : ℕ → ℕ) : ℝ := ⨅ n, prefixFrac a n
def inverseCount (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  10*(H a n:ℝ)^2/(10^n*(pairs a n:ℝ))
def pairRatio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  10^n*(pairs a n:ℝ)/(H a n:ℝ)^2

theorem prefix_bounds (a : ℕ → ℕ) (n : ℕ) :
    0 ≤ prefixFrac a n ∧ prefixFrac a n ≤ 1 := by
  unfold prefixFrac
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast a_max a n

theorem below_prefix (a : ℕ → ℕ) : BddBelow (Set.range (prefixFrac a)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (prefix_bounds a i).1

theorem prefix_limit (a : ℕ → ℕ) : Tendsto (prefixFrac a) atTop (𝓝 (delta a)) := by
  apply tendsto_atTop_ciInf _ (below_prefix a)
  apply antitone_nat_of_succ_le
  intro i
  have f : (A a (i+1):ℝ) ≤ 10*(A a i:ℝ) := by
    have n := (Nat.le_add_right _ _).trans (a_next a i)
    exact_mod_cast n
  unfold prefixFrac
  calc
    _ ≤ 10*(A a i:ℝ)/10^(i+1) := div_le_div_of_nonneg_right f (by positivity)
    _ = _ := by rw [pow_succ];field_simp

theorem delta_bounds (a : ℕ → ℕ) : 0 ≤ delta a ∧ delta a ≤ 1 := by
  unfold delta
  exact ⟨le_ciInf (fun i => (prefix_bounds a i).1),
    (ciInf_le (below_prefix a) 0).trans (prefix_bounds _ _).2⟩

theorem summable_charge {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Summable (fun n => (chargeAt a n:ℝ)) := by
  apply summable_of_sum_range_le (c:=2040)
  · intro n
    exact_mod_cast charge_nonneg a n
  intro N
  have hz : reserve a 0 ≤ 204 := by
    have h := budget_zero a
    have p := a_max a 0
    rw [pow_zero] at p
    unfold reserve
    omega
  have hr : (reserve a 0:ℚ) ≤ 204 := by exact_mod_cast hz
  have b : (∑ n ∈ Finset.range N, chargeAt a n) ≤ 2040 := by
    have h := finite_spending ha N
    have p : (0:ℚ) ≤ 10*reserve a N / ((10:ℚ)^N) := by positivity
    linarith
  exact_mod_cast b

theorem summable_gap {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Summable (fun n => (gap a n:ℝ)) := by
  apply summable_of_sum_range_le (c:=600000000)
  · intro n
    have h : 0 ≤ gap a n := by unfold gap;positivity
    exact_mod_cast h
  intro n
  exact_mod_cast total_error ha n

theorem value_limit {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Tendsto (valueFrac a) atTop (𝓝 (delta a)) := by
  have small := (summable_charge ha).tendsto_atTop_zero
  have zero : Tendsto (fun n : ℕ => 2*(chargeAt a n:ℝ)) atTop (𝓝 0) := by
    simpa using small.const_mul (2:ℝ)
  have up : Tendsto (fun n => prefixFrac a n + 2*(chargeAt a n:ℝ)) atTop (𝓝 (delta a)) := by
    simpa using (prefix_limit a).add zero
  have dn : Tendsto (fun n => prefixFrac a n - 2*(chargeAt a n:ℝ)) atTop (𝓝 (delta a)) := by
    simpa using (prefix_limit a).sub zero
  have facts (n : ℕ) : (H a n:ℝ) ≤ (A a n:ℝ)+2*(spent a n:ℝ) ∧
        (A a n:ℝ) ≤ (H a n:ℝ)+2*(spent a n:ℝ) := by
    have h : H a n ≤ A a n+12 := termsBelow_le_prefSet_add_seed a n
    have k := a_from_h ha n
    have l : H a n ≤ A a n+2*spent a n := by unfold spent;omega
    have u : A a n ≤ H a n+2*spent a n := by unfold spent;omega
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le dn up ?_ ?_
  · intro n
    simp only [prefixFrac,valueFrac,chargeAt,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Rat.cast_ofNat]
    rw [sub_le_iff_le_add,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (facts n).2 (by positivity)
  · intro n
    simp only [prefixFrac,valueFrac,chargeAt,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Rat.cast_ofNat]
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (facts n).1 (by positivity)

/-- A single limit at decimal cutoffs exists for every actual greedy
sequence. It lies in [0,1], including the possible sparse endpoint. -/
theorem inverse_limit {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Tendsto (inverseCount a) atTop (𝓝 (delta a)) := by
  have t := (summable_gap ha).tendsto_atTop_zero.add (value_limit ha)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := gap_eq ha (show 0<n from hn)
  change (gap a n:ℝ)+valueFrac a n=inverseCount a n
  rw [h]
  unfold valueFrac inverseCount
  push_cast
  ring

theorem reciprocal {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 0<n) :
    inverseCount a n * pairRatio a n = 10 := by
  have p := one_pair ha hn
  have h : 0 < H a n := by have b := pairs_bound a n;omega
  unfold inverseCount pairRatio
  field_simp

theorem ratio_limit {a : ℕ → ℕ} (ha : IsLexEarliest a) (pos : 0 < delta a) :
    Tendsto (pairRatio a) atTop (𝓝 (10/delta a)) := by
  have c : Tendsto (fun _ : ℕ => (10:ℝ)) atTop (𝓝 10) := tendsto_const_nhds
  refine (c.div (inverse_limit ha) pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e := reciprocal ha (show 0<n from hn)
  have ne : inverseCount a n ≠ 0 := by intro h;rw [h,zero_mul] at e;norm_num at e
  exact (div_eq_iff ne).mpr ((mul_comm _ _).trans e).symm

theorem ratio_diverges {a : ℕ → ℕ} (ha : IsLexEarliest a) (sparse : delta a = 0) :
    Tendsto (pairRatio a) atTop atTop := by
  have h := inverse_limit ha
  rw [sparse] at h
  apply tendsto_atTop.2
  intro b
  have low : 0 < (10:ℝ)/(|b|+1) := by positivity
  filter_upwards [eventually_ge_atTop 1,h.eventually (Iio_mem_nhds low)] with n hn hsmall
  change inverseCount a n < (10:ℝ)/(|b|+1) at hsmall
  have g := (lt_div_iff₀ (by positivity : (0:ℝ) < |b|+1)).mp hsmall
  rw [←reciprocal ha (show 0<n from hn)] at g
  have k : 0 ≤ inverseCount a n := by unfold inverseCount;positivity
  exact le_trans (le_abs_self b) (le_trans (by linarith : |b| ≤ |b|+1)
    (lt_of_mul_lt_mul_left g k).le)

theorem delta_one_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    delta a = 1 ↔
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m : ℕ, 0 < m → ∃ i, a i=m) := by
  constructor
  · intro e
    apply density_one_prefixes_implies_permutation ha
    intro L
    refine ⟨0,fun n _ => ?_⟩
    have b : 1 ≤ prefixFrac a n := e ▸ (show delta a ≤ prefixFrac a n from ciInf_le (below_prefix a) n)
    unfold prefixFrac at b
    rw [le_div_iff₀ (by positivity),one_mul] at b
    have h : 10^n ≤ A a n := by exact_mod_cast b
    change L*(10^n - A a n) ≤ _
    rw [Nat.sub_eq_zero_of_le h,mul_zero]
    exact Nat.zero_le _
  · intro perm
    have all := permutation_implies_all_prefixes_present perm.2.2
    apply le_antisymm (delta_bounds a).2
    refine le_ciInf ?_
    intro n
    have e : A a n = 10^n := all n
    unfold prefixFrac
    rw [e,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

end
end Sum301.TenPairs
