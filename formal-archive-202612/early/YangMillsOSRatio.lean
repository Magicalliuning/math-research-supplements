import YangMillsOSLocalization

/-! A signed three-time Wilson reading detects a failure of a proposed mass
threshold. The sign may be tested at arbitrarily late physical times; each
finite-cutoff reading is taken in the prescribed order. -/
namespace YangMillsOSRatio
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set YangMillsPhaseInfrared YangMillsOrderedHeat
open scoped Topology
noncomputable section

theorem convex_alternative (a : ℕ → ℝ)
    (hc : ∀ n, a (n+1)-a n ≤ a (n+2)-a (n+1)) :
    Antitone a ∨ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ a (n+1)-a n := by
  by_cases h : ∀ n, a (n+1) ≤ a n
  · exact Or.inl (antitone_nat_of_succ_le h)
  · push Not at h
    obtain ⟨k,hk⟩ := h
    exact Or.inr ⟨_,sub_pos.mpr hk,(eventually_ge_atTop k).mono fun _ hkn =>
      (monotone_nat_of_le_succ hc) hkn⟩

def defect (m x y z : ℝ) := Real.exp m * (y-z) - (x-y)

variable {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {T : Hierarchy C}

def finiteValue (A : ℕ → WilsonProbe C) (order : ℕ → ℕ) (n : ℕ) (b : ℕ × ℕ) :=
  (A n).finiteReading b.2 (order b.1)

def finiteDefect (A : ℕ → WilsonProbe C) (order : ℕ → ℕ) (m : ℝ) (n : ℕ) (b : ℕ × ℕ) :=
  defect m (finiteValue A order n b) (finiteValue A order (n+1) b)
    (finiteValue A order (n+2) b)

/-- Either the mean scaled first difference is bounded at all times, or at
every sufficiently late time the signed three-time reading is positive on an
eventual set of genuine finite Wilson cutoffs. In the second case the margin
is at least δ exp(-mn), for a fixed δ>0 depending on this probe. -/
theorem finite_alternative (P : T.Properties order) (A : ℕ → WilsonProbe C)
    (M : T.Character → Measure Spacetime) [∀ i, IsFiniteMeasure (M i)] (m : ℝ)
    (hc : ∀ n, Continuous (fun i => heat (M i) n))
    (reads : ∀ n, (A n).limitReading T = ∫ i, heat (M i) n ∂T.phaseMeasure) :
    (∃ B : ℝ, ∀ n : ℕ, ∀ᶠ b in cutoffs,
       (Real.exp m)^n * (finiteValue A order n b - finiteValue A order (n+1) b) ≤ B) ∨
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs,
       δ < (Real.exp m)^n * finiteDefect A order m n b) := by
  let : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  let r := Real.exp m
  let a (n : ℕ) := ∫ i, profile (M i) m n ∂T.phaseMeasure
  have intH (n : ℕ) := (hc n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := T.phaseMeasure)
  have ip (n : ℕ) : Integrable (fun i => profile (M i) m n) T.phaseMeasure :=
    ((intH n).sub (intH (n+1))).const_mul _
  have hcA (n : ℕ) : a (n+1)-a n ≤ a (n+2)-a (n+1) := by
    unfold a
    rw [← integral_sub (ip _) (ip _), ← integral_sub (ip _) (ip _)]
    exact integral_mono ((ip _).sub (ip _)) ((ip _).sub (ip _)) (fun _ => profile_convex ..)
  have ae (n : ℕ) : a n = r^n * ((A n).limitReading T - (A (n+1)).limitReading T) := by
    simp only [a,profile,r,integral_const_mul,reads,integral_sub (intH n) (intH (n+1))]
  have approx (n : ℕ) : Tendsto (fun b => r^n * (finiteValue A order n b -
      finiteValue A order (n+1) b)) cutoffs (𝓝 (a n)) := by
    rw [ae]
    exact tendsto_const_nhds.mul ((probe_limit P _).sub (probe_limit P _))
  rcases convex_alternative a hcA with h|⟨δ,hδ,h⟩
  · left
    refine ⟨a 0+1,fun n => ?_⟩
    exact ((approx n).eventually (gt_mem_nhds (by linarith [h (Nat.zero_le n)] :
      a n < a 0 + 1))).mono fun _ hh => hh.le
  · right
    refine ⟨δ/2,half_pos hδ,h.mono ?_⟩
    intro n hn
    have t := (approx (n+1)).sub (approx n)
    have he := t.eventually (lt_mem_nhds ((half_lt_self hδ).trans_le hn))
    filter_upwards [he] with b hb
    change δ/2 < r^(n+1) * (_ - _) - r^n * (_ - _) at hb
    change δ/2 < r^n * (r * (_-_) - (_-_))
    simpa only [pow_succ, mul_sub, mul_assoc] using hb

/-- Vanishing finite-cutoff comparison error at cofinally many times is
enough; no uniform bound on the three separate readings is required. -/
theorem bound_of_cofinal_comparison (P : T.Properties order) (A : ℕ → WilsonProbe C)
    (M : T.Character → Measure Spacetime) [∀ i, IsFiniteMeasure (M i)] (m : ℝ)
    (hc : ∀ n, Continuous (fun i => heat (M i) n))
    (reads : ∀ n, (A n).limitReading T = ∫ i, heat (M i) n ∂T.phaseMeasure)
    (cmp : ∃ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ b in cutoffs, finiteDefect A order m n b ≤ ε) :
    ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs,
      (Real.exp m)^n * (finiteValue A order n b - finiteValue A order (n+1) b) ≤ B := by
  rcases finite_alternative P A M m hc reads with ⟨B,h⟩|⟨δ,hδ,h⟩
  · exact ⟨B,Frequently.of_forall h⟩
  obtain ⟨n,hn,hb⟩ := (cmp.and_eventually h).exists
  let c := (Real.exp m)^n
  have hpos : 0 < c := pow_pos (Real.exp_pos _) _
  obtain ⟨b,hl,hh⟩ := ((hn (δ/c) (div_pos hδ hpos)).and_eventually hb).exists
  exact False.elim (hh.not_ge (by
    change c * _ ≤ δ
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp hl))

end
end YangMillsOSRatio
