import Trace

/-!
# Uniform continuity in the final phases
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace RotorTrace
open OMA.S_oeis_a402155 RotorHarmonic RotorDipoleTransfer RotorCycles RotorSpectrum Finset

def Match (F : Finset Site) (z w : ZTable) := ∀ v ∈ F, z v % 4 = w v % 4

def Reads (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset Site,
    ∀ (n m : ℕ) (z w : ZTable), Balanced n z → Balanced m w →
      Match F z w → |f n - f m| < ε

def Exact (f : ℕ → ℤ) : Prop :=
  ∃ F : Finset Site, ∀ (n m : ℕ) (z w : ZTable), Balanced n z → Balanced m w →
    Match F z w → f n = f m

theorem exact_of_reads {f : ℕ → ℤ} (h : Reads (fun n => (f n:ℝ))) : Exact f := by
  obtain ⟨F,hF⟩ := h 1 zero_lt_one
  refine ⟨F,fun n m z w hz hw ha => ?_⟩
  have v : |(f n:ℝ) - (f m:ℝ)| < 1 := hF n m z w hz hw ha
  have b : |f n - f m| < (1:ℤ) := by exact_mod_cast v
  rw [abs_lt] at b
  omega

theorem reads_linear {f g : ℕ → ℝ} (a b : ℝ) (hf : Reads f) (hg : Reads g) :
    Reads (fun n => a*f n + b*g n) := by
  intro ε h
  let d := ε / (|a|+|b|+1)
  have hp : 0 < |a|+|b|+1 := by positivity
  have pd : 0 < d := div_pos h hp
  obtain ⟨X,hX⟩ := hf d pd
  obtain ⟨Y,hY⟩ := hg d pd
  refine ⟨X ∪ Y, fun n m z w hz hw e => ?_⟩
  have ha := hX n m z w hz hw (fun v hv => e v (mem_union.mpr (.inl hv)))
  have hb := hY n m z w hz hw (fun v hv => e v (mem_union.mpr (.inr hv)))
  rw [show a*f n + b*g n - (a*f m + b*g m) = a*(f n-f m)+b*(g n-g m) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left ha.le (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)))
  have g1 : d*(|a|+|b|+1) = ε := div_mul_cancel₀ _ hp.ne'
  linarith

lemma gain_bound {n : ℕ} {z : ZTable} (hz : Balanced n z) {i : ℤ}
    (p : Witness i) (v : Site) :
    |gain p.potential v (z v%4).toNat| ≤ p.majorant v := by
  by_cases h : 0 < v.2
  · exact p.bound v h _ (by omega)
  · simpa [hz.2.1 v (not_lt.mp h),gain] using p.nonneg v

lemma finite_trace {n : ℕ} {z : ZTable} (hz : Balanced n z) {i : ℤ}
    (p : Witness i) (D : Finset Site) (hD : ∀ v, z v ≠ 0 → v ∈ D) :
    diff n i = ∑ v ∈ D, gain p.potential v (z v%4).toNat := by
  rw [trace hz p]
  apply tsum_eq_sum
  intro v hv
  have e : z v = 0 := by by_contra ne;exact hv (hD _ ne)
  simp [e,gain]

lemma local_difference {i : ℤ} (p : Witness i) : Reads (fun n => diff n i) := by
  intro ε he
  have hball : Metric.ball (0:ℝ) (ε/2) ∈ nhds (0:ℝ) :=
    Metric.ball_mem_nhds _ (by linarith)
  obtain ⟨F,hF⟩ := (summable_iff_vanishing.mp p.summable) _ hball
  refine ⟨F,fun n m z w hz hw ha => ?_⟩
  obtain ⟨X,hX⟩ := hz.1
  obtain ⟨Y,hY⟩ := hw.1
  let D := X ∪ Y
  change |diff n i - diff m i| < ε
  rw [finite_trace hz p D (fun _ h => mem_union.mpr (.inl (hX _ h))),
    finite_trace hw p D (fun _ h => mem_union.mpr (.inr (hY _ h))),← sum_sub_distrib]
  let g (v : Site) := gain p.potential v (z v%4).toNat - gain p.potential v (w v%4).toNat
  have drop : ∑ v ∈ D \ F, g v = ∑ v ∈ D, g v := by
    refine sum_subset sdiff_subset ?_
    intro v hv no
    have a : v ∈ F := by by_contra h;exact no (mem_sdiff.mpr ⟨hv,h⟩)
    simp only [g,ha v a,sub_self]
  change |∑ v ∈ D, g v| < ε
  rw [← drop]
  have tail := hF (D \ F) sdiff_disjoint
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at tail
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ v ∈ D \ F, 2 * p.majorant v := by
      apply sum_le_sum
      intro v _
      exact (abs_sub _ _).trans (by linarith [gain_bound hz p v,gain_bound hw p v])
    _ < ε := by rw [← mul_sum]; linarith [(abs_lt.mp tail).2]

theorem read_diff (i : ℤ) : Reads (fun n => diff n i) :=
  local_difference (RotorDipoleKernel.witness i
    (RotorDipoleTranslate.summable_all RotorScoreReduction.adjacent i))

theorem read_wave (k : ℕ) (i : ℤ) : Reads (fun n => wave (diff n) k i) := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    simpa only [wave,zero_mul,add_zero] using reads_linear 2 0 (read_diff i) (read_diff i)
  | one =>
    simpa only [wave,one_mul,neg_one_mul,sub_eq_add_neg] using
      reads_linear 1 (-1) (reads_linear 2 (-1) (read_diff i) (read_diff (i+1))) (read_diff (i-1))
  | more k ih jh =>
    simp only [wave.eq_3]
    simpa only [one_mul,neg_one_mul,neg_mul,sub_eq_add_neg] using
      reads_linear 1 (-4) (reads_linear 1 (-1)
        (reads_linear 2 (-1) (jh i) (jh (i+1))) (jh (i-1))) (ih i)

theorem exact_stencil (k : ℕ) (hk : 0 < k) : Exact (stencil k) := by
  apply exact_of_reads
  simp only [stencil_real _ _ hk,sub_eq_add_neg,← neg_mul]
  exact reads_linear _ _ (read_wave _ _) (read_diff _)

theorem exact_parity : Exact parityScore := by
  have h1 := read_diff 1
  have h2 := read_diff 2
  have h3 := read_diff 3
  have calcEq : (fun n => (parityScore n:ℝ)) =
      fun n => 1 * (6 * diff n 1 + (-10) * diff n 2) + 2 * diff n 3 := by
    funext n
    have eq := congrArg (fun z : ℝ => (n:ℝ)*z) RotorMoment.identity
    unfold diff parityScore
    push_cast
    linarith
  apply exact_of_reads
  rw [calcEq]
  exact reads_linear _ _ (reads_linear _ _ h1 h2) h3

end RotorTrace
end
#print axioms RotorTrace.read_diff
#print axioms RotorTrace.exact_stencil
#print axioms RotorTrace.exact_parity
