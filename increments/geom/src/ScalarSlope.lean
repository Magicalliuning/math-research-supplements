import IntervalSelect
import PrefixContact

/- Two families of necessary integral inequalities after tilting a scalar
test by a slope through the prescribed mean. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {k : ℕ} {f : ℝ → ℝ} {u : ℝ}

lemma contact_nonneg (hk : 2 ≤ k) (hT : 1 ≤ (k:ℝ)*u)
    (hf : Continuous f) (ht : Tested k (k*u) f)
    {x y b : ℝ} (hx : x ∈ Icc (0:ℝ) (2*u)) (hy : y ∈ Icc (2*u) 1)
    (ex : initial f x = b) (ey : initial f y = b)
    (he : ∀ t ∈ Icc (0:ℝ) 1, b ≤ initial f t) :
    0 ≤ b := by
  obtain ⟨v,hv,hlo,hhi⟩ := upper_endpoints k hT hx hy
  have hm (i) : v i ∈ Icc (0:ℝ) 1 := by
    rcases hv i with h|h
    · rw [h]; exact ⟨hx.1,hx.2.trans (hy.1.trans hy.2)⟩
    rw [h]; exact ⟨hx.1.trans (hx.2.trans hy.1),hy.2⟩
  obtain ⟨w,hw,hs⟩ := choose_lengths hT v hm hlo hhi
  have hmix := interval_mix hf ht (sub_nonneg.mpr hlo) v w hm hw (add_sub_cancel _ _).symm hs
  have hle (i) : average f (v i) (w i) ≤ b := by
    have hi : initial f (v i) = b := by rcases hv i with h|h <;> rw [h] <;> assumption
    exact avg_contact hf (hm i) he hi ⟨(hw i).1,(hw i).2.trans (min_le_left _ _)⟩
  have hsum := hmix.trans (Finset.sum_le_sum (fun i _ => hle i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr (by omega))

def primitive (f : ℝ → ℝ) (s : ℝ) := ∫ x in (0:ℝ)..s, f x

lemma primitive_deriv (hf : Continuous f) (s : ℝ) : HasDerivAt (primitive f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma primitive_cont (hf : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun s => (primitive_deriv hf s).continuousAt

lemma scalar_slope (hk : 2 ≤ k) (hT : 1 ≤ (k:ℝ)*u) (hu : 2*u ∈ Ioo (0:ℝ) 1)
    (hf : Continuous f) (ht : Tested k (k*u) f) :
    ∃ a : ℝ, (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ primitive (shifted f u a) t) ∧
      ∀ t ∈ Icc 0 u, primitive (shifted f u a) t ≤ primitive (shifted f u a) (2*u-t) := by
  obtain ⟨a,b,x,y,hx,hy,ex,ey,hmin⟩ := contacts (initial_cont hf) hu
  have hg := shifted_cont hf u a
  have ht' := shifted_tested ht a
  have hmin' (t) (ht₀ : t ∈ Icc (0:ℝ) 1) : b ≤ initial (shifted f u a) t := by
    rw [initial_shifted hf]
    exact hmin t ht₀
  have hb := contact_nonneg hk hT hg ht' hx hy
    ((initial_shifted hf u a x).trans ex) ((initial_shifted hf u a y).trans ey) hmin'
  refine ⟨a,?_,?_⟩
  · intro t h
    rw [primitive, ← initial_integral]
    exact mul_nonneg h.1 (hb.trans (hmin' t h))
  · intro t h
    have hsym := symmetric_interval hk hu.2.le hg ht' h
    unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ t)
      (hg.intervalIntegrable t (2*u-t))]
    exact le_add_of_nonneg_right hsym

end SimplexCone
