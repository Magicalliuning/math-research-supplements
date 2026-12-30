import YangMillsGibbs
import Mathlib.Probability.Distributions.Poisson.Basic

/-! A finite polynomial approximation to the actual periodic Wilson density. -/
namespace YangMillsWilsonTaylor
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette MeasureTheory
open scoped BigOperators
noncomputable section

def partialExp (K : ℕ) (x : ℝ) := ∑ j ∈ Finset.range K, x^j / j.factorial

private theorem series (x : ℝ) : HasSum (fun j : ℕ => x^j / j.factorial) (Real.exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

theorem tail (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2:ℝ)^K * (Real.exp x - partialExp K x) ≤ Real.exp (2*x) := by
  let a (y : ℝ) (j : ℕ) := y^j / j.factorial
  have hs (y : ℝ) := (series y).summable
  have eqn (y : ℝ) : partialExp K y + ∑' j, a y (j+K) = Real.exp y := by
    simpa only [partialExp, a, (series y).tsum_eq] using (hs y).sum_add_tsum_nat_add K
  have sh (y : ℝ) : Summable (fun j => a y (j+K)) := (summable_nat_add_iff K).2 (hs y)
  have hterm (j : ℕ) : (2:ℝ)^K * a x (j+K) ≤ a (2*x) (j+K) := by
    unfold a
    rw [mul_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)) (by positivity)) (by positivity)
  have h := ((sh x).mul_left ((2:ℝ)^K)).tsum_le_tsum hterm (sh (2*x))
  rw [tsum_mul_left] at h
  have h₀ : 0 ≤ partialExp K (2*x) := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [show Real.exp x-partialExp K x = ∑' j, a x (j+K) by linarith [eqn x]]
  exact h.trans (by linarith [eqn (2*x)])

def keep (K : ℕ) (x : ℝ) := partialExp K x / Real.exp x

theorem keep_bounds (K : ℕ) {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    0 ≤ keep K x ∧ keep K x ≤ 1 ∧ 1-keep K x ≤ Real.exp b / 2^K := by
  have hE := Real.exp_pos x
  have hK : 0 < (2:ℝ)^K := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hE.le,
    (div_le_one hE).2 (Real.sum_le_exp_of_nonneg hx K), ?_⟩
  have h := tail K hx
  rw [two_mul,Real.exp_add] at h
  unfold keep
  apply (le_div_iff₀ hK).2
  rw [show (1-partialExp K x / Real.exp x)*2^K =
      ((2:ℝ)^K*(Real.exp x-partialExp K x))/Real.exp x by field_simp]
  exact (div_le_iff₀ hE).2 (h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxb) hE.le))

variable {g : GaugeGroup} {l : ℕ+}

/-- Acceptance factor at a configuration for a cutoff on each plaquette. -/
def retention (K : ℕ) (β : ℝ) (U : Configuration g l) :=
  ∏ p : Face l, keep K (β*(2-cost U p))

theorem product_loss {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∏ i ∈ s, q i ≤ ∑ i ∈ s, (1-q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ∏ j ∈ s, q j ≤ 1 := Finset.prod_le_one (fun j _ => (hq j).1) (fun j _ => (hq j).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hq i).2) (sub_nonneg.mpr hp)]

theorem periodic_loss (K : ℕ) {β : ℝ} (hb : 0 ≤ β) (U : Configuration g l) :
    0 ≤ retention K β U ∧ retention K β U ≤ 1 ∧
    1-retention K β U ≤ Fintype.card (Face l) * (Real.exp (2*β)/2^K) := by
  let q (p : Face l) := keep K (β*(2-cost U p))
  have h (p : Face l) := unitary_trace_cost_bounds (plaquette U p.1 p.2.1.1 p.2.1.2)
  have hc (p : Face l) : 0 ≤ cost U p ∧ cost U p ≤ 2 := h p
  have hq (p : Face l) := keep_bounds K (mul_nonneg hb (sub_nonneg.mpr (hc p).2))
    (show β*(2-cost U p) ≤ 2*β by nlinarith [mul_nonneg hb (hc p).1])
  refine ⟨Finset.prod_nonneg (fun p _ => (hq p).1),
    Finset.prod_le_one (fun p _ => (hq p).1) (fun p _ => (hq p).2.1), ?_⟩
  refine (product_loss Finset.univ q (fun p => ⟨(hq p).1,(hq p).2.1⟩)).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun p _ => (hq p).2.2)

/-- Retention times the exact density is a product of finite polynomials in the traces. -/
theorem actual_weights (K : ℕ) (β : ℝ) (U : Configuration g l) :
    raw β U * retention K β U =
      ∏ p : Face l, Real.exp (-(2*β))*partialExp K (β*(2-cost U p)) := by
  have he : raw β U = ∏ p : Face l, Real.exp (-β*cost U p) := by
    unfold raw
    change Real.exp (-β*∑ p : Face l, cost U p) = _
    rw [Finset.mul_sum,Real.exp_sum]
  rw [he,retention,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold keep
  rw [div_eq_mul_inv, ← Real.exp_neg]
  calc
    _ = Real.exp (-β*cost U p + -(β*(2-cost U p))) * partialExp K (β*(2-cost U p)) := by
      rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

end
end YangMillsWilsonTaylor
