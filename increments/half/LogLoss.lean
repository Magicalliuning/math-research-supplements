import SquareLoss
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Finset Tune Frontier Real
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}

lemma log_quadratic {x : ℝ} (hx : 0≤x) (hx' : x<1) :
    log (1-x) ≤ -x-x^2/2 := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx])
  have hh := hs.summable.sum_le_tsum (range 2) (fun i _ => by positivity)
  rw [hs.tsum_eq] at hh
  norm_num [sum_range_succ] at hh
  linarith

lemma log_sum (hn : 3≤n) (hg : High G) (r : Fin n) :
    log (load G (rest r)) ≤ -(mass G-step (G.degree r))-squares G r/2 := by
  have he (i) (hi : i∈rest r) : step (G.degree i)<1 :=
    lt_of_le_of_lt (small_vertex hn hg hi) (by norm_num)
  have h := sum_le_sum (s:=rest r) (fun i hi =>
    log_quadratic (step_pos (G.degree i)).le (he i hi))
  have hh : ∑ i ∈ rest r,step (G.degree i)=mass G-step (G.degree r) :=
    eq_sub_of_add_eq (sum_erase_add univ (fun i => step (G.degree i)) (mem_univ r))
  rw [sum_sub_distrib,sum_neg_distrib,← Finset.sum_div,hh] at h
  change log (∏ i ∈ rest r,(1-step (G.degree i))) ≤ _
  rw [Real.log_prod (fun i hi => (sub_pos.mpr (he i hi)).ne')]
  exact h

theorem large_max (hn : 3≤n) (hg : High G) (hm : ∀ i, G.degree i ≤ G.degree r)
    (hd : 5 ≤ G.degree r) : mass G < log 2 := by
  by_cases hs : 2/3 ≤ mass G
  · let p := step (G.degree r)
    let z := 1-p+p*totalLoss G r
    have hp0 : 0<load G (rest r) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (base_product (by omega) hg r)
    have hc : 1/2 ≤ load G (rest r)*z := correction_factor hn hg r
    have hz : 0<z := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<1/2).trans_le hc) hp0.le
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hc
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,Real.log_mul hp0.ne' hz.ne'] at hl
    have hz' := Real.log_le_sub_one_of_pos hz
    unfold z p at hz'
    linarith only [hl,hz',log_sum hn hg r,strict_bill hm hd hs]
  exact lt_trans (lt_of_not_ge hs) (by linarith [Real.log_two_gt_d9])

#print axioms log_quadratic
#print axioms log_sum
#print axioms large_max
end OMA.S_half_connected_spanning_subgraphs.Isolation
