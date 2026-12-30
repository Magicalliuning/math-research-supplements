import MixtureSize
import DegreeEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A threshold for every host with a complete bipartite spanning
subgraph. The larger side may have arbitrary internal edges. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars FairStates Tune PowerTable Real
open scoped Classical
variable {r t D lo : ℕ} {G : SimpleGraph (Fin (r+t))}

lemma reject_left (hr : 0<r) (hD : 0<D) (x y z : ℕ)
    (h1 : cutBand D r lo x) (h2 : cutBand D r (x+1) y) (h3 : cutBand D r (y+1) z)
    (h4 : overBand D r (z+1)) (ht : lo≤t) (h : 1/2≤keep r^t)
    (hd : denseSide (r:=r) (t:=t) G) : ¬IsHalfConnected G := by
  by_cases hx : t≤x
  · exact short_reject hd hr hD h1 ht hx
  by_cases hy : t≤y
  · exact short_reject hd hr hD h2 (by omega) hy
  by_cases hz : t≤z
  · exact short_reject hd hr hD h3 (by omega) hz
  exact (h.not_gt (above_band hD h4 (by omega))).elim

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

theorem cross_threshold (hr : 4≤r) (ht : r≤t)
    (hd : denseSide (r:=r) (t:=t) G) (hg : IsHalfConnected G) :
    keep r^t < 1/2 := by
  by_contra! h
  by_cases hu : 11≤r
  · have hh : 1/2 < keep r^t - r*(3/4:ℝ)^t :=
      lt_of_not_ge fun ha => no_mixed_window hu ht ⟨ha,h⟩
    exact super_half (hh.trans_le (window _ ⟨0,by omega⟩ _).1) (contains_all hd) hg
  have e : r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases h4 : t=4
    · subst t;exact corner hd hg
    exact reject_left (by decide : 0<4) (by decide : 0<2^80) 5 7 10
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (show 5≤t by omega) h hd hg
  · exact reject_left (by decide : 0<5) (by decide : 0<2^80) 7 12 21
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg
  · exact reject_left (by decide : 0<6) (by decide : 0<2^80) 10 25 44
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg
  · exact reject_left (by decide : 0<7) (by decide : 0<2^80) 14 30 88
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg
  · exact reject_left (by decide : 0<8) (by decide : 0<2^80) 16 36 177
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg
  · exact reject_left (by decide : 0<9) (by decide : 0<2^80) 18 40 354
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg
  · exact reject_left (by decide : 0<10) (by decide : 0<2^80) 20 44 709
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht h hd hg

theorem cross_integer (hr : 4≤r) (ht : r≤t) (hd : denseSide (r:=r) (t:=t) G)
    (hg : IsHalfConnected G) : 2*(2^r-1)^t < (2^r)^t := by
  have h := cross_threshold hr ht hd hg
  have hp : 2^r-1+1=2^r := Nat.sub_add_cancel (Nat.two_pow_pos _)
  rw [as_ratio hp,div_pow,div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm _ (2:ℝ)] at h
  exact_mod_cast h

lemma log_slope (hr : 1≤r) : -(log (keep r)) ≤ 1/((2:ℝ)^r-1) := by
  have h2 : (1:ℝ) < 2^r :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < keep r := Frontier.positive hr
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  refine h.trans_eq ?_
  have he : keep r=((2:ℝ)^r-1)/2^r := by
    unfold keep step
    rw [one_div_pow]
    field_simp
  rw [he,inv_div]
  field_simp [ne_of_gt (sub_pos.mpr h2)]
  ring

theorem cross_log (hr : 4≤r) (ht : r≤t) (hd : denseSide (r:=r) (t:=t) G)
    (hg : IsHalfConnected G) : ((2:ℝ)^r-1)*Real.log 2 < t := by
  have hu := cross_threshold hr ht hd hg
  have hp : 0<keep r := Frontier.positive (by omega)
  have hl := Real.log_lt_log (pow_pos hp t) hu
  rw [Real.log_pow,Real.log_div one_ne_zero (by norm_num),Real.log_one] at hl
  have hb := mul_le_mul_of_nonneg_left (log_slope (r:=r) (by omega)) (Nat.cast_nonneg t)
  have h2 : (1:ℝ)<2^r := one_lt_pow₀ (by norm_num) (by omega)
  rw [← div_eq_mul_one_div] at hb
  rw [mul_comm,← lt_div_iff₀ (sub_pos.mpr h2)]
  linarith

#print axioms cross_threshold
#print axioms cross_integer
#print axioms cross_log
end OMA.S_half_connected_spanning_subgraphs.Clone
