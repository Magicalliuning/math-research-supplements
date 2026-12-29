import ProjectionCuts
/-!
# Simultaneously interior projections at arbitrarily late real cutoffs
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open Filter Topology
namespace Suffix303
noncomputable section

def tax (J : ℕ) (r : ℝ) := ∑ i ∈ Finset.range J, r^(i+1)

theorem small_tax (J : ℕ) : ∃ r : ℝ, 1/2 < r ∧ r < 1 ∧ tax J r < 1 := by
  have e : tax J (1/2) = 1 - (1/2:ℝ)^J := by
    induction J with
    | zero => simp [tax]
    | succ J ih =>
      unfold tax at *
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  have lt : tax J (1/2) < 1 := by rw [e];exact sub_lt_self _ (by positivity)
  have c : Continuous (tax J) := by unfold tax;fun_prop
  have a : ∀ᶠ r in 𝓝[>] (1/2:ℝ), tax J r < 1 :=
    c.continuousWithinAt.eventually (gt_mem_nhds lt)
  have b : ∀ᶠ r in 𝓝[>] (1/2:ℝ), r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  have f : ∀ᶠ r in 𝓝[>] (1/2:ℝ), 1/2 < r := self_mem_nhdsWithin
  obtain ⟨r,ar,br,cr⟩ := (f.and (b.and a)).exists
  exact ⟨r,ar,br,cr⟩

def score (r : ℝ) (s : ℕ) : ℝ := atScale s * r^s

theorem arbitrarily_high {r : ℝ} (hr : 1/2 < r) (lt : r < 1) (B : ℝ) (bp : 0 ≤ B) :
    ∃ s, B < score r s := by
  have big : 1 < 2*r := by linarith
  have pos : 0 < r := by linarith
  have dec := tendsto_pow_const_div_const_pow_of_one_lt 1 big
  obtain ⟨s,hs,small⟩ := ((eventually_ge_atTop 1).and
    (dec.eventually (gt_mem_nhds (by positivity : 0 < 1/(9*(B+1)))))).exists
  have p : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_pow] at small
  refine ⟨s,?_⟩
  by_contra! no
  have cap : (2:ℝ)^s < ((atScale s:ℝ)+1)*(2*s+7) := by exact_mod_cast capacity_scale s
  have rp : r^s ≤ 1 := pow_le_one₀ pos.le lt.le
  have lhs : ((atScale s:ℝ)+1)*r^s ≤ B+1 := by unfold score at no;rw [add_mul,one_mul];linarith
  have comp := mul_le_mul lhs (by linarith : 2*(s:ℝ)+7 ≤ 9*s) (by positivity) (by positivity)
  linarith only [small,comp,mul_lt_mul_of_pos_right cap (by positivity : 0 < r^s)]

theorem peak {r : ℝ} (hr : 1/2 < r) (lt : r < 1) (B : ℕ) :
    ∃ s > B, ∀ i ≤ s, score r i ≤ score r s := by
  have rp : 0 < r := by linarith
  obtain ⟨t,h⟩ := arbitrarily_high hr lt (atScale B) (by positivity)
  obtain ⟨s,hs,top⟩ := (Finset.range (t+1)).exists_max_image (score r)
    (by exact ⟨t,Finset.mem_range.mpr (by omega)⟩)
  have st := Finset.mem_range.mp hs
  have great := h.trans_le (top t (Finset.mem_range.mpr (by omega)))
  refine ⟨s,?_,fun i hi => top i (Finset.mem_range.mpr (by omega))⟩
  by_contra! e
  have le := atScale_mono e
  have small : score r s ≤ atScale s := by
    unfold score
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ rp.le lt.le)
  exact great.not_ge (small.trans (Nat.cast_le.mpr le))

theorem projection_density (J : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ B, ∃ s > B,
      atScale s ≤ C * (inside J (atScale s)).card := by
  obtain ⟨r,hr,lt,fee⟩ := small_tax J
  have rp : 0 < r := by linarith
  obtain ⟨C,c⟩ := exists_nat_gt (1/(1-tax J r))
  have gap : 0 < 1-tax J r := by linarith
  have cp : 0 < (C:ℝ) := lt_trans (div_pos one_pos gap) c
  refine ⟨C,by exact_mod_cast cp,?_⟩
  intro B
  obtain ⟨s,hs,top⟩ := peak hr lt (B+J)
  have per (j : ℕ) (hj : j ≤ s) :
      (atScale (s-j):ℝ) ≤ atScale s*r^j := by
    have le := top (s-j) (by omega)
    unfold score at le
    apply le_of_mul_le_mul_right _ (show 0 < r^(s-j) by positivity)
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le hj]
    exact le
  have sum : (∑ i ∈ Finset.range J, (atScale (s-(i+1)):ℝ)) ≤ atScale s * tax J r := by
    unfold tax
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => per (i+1) (by have := Finset.mem_range.mp hi;omega))
  let good := (inside J (atScale s)).card
  have cover : (atScale s:ℝ) ≤ good + ∑ i ∈ Finset.range J, (atScale (s-(i+1)):ℝ) := by
    exact_mod_cast survivor_count (by omega : J ≤ s)
  have bound : (1-tax J r)*atScale s ≤ good := by linarith
  have ceil : 1 ≤ C*(1-tax J r) := ((div_lt_iff₀ gap).mp c).le
  have ans : (atScale s:ℝ) ≤ C * (good:ℝ) := by
    calc
      _ = 1 * (atScale s:ℝ) := by ring
      _ ≤ C*(1-tax J r)*(atScale s:ℝ) := mul_le_mul_of_nonneg_right ceil (by positivity)
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left bound cp.le
  exact ⟨s,by omega,by exact_mod_cast ans⟩
end
end Suffix303
#print axioms Suffix303.projection_density
