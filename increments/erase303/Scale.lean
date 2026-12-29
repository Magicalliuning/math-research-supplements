import Thick
/-!
# A simultaneous scale for all terminal residue classes
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- These are decimal widths and counts of widths, never time bounds. -/
def scale (h : ℕ) := (h+2)^3 * 10^h
def horizon (h : ℕ) := scale h + (h+1)
def rate (k : ℕ) := 119*10^(k+1)*(k+1) + (2+4*tolerance k)*11200

lemma scale_log (h : ℕ) :
    h+1 ≤ Nat.log 2 (scale h) ∧ Nat.log 2 (scale h) ≤ 7*(h+2) := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ']
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by decide : 2 ≤ 10) h)
    have u := Nat.pow_le_pow_right (show 0 < h+2 by omega) (by decide : 1 ≤ 3)
    rw [pow_one] at u
    exact le_trans (by omega : 2 ≤ h+2) u
  · have le1 : h+2 ≤ 2^(h+2) := Nat.lt_two_pow_self.le
    have le2 : 10^h ≤ (2^(h+2))^4 := by
      rw [←pow_mul,mul_comm (h+2),pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) h).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have le : scale h ≤ 2^(7*(h+2)) := by
      unfold scale
      rw [mul_comm 7,pow_mul,show 7=3+4 by decide,pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left le1 _) le2
    have t := Nat.log_mono_right (b:=2) le
    rw [Nat.log_pow (by decide : 1 < 2)] at t
    exact t

lemma local_fee {h t : ℕ} (ht : t ≤ h+1) :
    fee (2^(Nat.log 2 (scale h))) t ≤ ((11200*(h+2)^2*10^h : ℕ) : ℝ) := by
  let j := Nat.log 2 (scale h)
  obtain ⟨l,u⟩ := scale_log h
  change h+1 ≤ j at l
  change j ≤ _ at u
  have lg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have a : (10:ℝ)^(t+1)/9 ≤ 10^(h+2) := by
    have v : (10:ℝ)^(t+1) ≤ 10^(h+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (0:ℝ) ≤ 10^(h+2) by positivity]
  have b : (t:ℝ)+1 ≤ h+2 := by exact_mod_cast (by omega : t+1 ≤ h+2)
  have c : 16*(j:ℝ)*Real.log 2 ≤ 16*(7*(h+2:ℝ)) := by
    have v : (j:ℝ) ≤ 7*(h+2:ℝ) := by exact_mod_cast u
    exact (mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ 16*j)).trans (by linarith)
  refine (fee_bound (j:=j) (by omega) (ht.trans l)).trans ?_
  have z := mul_le_mul a b (by positivity) (by positivity)
  refine (mul_le_mul z c (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by positivity)).trans ?_
  push_cast
  rw [pow_add]
  exact le_of_eq (by ring)

lemma all_scales {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (h : ℕ) :
    lowCount (guardWidth m) (h+1) (2^(Nat.log 2 (scale h))) ≤
      rate (guardWidth m) * (h+2)^2 * 10^h := by
  let j := Nat.log 2 (scale h)
  let k := guardWidth m
  have up : (Nat.log 2 (300*(2*2^j+3)^2)+1)*10^(k+1)*(k+1) ≤
      119*10^(k+1)*(k+1)*(h+2)^2*10^h := by
    obtain ⟨l,u⟩ := scale_log h
    change h+1 ≤ j at l
    change j ≤ _ at u
    have a : Nat.log 2 (300*(2*2^j+3)^2)+1 ≤ 119*(h+2)^2*10^h := by
      refine (log2_bound (j:=j) (by omega)).trans ?_
      have b : 17*j ≤ 119*(h+2)^2 := by nlinarith
      exact b.trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_right (10^(k+1)) a)).trans
      (le_of_eq (by ring))
  have a : ((Nat.log 2 (300*(2*2^j+3)^2)+1)*10^(k+1)*(k+1) : ℕ) ≤
      119*10^(k+1)*(k+1)*(h+2)^2*10^h := up
  let X := 119*10^(k+1)*(k+1)*(h+2)^2*10^h
  let Y := 11200*(h+2)^2*10^h
  have r := root_bound hm miss (2^j) (h+1)
  have total : (lowCount k (h+1) (2^j) : ℝ) ≤ (X:ℝ)+2*Y+4*(tolerance k:ℝ)*Y :=
    r.trans (add_le_add (add_le_add (Nat.cast_le.mpr a)
      (mul_le_mul_of_nonneg_left (local_fee (h:=h) (t:=0) (by omega)) (by norm_num)))
      (mul_le_mul_of_nonneg_left (local_fee (h:=h) (t:=h+1) le_rfl)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
  have t : lowCount k (h+1) (2^j) ≤ X+2*Y+4*tolerance k*Y := by exact_mod_cast total
  refine t.trans ?_
  change X+2*Y+4*tolerance k*Y ≤ rate k * (h+2)^2 * 10^h
  unfold X Y rate
  exact le_of_eq (by ring)

theorem root_at_scale {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    {h : ℕ} (large : 2*rate (guardWidth m) ≤ h) :
    ∃ n < scale h, (roots n (h+1)).Nonempty := by
  let k := guardWidth m
  let j := Nat.log 2 (scale h)
  have big : 2*rate k < h+2 := by change 2*rate k ≤ h at large;omega
  have upper := all_scales hm miss h
  have low : 2 * lowCount k (h+1) (2^j) < scale h := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ upper)
    change 2 * (rate k * (h+2)^2 * 10^h) < (h+2)^3 * 10^h
    have q := Nat.mul_lt_mul_of_pos_right big (show 0 < (h+2)^2 * 10^h by positivity)
    calc
      _ = 2*rate k*((h+2)^2 * 10^h) := by ring
      _ < (h+2)*((h+2)^2 * 10^h) := q
      _ = _ := by ring
  have wide : scale h < 2 * 2^j := by
    have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (scale h)
    rw [pow_succ'] at v
    exact v
  have pos : scale h ≠ 0 := by unfold scale;positivity
  have le : 2^j ≤ scale h := Nat.pow_log_le_self 2 pos
  by_contra! bad
  have all : lowCount k (h+1) (2^j) = 2^j := by
    unfold lowCount
    rw [Finset.filter_true_of_mem,Finset.card_range]
    intro n hn
    have v := bad n ((Finset.mem_range.mp hn).trans_le le)
    unfold Few
    simp [v]
  omega

end
end Suffix303
#print axioms Suffix303.root_at_scale
