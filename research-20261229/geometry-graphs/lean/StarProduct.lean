import SpokeGain
import Mathlib.Tactic.FieldSimp

noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {G : Graph n} {u : Fin n}

def coeff (k : ℕ) : ℝ := ((2:ℝ)^k-1)/(2^(k+1)-1)

def multiplier (G : Graph n) : List (Fin n) → ℝ
  | [] => 1
  | v::L => (1 + coeff L.length * price (val G v)) * multiplier G L

def increment (G : Graph n) : List (Fin n) → ℝ
  | [] => 0
  | v::L => coeff L.length * price (val G v) + increment G L

lemma coeff_nonneg (k : ℕ) : 0 ≤ coeff k :=
  div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

lemma increment_nonneg (G : Graph n) (L : List (Fin n)) : 0 ≤ increment G L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg (mul_nonneg (coeff_nonneg _) (price_nonneg _)) ih

lemma multiplier_inc (G : Graph n) (L : List (Fin n)) :
    1 + increment G L ≤ multiplier G L := by
  induction L with
  | nil => simp [increment,multiplier]
  | cons a L ih =>
    have ha := mul_nonneg (coeff_nonneg L.length) (price_nonneg (val G a))
    have h := mul_le_mul_of_nonneg_left ih (add_nonneg (zero_le_one' ℝ) ha)
    rw [increment,multiplier]
    linarith only [h,mul_nonneg ha (increment_nonneg G L)]

lemma factor_step {k : ℕ} (hk : k ≠ 0) (r : ℝ) :
    (2^(k+1)-1) * (1+coeff k*r) = (2+price k+r)*(2^k-1) := by
  have ha : (2:ℝ)^k-1 ≠ 0 := ne_of_gt <| sub_pos.mpr (one_lt_pow₀ (by norm_num) hk)
  have hb : (2:ℝ)^(k+1)-1 ≠ 0 :=
    ne_of_gt <| sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))
  unfold coeff price
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hb,add_mul,add_mul,inv_mul_cancel₀ ha,pow_succ]
  ring

lemma first_spoke (G : Graph n) (u : Fin n) :
    (connectingCount G:ℝ) ≤ connectingCount (addVertex G {u}) := by
  rw [← success_count,star_count,sum_cells]
  apply sum_le_sum
  intro X _
  rw [empty_union]
  split
  · rename_i hc
    rw [options_live hc u,card_singleton]
    norm_num
  exact Nat.cast_nonneg _

theorem star_product_lower (G : Graph n) (L : List (Fin n)) (hd : L.Nodup) :
    (2^L.length-1)*multiplier G L*(connectingCount G:ℝ) ≤
      connectingCount (addVertex G L.toFinset) := by
  induction L with
  | nil => simp
  | cons u L ih =>
    obtain ⟨hu,hd⟩ := List.nodup_cons.mp hd
    by_cases hn : L = []
    · subst L
      simpa [multiplier,coeff,show (2:ℝ)-1=1 by norm_num] using first_spoke G u
    have hl : L.length ≠ 0 := mt List.length_eq_zero_iff.mp hn
    have hh := spoke_gain G (show u ∉ L.toFinset by simpa)
    rw [List.toFinset_card_of_nodup hd] at hh
    rw [List.length_cons,multiplier,List.toFinset_cons,← mul_assoc,
      factor_step hl, mul_assoc (2+price L.length+price (val G u)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hd)
      (add_nonneg (add_nonneg (by norm_num) (price_nonneg _)) (price_nonneg _))).trans hh

theorem star_product (h : IsHalfConnected G) (L : List (Fin n)) (hd : L.Nodup)
    (hs : IsHalfConnected (addVertex G L.toFinset)) :
    (2^L.length-1)*multiplier G L ≤ 2^L.length := by
  have hp := star_product_lower G L hd
  have he : (connectingCount (addVertex G L.toFinset):ℝ) =
      2^L.length * (connectingCount G:ℝ) := by
    unfold IsHalfConnected at hs
    rw [star_space,List.toFinset_card_of_nodup hd,← h] at hs
    have ht : connectingCount (addVertex G L.toFinset) = 2^L.length*connectingCount G := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [hs]
      ring
    exact_mod_cast ht
  rw [he] at hp
  exact le_of_mul_le_mul_right hp (connected_count_pos (half_conn h))

theorem star_increment (h : IsHalfConnected G) (L : List (Fin n)) (hd : L.Nodup)
    (hs : IsHalfConnected (addVertex G L.toFinset)) :
    (2^L.length-1)*increment G L ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_left (multiplier_inc G L)
    (show (0:ℝ) ≤ 2^L.length-1 by exact sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  linarith only [hh.trans (star_product h L hd hs)]

#print axioms star_product
#print axioms star_increment
end OMA.S_half_connected_spanning_subgraphs.CutFlower
