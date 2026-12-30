import JoinCuts
import FinitePowerTest

namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {D r k lo hi : ℕ}

def cutBand (D r lo hi : ℕ) : Prop :=
  D + 2*(r*(bounds D 1 2 30 lo).2 + 2^(r-1)*(bounds D 3 8 30 lo).2) <
    2*(bounds D (2^r-1) (2^r) 30 hi).1

instance (D r lo hi : ℕ) : Decidable (cutBand D r lo hi) := by unfold cutBand;infer_instance

theorem cut_band (hD : 0<D) (he : cutBand D r lo hi) (hl : lo≤k) (hh : k≤hi) :
    (1/2:ℝ)<keep r^k-(r*(1/2:ℝ)^k+2^(r-1)*(3/8:ℝ)^k) := by
  unfold cutBand at he
  have ht := (Nat.cast_lt (α:=ℝ)).mpr he
  push_cast at ht
  have h1 := (keep_box hD r hi).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (keep_ge r) (keep_le r) hh)
      (Nat.cast_nonneg D))
  have h2 : (D:ℝ)*(1/2)^k ≤ (bounds D 1 2 30 lo).2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (Nat.cast_nonneg D)) ?_
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (bounds_sound hD (by decide : 0<2) (by decide : 1≤2) 30 lo).2
  have h3 : (D:ℝ)*(3/8)^k ≤ (bounds D 3 8 30 lo).2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (Nat.cast_nonneg D)) ?_
    simpa only [Nat.cast_ofNat] using
      (bounds_sound hD (by decide : 0<8) (by decide : 3≤8) 30 lo).2
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D)
  linarith only [ht,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left h3 (show (0:ℝ)≤2^(r-1) by positivity)]

theorem test3 (hr : 0<r) (hD : 0<D) (x y z : ℕ)
    (h1 : cutBand D r lo x) (h2 : cutBand D r (x+1) y) (h3 : cutBand D r (y+1) z)
    (h4 : overBand D r (z+1)) (hk : lo≤k) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (full G k) := by
  intro h
  have hl := cut_lower G k ⟨0,hr⟩
  have hu := (window G ⟨0,hr⟩ k).2
  rw [(half _).mp h] at hl hu
  by_cases hx : k≤x
  · exact hl.not_gt (cut_band hD h1 hk hx)
  by_cases hy : k≤y
  · exact hl.not_gt (cut_band hD h2 (by omega) hy)
  by_cases hz : k≤z
  · exact hl.not_gt (cut_band hD h3 (by omega) hz)
  exact hu.not_gt (above_band hD h4 (by omega))

#print axioms cut_band
#print axioms test3
end OMA.S_half_connected_spanning_subgraphs.PowerTable
