import FixedPower
import JoinWindow

/-! A strict interval certificate for a whole range of independent-set sizes. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Tune FairStates
open scoped Classical
variable {D r k lo hi : ℕ}

def okBand (D r lo hi : ℕ) : Prop :=
  D + 2*r*(bounds D 3 4 30 lo).2 < 2*(bounds D (2^r-1) (2^r) 30 hi).1

def overBand (D r lo : ℕ) : Prop :=
  2*(bounds D (2^r-1) (2^r) 30 lo).2 < D

instance (D r lo hi : ℕ) : Decidable (okBand D r lo hi) := by unfold okBand;infer_instance
instance (D r lo : ℕ) : Decidable (overBand D r lo) := by unfold overBand;infer_instance

lemma keep_box (hD : 0<D) (r k : ℕ) :
    ((bounds D (2^r-1) (2^r) 30 k).1:ℝ)≤D*keep r^k ∧
      (D:ℝ)*keep r^k≤(bounds D (2^r-1) (2^r) 30 k).2 := by
  have hp : 2^r-1+1=2^r := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have h := bounds_sound hD (Nat.two_pow_pos r) (Nat.sub_le (2^r) 1) 30 k
  rw [Nat.cast_pow,Nat.cast_ofNat,← as_ratio hp] at h
  exact h

lemma small_box (hD : 0<D) (k : ℕ) : (D:ℝ)*(3/4)^k≤(bounds D 3 4 30 k).2 := by
  simpa only [Nat.cast_ofNat] using
    (bounds_sound hD (by decide : 0<4) (by decide : 3≤4) 30 k).2

theorem below_band (hD : 0<D) (he : okBand D r lo hi) (hl : lo≤k) (hh : k≤hi) :
    (1/2:ℝ)<keep r^k-r*(3/4)^k := by
  unfold okBand at he
  have ht := (Nat.cast_lt (α:=ℝ)).mpr he
  push_cast at ht
  have h1 := (keep_box hD r hi).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (keep_ge r) (keep_le r) hh)
      (Nat.cast_nonneg D))
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num) hl) (Nat.cast_nonneg D)).trans (small_box hD lo)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D)
  linarith only [ht,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)]

theorem above_band (hD : 0<D) (he : overBand D r lo) (hl : lo≤k) :
    keep r^k < (1/2:ℝ) := by
  unfold overBand at he
  have ht := (Nat.cast_lt (α:=ℝ)).mpr he
  push_cast at ht
  have h1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (keep_ge r) (keep_le r) hl) (Nat.cast_nonneg D)).trans
    (keep_box hD r lo).2
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D)
  linarith

theorem test2 (hr : 0<r) (hD : 0<D) (x y : ℕ)
    (h1 : okBand D r lo x) (h2 : okBand D r (x+1) y)
    (h3 : overBand D r (y+1)) (hk : lo≤k) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (full G k) := by
  intro h
  obtain ⟨hl,hu⟩ := window G ⟨0,hr⟩ k
  rw [(half _).mp h] at hl hu
  by_cases hx : k≤x
  · exact hl.not_gt (below_band hD h1 hk hx)
  by_cases hy : k≤y
  · exact hl.not_gt (below_band hD h2 (by omega) hy)
  exact hu.not_gt (above_band hD h3 (by omega))

#print axioms below_band
#print axioms above_band
#print axioms test2
end OMA.S_half_connected_spanning_subgraphs.PowerTable
