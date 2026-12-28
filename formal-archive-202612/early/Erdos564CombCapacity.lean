import Mathlib.Tactic

/-! A decreasing path chooses a subset of levels and one of two colours at
 each chosen level. The capacity counts these labelled subsets up to a bound.
 Its recurrence splits on whether the last level is used. -/
namespace Erdos564CombCapacity

def cap : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | s+1, m+1 => cap s (m+1) + 2 * cap s m

theorem weighted_bound (s m : Nat) : cap s m * 2^s ≤ 4^m * 3^s := by
  induction s generalizing m with
  | zero =>
    simp only [cap, pow_zero, mul_one]
    exact Nat.succ_le_of_lt (by positivity : 0 < (4 : Nat)^m)
  | succ s ih =>
    cases m with
    | zero => simp [cap]; gcongr; norm_num
    | succ m =>
      have h := ih (m+1)
      have g := ih m
      rw [cap, pow_succ (2 : Nat), pow_succ (3 : Nat),pow_succ (4 : Nat)]
      rw [pow_succ (4 : Nat)] at h
      nlinarith only [h,g]

/-- Capacity sufficient for every leaf of a full cube forces linear depth. -/
theorem depth_bound {s m : Nat} (hs : 0 < s) (cover : 2^s ≤ cap s m) : s < 5*m := by
  by_contra! h
  have mass : (4 : Nat)^s ≤ 4^m * 3^s := calc
    (4 : Nat)^s = 2^s * 2^s := by rw [← mul_pow]; norm_num
    _ ≤ cap s m * 2^s := Nat.mul_le_mul_right _ cover
    _ ≤ _ := weighted_bound s m
  have hh : (4^s : Nat)^5 ≤ (4^m * 3^s)^5 := by gcongr
  have hm : (4^m : Nat)^5 ≤ 4^s := by rw [← pow_mul, Nat.mul_comm]; gcongr; norm_num
  have h' : (4^5 : Nat)^s ≤ (4*3^5)^s := calc
    (4^5 : Nat)^s = (4^s)^5 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (4^m * 3^s)^5 := hh
    _ = (4^m)^5 * (3^5)^s := by rw [mul_pow, ← pow_mul (3 : Nat) s 5, Nat.mul_comm s 5, pow_mul]
    _ ≤ 4^s * (3^5)^s := Nat.mul_le_mul_right _ hm
    _ = _ := (mul_pow _ _ _).symm
  have strict : (4*3^5 : Nat)^s < (4^5)^s := by
    apply Nat.pow_lt_pow_left (by norm_num) (by omega)
  exact (not_lt_of_ge h') strict

end Erdos564CombCapacity
