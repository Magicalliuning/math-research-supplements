import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Lucas

namespace TwoPlaces
set_option exponentiation.threshold 7000

theorem exponent (s : ℕ) :
    8+2048*(658+3403*s) = 4+(82*83)*(198+1024*s) := by ring

theorem lowBits (t : ℕ) :
    3^(8+2048*t)+2 ≡ 6563 [MOD 8192] ∧
    3^(7+2048*t) ≡ 11 [MOD 16] := by
  have h : 3^2048 ≡ 1 [MOD 8192] := by decide
  have h' : 3^2048 ≡ 1 [MOD 16] := by decide
  constructor
  · rw [pow_add, pow_mul]
    have z := ((h.pow t).mul_left (3^8)).add_right 2
    rw [one_pow, mul_one] at z
    exact z
  · rw [pow_add, pow_mul]
    have z := (h'.pow t).mul_left (3^7)
    rw [one_pow, mul_one] at z
    exact z.trans (by decide)

theorem composite (l : ℕ) :
    3^(4+(82*83)*l)+2 ≡ 83 [MOD 6889] := by
  have h : 3^(82*83) ≡ 1 [MOD 6889] := by decide
  rw [pow_add, pow_mul]
  have z := ((h.pow l).mul_left (3^4)).add_right 2
  rw [one_pow, mul_one] at z
  exact z

theorem twoBits {n : ℕ} (hn : n ≡ 6563 [MOD 8192]) :
    (n.choose 2 % 2 = 1) ∧ (n.choose 256 % 2 = 1) ∧
    (n.choose 32 % 2 = 1) ∧ (n.choose 4096 % 2 = 1) := by
  have reduce (d : ℕ) (hd : d < 8192) :
      n.choose d ≡ (6563:ℕ).choose d [MOD 2] := by
    have aux (a b : ℕ) (h : a ≡ b [MOD 2^13]) :
        a.choose d ≡ b.choose d [MOD 2] := by
      have same (r x y k : ℕ) (hxy : x ≡ y [MOD 2^r]) (hk : k < 2^r) :
          x.choose k ≡ y.choose k [MOD 2] := by
        induction r generalizing x y k with
        | zero =>
          rw [pow_zero] at hk
          have : k = 0 := by omega
          simp [this, Nat.ModEq]
        | succ r ih =>
          rw [pow_succ] at hxy hk
          have hr : x%2 = y%2 := hxy.of_dvd (dvd_mul_left 2 (2^r))
          have hq : x/2 ≡ y/2 [MOD 2^r] := by
            change x % (2^r*2) = y % (2^r*2) at hxy
            rw [Nat.mul_comm] at hxy
            unfold Nat.ModEq
            rw [← Nat.mod_mul_right_div_self x 2 (2^r), ← Nat.mod_mul_right_div_self y 2 (2^r)]
            exact congrArg (fun u => u/2) hxy
          apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)).trans
          rw [hr]
          exact ((ih _ _ _ hq (by omega)).mul_left _).trans
            (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)).symm
      exact same 13 _ _ _ h hd
    exact aux n 6563 hn
  have bit (l d : ℕ) (h : d=2^l) (hl : l<13) (ha : (6563/2^l)%2=1) :
      n.choose d % 2 = 1 := by
    subst d
    have digit (r x : ℕ) :
        x.choose (2^r) ≡ (x / 2^r) [MOD 2] := by
      induction r generalizing x with
      | zero => simp [Nat.ModEq]
      | succ r ih =>
        rw [pow_succ]
        apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)).trans
        rw [Nat.mul_mod_left, Nat.choose_zero_right, one_mul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        exact ih _
    have hle : 2^l < 8192 := by
      have hll : l ≤ 12 := by omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hll) (by decide)
    exact Eq.trans ((reduce _ hle).trans (digit l 6563) : _ % 2 = _ % 2) ha
  exact ⟨bit 1 _ rfl (by decide) (by decide), bit 8 _ rfl (by decide) (by decide),
    bit 5 _ rfl (by decide) (by decide),bit 12 _ rfl (by decide) (by decide)⟩

theorem squareZero {K : Type*} [Field K] (a b : K) (h : 1+1=(0:K))
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    1 + a^2 + a^256 + b^32 + b^4096 = (1:K) := by
  have h3 : (1:K)+1+1=1 := by rw [h,zero_add]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha,hb,h3]

theorem cube {K : Type*} [Field K] (w : K) (hw : w^3=1) (hs : 1+w^2+w=0) :
    1+w^32+w^4096=0 ∧ 1+w^256+w^2=0 := by
  have a : w^32=w^2 := by rw [show 32=3*10+2 from rfl,pow_add,pow_mul,hw,one_pow,one_mul]
  have b : w^4096=w := by rw [show 4096=3*1365+1 from rfl,pow_succ,pow_mul,hw,one_pow,one_mul]
  have c : w^256=w := by rw [show 256=3*85+1 from rfl,pow_succ,pow_mul,hw,one_pow,one_mul]
  rw [a,b,c,add_right_comm (1:K) w (w^2)]
  exact ⟨hs,hs⟩

end TwoPlaces
#print axioms TwoPlaces.exponent
#print axioms TwoPlaces.lowBits
#print axioms TwoPlaces.composite
#print axioms TwoPlaces.twoBits
#print axioms TwoPlaces.squareZero
#print axioms TwoPlaces.cube
