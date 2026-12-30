import BernsteinCore
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Mathematical soundness of the pure-kernel `BernsteinCore` engine:
1. Signed integer arithmetic (`S.add`, `S.mul`, `S.toOffNatChecked`, `S.isNonPos`).
2. Positive semidefiniteness of `1×1` (`checkBlock1`), `2×2` (`checkBlock2`), and
   general `n×n` (`n ≥ 3`) matrices certified via offset-`O` shifted-Cholesky SDD
   (`checkMatNat` + `flatToUpperChecked`) and Gershgorin rounding bounds.
3. Exact tensor-product Bernstein identity for `axisNat` and `evalControlsFlat`,
   proving that `SectionOK` implies positive semidefiniteness of every block at every
   point `(v, w) = ((a + h*t)/N, (c + h*u)/N)` for `0 ≤ t ≤ 1, 0 ≤ u ≤ 1`.

Reused unchanged across `norm402`, `norm368`, and all `prefixes.py` projection tables! -/

noncomputable section
open scoped BigOperators
namespace Qutrit.BernsteinSoundness
open Qutrit.BernsteinCore

@[simp] private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] private theorem nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

/-! ### 1. Signed `S` arithmetic and checked downshift soundness -/

theorem S.toInt_add (a b : S) : (S.add a b).toInt = a.toInt + b.toInt := by
  cases a with
  | p x =>
    cases b with
    | p y => simp [S.add, S.toInt]
    | m y =>
      simp only [S.add, S.toInt, Int.negOfNat_eq]
      by_cases h : y ≤ x
      · have hb : Nat.ble y x = true := Nat.ble_eq.mpr h
        rw [if_pos hb]; simp [S.toInt]; omega
      · have hb : Nat.ble y x = false := by
          cases hb' : Nat.ble y x with
          | false => rfl
          | true => exact absurd (Nat.ble_eq.mp hb') h
        rw [if_neg (by simp [hb])]; simp [S.toInt, Int.negOfNat_eq]; omega
  | m x =>
    cases b with
    | p y =>
      simp only [S.add, S.toInt, Int.negOfNat_eq]
      by_cases h : x ≤ y
      · have hb : Nat.ble x y = true := Nat.ble_eq.mpr h
        rw [if_pos hb]; simp [S.toInt]; omega
      · have hb : Nat.ble x y = false := by
          cases hb' : Nat.ble x y with
          | false => rfl
          | true => exact absurd (Nat.ble_eq.mp hb') h
        rw [if_neg (by simp [hb])]; simp [S.toInt, Int.negOfNat_eq]; omega
    | m y => simp [S.add, S.toInt, Int.negOfNat_eq]; omega

theorem S.toInt_mul (a b : S) : (S.mul a b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> simp [S.mul, S.toInt, Int.negOfNat_eq]

theorem S.isNonPos_sound {x : S} (h : x.isNonPos = true) : x.toInt ≤ 0 := by
  cases x with
  | p a =>
    cases a with
    | zero => simp [S.toInt]
    | succ a' => simp [S.isNonPos] at h
  | m a => simp [S.toInt, Int.negOfNat_eq]

private theorem shiftRight_eq_div_two_pow (a sh : Nat) :
    Nat.shiftRight a sh = a / 2 ^ sh :=
  Nat.shiftRight_eq_div_pow a sh

private theorem shiftLeft_one_eq_two_pow (sh : Nat) :
    Nat.shiftLeft 1 sh = 2 ^ sh := by
  change 1 <<< sh = 2 ^ sh
  rw [Nat.shiftLeft_eq, one_mul]

/-- Exact floor-rounding soundness of `S.toOffNatChecked`:
if `S.toOffNatChecked sh dim isDiag x = some v`, then letting
`b = (v : ℝ) - (O : ℝ) + (if isDiag then dim else 0)`, we have
`0 ≤ (x.toInt : ℝ) / 2^sh - b ≤ 1`. -/
theorem S.toOffNatChecked_sound {sh dim : Nat} {isDiag : Bool} {x : S} {v : Nat}
    (h : S.toOffNatChecked sh dim isDiag x = some v) :
    let b : ℝ := (v : ℝ) - (O : ℝ) + (if isDiag then (dim : ℝ) else 0)
    0 ≤ (x.toInt : ℝ) / (2 ^ sh : ℝ) - b ∧ (x.toInt : ℝ) / (2 ^ sh : ℝ) - b ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 ^ sh : ℝ) := by positivity
  have h2nat : 0 < 2 ^ sh := Nat.pos_of_ne_zero (by positivity)
  cases x with
  | p a =>
    simp only [S.toOffNatChecked, shiftRight_eq_div_two_pow] at h
    have hdiv_lo : (a / 2 ^ sh : Nat) * 2 ^ sh ≤ a := Nat.div_mul_le_self a (2 ^ sh)
    have hdiv_hi : a ≤ ((a / 2 ^ sh : Nat) + 1) * 2 ^ sh := by
      rw [Nat.add_mul, one_mul]
      have h1 := Nat.div_add_mod a (2 ^ sh)
      rw [mul_comm] at h1
      have hmod := Nat.mod_lt a h2nat
      omega
    have hdiv_loR : ((a / 2 ^ sh : Nat) : ℝ) * (2 ^ sh : ℝ) ≤ (a : ℝ) := by exact_mod_cast hdiv_lo
    have hdiv_hiR : (a : ℝ) ≤ (((a / 2 ^ sh : Nat) : ℝ) + 1) * (2 ^ sh : ℝ) := by exact_mod_cast hdiv_hi
    cases isDiag with
    | false =>
      simp only [nat_add_eq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      dsimp only
      simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast, Bool.false_eq_true, ↓reduceIte,
        add_zero, Nat.cast_add, add_sub_cancel_right]
      constructor
      · rw [sub_nonneg, le_div_iff₀ h2pos]; exact hdiv_loR
      · rw [sub_le_iff_le_add, div_le_iff₀ h2pos]; linarith
    | true =>
      simp only [nat_add_eq, nat_sub_eq, ↓reduceIte] at h
      split_ifs at h with hle
      · simp only [Option.some.injEq] at h
        subst h
        have hle' : dim ≤ a / 2 ^ sh + O := Nat.ble_eq.mp hle
        have hcast : ((a / 2 ^ sh + O - dim : Nat) : ℝ) = ((a / 2 ^ sh : Nat) : ℝ) + (O : ℝ) - (dim : ℝ) := by
          have hR : ((a / 2 ^ sh + O - dim : Nat) : ℝ) + (dim : ℝ) = ((a / 2 ^ sh : Nat) : ℝ) + (O : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hle'
          linarith
        dsimp only
        simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast, ↓reduceIte]
        rw [hcast]
        have hsimp : ((a / 2 ^ sh : Nat) : ℝ) + (O : ℝ) - (dim : ℝ) - (O : ℝ) + (dim : ℝ) =
            ((a / 2 ^ sh : Nat) : ℝ) := by ring
        rw [hsimp]
        constructor
        · rw [sub_nonneg, le_div_iff₀ h2pos]; exact hdiv_loR
        · rw [sub_le_iff_le_add, div_le_iff₀ h2pos]; linarith
  | m a =>
    cases a with
    | zero =>
      simp only [S.toOffNatChecked, nat_sub_eq] at h
      cases isDiag with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [S.toInt]
      | true =>
        simp only [↓reduceIte] at h
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          have hle' : dim ≤ O := Nat.ble_eq.mp hle
          have hcast : ((O - dim : Nat) : ℝ) = (O : ℝ) - (dim : ℝ) := by
            have hR : ((O - dim : Nat) : ℝ) + (dim : ℝ) = (O : ℝ) := by exact_mod_cast Nat.sub_add_cancel hle'
            linarith
          dsimp only
          have hz : ((S.m 0).toInt : ℝ) = 0 := by simp [S.toInt]
          rw [hz, zero_div, if_pos rfl, hcast]
          constructor <;> linarith
    | succ a' =>
      let a := a' + 1
      let q := (a + (2 ^ sh - 1)) / 2 ^ sh
      have hq_hi : a ≤ q * 2 ^ sh := by
        have h1 : 2 ^ sh * q + (a + (2 ^ sh - 1)) % 2 ^ sh = a + (2 ^ sh - 1) :=
          Nat.div_add_mod (a + (2 ^ sh - 1)) (2 ^ sh)
        rw [Nat.mul_comm] at h1
        have h2 : (a + (2 ^ sh - 1)) % 2 ^ sh < 2 ^ sh := Nat.mod_lt (a + (2 ^ sh - 1)) h2nat
        omega
      have hq_lo : (q - 1) * 2 ^ sh ≤ a := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have h1 : q * 2 ^ sh ≤ a + (2 ^ sh - 1) := Nat.div_mul_le_self (a + (2 ^ sh - 1)) (2 ^ sh)
          have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)).symm
          have hmul : q * 2 ^ sh = (q - 1) * 2 ^ sh + 2 ^ sh := by
            conv_lhs => rw [hq1]
            rw [Nat.add_mul, one_mul]
          omega
      have hq_hiR : (a : ℝ) ≤ (q : ℝ) * (2 ^ sh : ℝ) := by exact_mod_cast hq_hi
      have hq_loR : ((q : ℝ) - 1) * (2 ^ sh : ℝ) ≤ (a : ℝ) := by
        by_cases hq0 : q = 0
        · simp [hq0]; linarith
        · have hcast : ((q - 1 : Nat) : ℝ) = (q : ℝ) - 1 := by
            have hR : ((q - 1 : Nat) : ℝ) + 1 = (q : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)
            linarith
          rw [← hcast]; exact_mod_cast hq_lo
      have hxR : ((S.m a).toInt : ℝ) = -(a : ℝ) := by
        simp [S.toInt, Int.negOfNat_eq]
      have hdiv1 : (a : ℝ) / (2 ^ sh : ℝ) ≤ (q : ℝ) := (div_le_iff₀ h2pos).mpr hq_hiR
      have hdiv2 : (q : ℝ) - 1 ≤ (a : ℝ) / (2 ^ sh : ℝ) := (le_div_iff₀ h2pos).mpr hq_loR
      cases isDiag with
      | false =>
        simp only [S.toOffNatChecked, S.shrFloorNeg, shiftRight_eq_div_two_pow,
          shiftLeft_one_eq_two_pow, nat_add_eq, nat_sub_eq, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          have hle' : q ≤ O := Nat.ble_eq.mp hle
          have hcast : ((O - q : Nat) : ℝ) = (O : ℝ) - (q : ℝ) := by
            have hR : ((O - q : Nat) : ℝ) + (q : ℝ) = (O : ℝ) := by exact_mod_cast Nat.sub_add_cancel hle'
            linarith
          dsimp only
          rw [if_neg Bool.false_ne_true, hcast, hxR, neg_div]
          constructor <;> linarith
      | true =>
        simp only [S.toOffNatChecked, S.shrFloorNeg, shiftRight_eq_div_two_pow,
          shiftLeft_one_eq_two_pow, nat_add_eq, nat_sub_eq, ↓reduceIte] at h
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          have hle' : q + dim ≤ O := Nat.ble_eq.mp hle
          have hcast : ((O - (q + dim) : Nat) : ℝ) = (O : ℝ) - (q : ℝ) - (dim : ℝ) := by
            have hR : ((O - (q + dim) : Nat) : ℝ) + ((q : ℝ) + (dim : ℝ)) = (O : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hle'
            linarith
          dsimp only
          rw [if_pos rfl, hcast, hxR, neg_div]
          constructor <;> linarith

/-! ### 2. `1×1` and `2×2` exact block positive-definiteness soundness -/

theorem checkBlock1_sound {a : S} (h : checkBlock1 a = true) :
    0 < (a.toInt : ℝ) := by
  cases a with
  | p v =>
    simp only [checkBlock1, Nat.ble_eq] at h
    simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact_mod_cast (show 0 < v by omega)
  | m _ => simp [checkBlock1] at h

theorem checkBlock2_sound {a b c : S} (h : checkBlock2 a b c = true) (x y : ℝ) :
    0 ≤ (a.toInt : ℝ) * x ^ 2 + 2 * (b.toInt : ℝ) * x * y + (c.toInt : ℝ) * y ^ 2 := by
  cases a with
  | m _ => simp [checkBlock2] at h
  | p av =>
    cases c with
    | m _ => simp [checkBlock2] at h
    | p cv =>
      have hdet : (0 : ℝ) < (av : ℝ) ∧ ((b.toInt : ℝ)) ^ 2 < (av : ℝ) * (cv : ℝ) := by
        cases b with
        | p bv =>
          simp only [checkBlock2, nat_add_eq, nat_mul_eq] at h
          split_ifs at h with hav
          · have hav1 : 1 ≤ av := Nat.ble_eq.mp hav
            have hlt : bv * bv + 1 ≤ av * cv := Nat.ble_eq.mp h
            refine ⟨by exact_mod_cast (show 0 < av by omega), ?_⟩
            simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast]
            exact_mod_cast (show bv ^ 2 < av * cv by rw [sq]; omega)
        | m bv =>
          simp only [checkBlock2, nat_add_eq, nat_mul_eq] at h
          split_ifs at h with hav
          · have hav1 : 1 ≤ av := Nat.ble_eq.mp hav
            have hlt : bv * bv + 1 ≤ av * cv := Nat.ble_eq.mp h
            refine ⟨by exact_mod_cast (show 0 < av by omega), ?_⟩
            simp only [S.toInt, Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, neg_sq]
            exact_mod_cast (show bv ^ 2 < av * cv by rw [sq]; omega)
      obtain ⟨hav_pos, hdet_lt⟩ := hdet
      have ha : (S.p av).toInt = (av : ℤ) := rfl
      have hc : (S.p cv).toInt = (cv : ℤ) := rfl
      rw [ha, hc]; push_cast
      have hsq : 0 ≤ ((av : ℝ) * x + (b.toInt : ℝ) * y) ^ 2 +
          ((av : ℝ) * (cv : ℝ) - (b.toInt : ℝ) ^ 2) * y ^ 2 := by
        have h1 : 0 ≤ (av : ℝ) * (cv : ℝ) - (b.toInt : ℝ) ^ 2 := by linarith
        positivity
      have hid : (av : ℝ) * ((av : ℝ) * x ^ 2 + 2 * (b.toInt : ℝ) * x * y + (cv : ℝ) * y ^ 2) =
          ((av : ℝ) * x + (b.toInt : ℝ) * y) ^ 2 +
          ((av : ℝ) * (cv : ℝ) - (b.toInt : ℝ) ^ 2) * y ^ 2 := by ring
      nlinarith only [hav_pos, hsq, hid]

/-! ### 3. Offset-`O` shifted-Cholesky SDD soundness (`checkMatNat`) -/

private theorem revAcc_eq (xs acc : List Nat) : revAcc xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAcc]
  | cons x xs ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

/-- Real dot product of offset-`O` lists `as` and `bs` up to `as.length`. -/
def offDotR : List Nat → List Nat → ℝ
  | a :: as, b :: bs => ((a : ℝ) - (O : ℝ)) * ((b : ℝ) - (O : ℝ)) + offDotR as bs
  | _, _ => 0

private theorem O2_cast : (O2 : ℝ) = (O : ℝ) * (O : ℝ) := by
  norm_num [O2, O]

private theorem S2O_cast : (S2O : ℝ) = (S2 : ℝ) * (O : ℝ) := by
  norm_num [S2O, S2, O]

private theorem absDiffOff_gen (S2b : Nat) :
    ∀ (as bs : List Nat) (dot s mO2 : Nat), as.length ≤ bs.length →
      ((absDiffOff S2b as bs dot s mO2 : Nat) : ℝ) =
        |((S2b : ℝ) + (O : ℝ) * (s : ℝ) - (dot : ℝ) - (mO2 : ℝ)) - offDotR as bs|
  | [], _, dot, s, mO2, _ => by
    simp only [absDiffOff, offDotR, sub_zero, nat_add_eq, nat_sub_eq, nat_mul_eq]
    by_cases h : dot + mO2 ≤ S2b + O * s
    · have hb : Nat.ble (dot + mO2) (S2b + O * s) = true := Nat.ble_eq.mpr h
      rw [if_pos hb]
      have hcast : ((S2b + O * s - (dot + mO2) : Nat) : ℝ) =
          (S2b : ℝ) + (O : ℝ) * (s : ℝ) - (dot : ℝ) - (mO2 : ℝ) := by
        have hR : ((S2b + O * s - (dot + mO2) : Nat) : ℝ) + ((dot : ℝ) + (mO2 : ℝ)) =
            (S2b : ℝ) + (O : ℝ) * (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel h
        linarith
      rw [hcast, abs_of_nonneg]
      have hR : (dot : ℝ) + (mO2 : ℝ) ≤ (S2b : ℝ) + (O : ℝ) * (s : ℝ) := by exact_mod_cast h
      linarith
    · have hb : Nat.ble (dot + mO2) (S2b + O * s) = false := by
        cases hb' : Nat.ble (dot + mO2) (S2b + O * s) with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hb') h
      rw [if_neg (by simp [hb])]
      have hlt : S2b + O * s ≤ dot + mO2 := by omega
      have hcast : ((dot + mO2 - (S2b + O * s) : Nat) : ℝ) =
          -((S2b : ℝ) + (O : ℝ) * (s : ℝ) - (dot : ℝ) - (mO2 : ℝ)) := by
        have hR : ((dot + mO2 - (S2b + O * s) : Nat) : ℝ) + ((S2b : ℝ) + (O : ℝ) * (s : ℝ)) =
            (dot : ℝ) + (mO2 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hlt
        linarith
      rw [hcast, abs_of_nonpos]
      have hR : (S2b : ℝ) + (O : ℝ) * (s : ℝ) ≤ (dot : ℝ) + (mO2 : ℝ) := by exact_mod_cast hlt
      linarith
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | a :: as, b :: bs, dot, s, mO2, hlen => by
    simp only [absDiffOff, offDotR, nat_add_eq, nat_mul_eq]
    rw [absDiffOff_gen S2b as bs (dot + a * b) (s + (a + b)) (mO2 + O2) (Nat.le_of_succ_le_succ hlen)]
    congr 1
    push_cast
    rw [O2_cast]
    ring

theorem absDiffOff_sound (S2b : Nat) (as bs : List Nat) (hlen : as.length ≤ bs.length) :
    ((absDiffOff S2b as bs S2O 0 0 : Nat) : ℝ) =
      |(S2b : ℝ) - (S2 : ℝ) * (O : ℝ) - offDotR as bs| := by
  rw [absDiffOff_gen S2b as bs S2O 0 0 hlen]
  congr 1
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, S2O_cast]

private theorem diagDiffOff_gen (S2b : Nat) :
    ∀ (as : List Nat) (dot s mO2 oi : Nat),
      Nat.ble (oi + 1) (diagDiffOff S2b as dot s mO2) = true →
      (oi : ℝ) + 1 ≤ ((S2b : ℝ) + (O : ℝ) * (s : ℝ) - (dot : ℝ) - (mO2 : ℝ)) - offDotR as as
  | [], dot, s, mO2, oi, h => by
    simp only [diagDiffOff, offDotR, sub_zero] at h ⊢
    have hle : oi + 1 ≤ (S2b + O * s) - (dot + mO2) := Nat.ble_eq.mp h
    have hge : dot + mO2 + oi + 1 ≤ S2b + O * s := by omega
    have hR : (dot : ℝ) + (mO2 : ℝ) + (oi : ℝ) + 1 ≤ (S2b : ℝ) + (O : ℝ) * (s : ℝ) := by
      exact_mod_cast hge
    linarith
  | a :: as, dot, s, mO2, oi, h => by
    simp only [diagDiffOff] at h
    have ih := diagDiffOff_gen S2b as (dot + a * a) (s + (a + a)) (mO2 + O2) oi h
    simp only [offDotR]
    have hstep :
        ((S2b : ℝ) + (O : ℝ) * ((s + (a + a) : Nat) : ℝ) - ((dot + a * a : Nat) : ℝ) -
          ((mO2 + O2 : Nat) : ℝ)) - offDotR as as =
        ((S2b : ℝ) + (O : ℝ) * (s : ℝ) - (dot : ℝ) - (mO2 : ℝ)) -
          (((a : ℝ) - (O : ℝ)) * ((a : ℝ) - (O : ℝ)) + offDotR as as) := by
      push_cast; rw [O2_cast]; ring
    linarith

theorem diagDiffOff_sound (S2b : Nat) (as : List Nat) (oi : Nat)
    (h : Nat.ble (oi + 1) (diagDiffOff S2b as S2O 0 0) = true) :
    (oi : ℝ) + 1 ≤ (S2b : ℝ) - (S2 : ℝ) * (O : ℝ) - offDotR as as := by
  have := diagDiffOff_gen S2b as S2O 0 0 oi h
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, S2O_cast] at this
  exact this

/-- Entrywise residual matrix `R_{ij} = S2 * (B_{ij} - O) - ∑_t (L_{it} - O)(L_{jt} - O)`
for upper-triangular offset-`O` `rowsB` and lower-triangular offset-`O` `rowsL`. -/
def matEntryB (rowsB : List (List Nat)) (i j : Nat) : ℝ :=
  if i ≤ j then ((rowsB.getD i []).getD (j - i) 0 : ℝ) - (O : ℝ)
  else ((rowsB.getD j []).getD (i - j) 0 : ℝ) - (O : ℝ)

def matEntryL (rowsL : List (List Nat)) (i t : Nat) : ℝ :=
  if t ≤ i then ((rowsL.getD i []).getD t 0 : ℝ) - (O : ℝ) else 0

def matEntryR (n : Nat) (rowsL rowsB : List (List Nat)) (i j : Nat) : ℝ :=
  (S2 : ℝ) * matEntryB rowsB i j - ∑ t ∈ Finset.range n, matEntryL rowsL i t * matEntryL rowsL j t

theorem matEntryB_symm (rowsB : List (List Nat)) (i j : Nat) :
    matEntryB rowsB i j = matEntryB rowsB j i := by
  unfold matEntryB
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := Nat.le_antisymm h1 h2; subst this; simp
    · simp [h1, h2]
  · have h2 : j ≤ i := Nat.le_of_not_ge h1
    simp [h1, h2]

theorem matEntryR_symm (n : Nat) (rowsL rowsB : List (List Nat)) (i j : Nat) :
    matEntryR n rowsL rowsB i j = matEntryR n rowsL rowsB j i := by
  unfold matEntryR
  rw [matEntryB_symm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

private theorem checkShapes_spec : ∀ (rem rowLen : Nat) (rowsL rowsB : List (List Nat)),
    checkShapes rem rowLen rowsL rowsB = true →
    rowsL.length = rem ∧ rowsB.length = rem ∧
    (∀ k, k < rem → (rowsL.getD k []).length = rowLen + k ∧ (rowsB.getD k []).length = rem - k)
  | 0, _, [], [], _ => ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | 0, _, _ :: _, _, h => by simp [checkShapes] at h
  | 0, _, [], _ :: _, h => by simp [checkShapes] at h
  | rem + 1, rowLen, rowL :: restL, rowB :: restB, h => by
    simp only [checkShapes, Bool.and_eq_true, Nat.beq_eq, nat_add_eq] at h
    split_ifs at h with hsz
    · obtain ⟨hLlen, hBlen, hrest⟩ := checkShapes_spec rem (rowLen + 1) restL restB h
      refine ⟨by simp [hLlen], by simp [hBlen], fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero, Nat.sub_zero]
        exact ⟨hsz.1, hsz.2⟩
      | succ k' =>
        simp only [List.getD, List.getElem?_cons_succ]
        have hk' : k' < rem := Nat.lt_of_succ_lt_succ hk
        obtain ⟨h1, h2⟩ := hrest k' hk'
        simp only [List.getD] at h1 h2
        exact ⟨by omega, by omega⟩
  | _ + 1, _, [], _, h => by simp [checkShapes] at h
  | _ + 1, _, _ :: _, [], h => by simp [checkShapes] at h

private theorem offDotR_eq_sum_range : ∀ (as bs : List Nat) (m : Nat),
    as.length = m → m ≤ bs.length →
    offDotR as bs = ∑ t ∈ Finset.range m, ((as.getD t 0 : ℝ) - (O : ℝ)) * ((bs.getD t 0 : ℝ) - (O : ℝ))
  | [], _, 0, _, _ => by simp [offDotR]
  | [], _, _ + 1, h, _ => by simp at h
  | _ :: _, _, 0, h, _ => by simp at h
  | _ :: _, [], _ + 1, _, h => by simp at h
  | a :: as, b :: bs, m + 1, ha, hb => by
    simp only [offDotR, Finset.sum_range_succ']
    have ha' : as.length = m := by simp at ha; omega
    have hb' : m ≤ bs.length := by simp at hb; omega
    rw [offDotR_eq_sum_range as bs m ha' hb', add_comm]
    rfl

/-- Exact relation between `offDotR (rowsL.getD i []) (rowsL.getD j [])` and the `Finset.range n`
sum of `matEntryL` for `i ≤ j < n`. -/
private theorem offDotR_rowsL_eq {n : Nat} {rowsL : List (List Nat)}
    (hL : ∀ k, k < n → (rowsL.getD k []).length = k + 1)
    {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    offDotR (rowsL.getD i []) (rowsL.getD j []) =
      ∑ t ∈ Finset.range n, matEntryL rowsL i t * matEntryL rowsL j t := by
  have hi : i < n := Nat.lt_of_le_of_lt hij hj
  rw [offDotR_eq_sum_range _ _ (i + 1) (hL i hi) (by rw [hL j hj]; omega)]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (show i + 1 ≤ n by omega))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hti : t ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htj : t ≤ j := Nat.le_trans hti hij
    simp [matEntryL, hti, htj]
  · intro t _ ht_not
    have hti : ¬ t ≤ i := by
      intro h; exact ht_not (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [matEntryL, hti]

/-- Induction helper for `scanRow`: tracks exact row off-diagonal sum and future-column updates! -/
private theorem scanRow_sound {n i : Nat} {rowsL rowsB : List (List Nat)}
    (hL : ∀ k, k < n → (rowsL.getD k []).length = k + 1)
    (hi : i < n)
    (diag : Nat) (cont : List Nat → Bool) :
    ∀ (j0 : Nat) (as : List Nat) (ls : List (List Nat)) (os : List Nat) (oi : Nat) (acc : List Nat),
      i < j0 → j0 + as.length = n →
      ls.length = as.length → os.length = as.length →
      (∀ t, t < as.length → as.getD t 0 = (rowsB.getD i []).getD (j0 - i + t) 0) →
      (∀ t, t < as.length → ls.getD t [] = rowsL.getD (j0 + t) []) →
      scanRow (rowsL.getD i []) diag cont as ls os oi acc = true →
      ∃ oi_end os_end,
        Nat.ble (oi_end + 1) diag = true ∧
        cont (revAcc acc os_end) = true ∧
        (oi_end : ℝ) = (oi : ℝ) + ∑ t ∈ Finset.range as.length, |matEntryR n rowsL rowsB i (j0 + t)| ∧
        os_end.length = as.length ∧
        ∀ t, t < as.length →
          (os_end.getD t 0 : ℝ) = (os.getD t 0 : ℝ) + |matEntryR n rowsL rowsB i (j0 + t)|
  | j0, [], [], [], oi, acc, _, _, _, _, _, _, h => by
    simp only [scanRow, nat_add_eq] at h
    split_ifs at h with hdiag
    · exact ⟨oi, [], hdiag, by simpa [revAcc_eq] using h, by simp, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | j0, aij :: as, rowLj :: ls, oj :: os, oi, acc, hj0, hlen, hls, hos, has_eq, hls_eq, h => by
    simp only [scanRow] at h
    set e := absDiffOff (S2 * aij) (rowsL.getD i []) rowLj S2O 0 0
    have hrowLj : rowLj = rowsL.getD j0 [] := by simpa using hls_eq 0 (by simp)
    have haij : aij = (rowsB.getD i []).getD (j0 - i) 0 := by simpa using has_eq 0 (by simp)
    have hj0_lt : j0 < n := by simp at hlen; omega
    have he_eq : (e : ℝ) = |matEntryR n rowsL rowsB i j0| := by
      dsimp only [e]
      rw [hrowLj, absDiffOff_sound _ _ _ (by rw [hL i hi, hL j0 hj0_lt]; omega)]
      rw [offDotR_rowsL_eq hL (Nat.le_of_lt hj0) hj0_lt]
      unfold matEntryR matEntryB
      rw [if_pos (Nat.le_of_lt hj0), ← haij]
      congr 1; push_cast; ring
    have ih := scanRow_sound hL hi diag cont (j0 + 1) as ls os (oi + e) ((oj + e) :: acc)
      (by omega) (by simp at hlen; omega) (by simp at hls; exact hls) (by simp at hos; exact hos)
      (fun t ht => by
        have := has_eq (t + 1) (by simp; exact ht)
        simpa [List.getD, show j0 - i + (t + 1) = j0 + 1 - i + t by omega] using this)
      (fun t ht => by
        have := hls_eq (t + 1) (by simp; exact ht)
        simpa [List.getD, show j0 + (t + 1) = j0 + 1 + t by omega] using this)
      h
    obtain ⟨oi_end, os_end, hdiag, hcont, hoi_eq, hos_len, hos_eq⟩ := ih
    refine ⟨oi_end, (oj + e) :: os_end, hdiag, ?_, ?_, by simp [hos_len], ?_⟩
    · simpa [revAcc_eq, List.reverse_cons, List.append_assoc] using hcont
    · rw [hoi_eq]
      simp only [List.length_cons, Finset.sum_range_succ', Nat.cast_add, he_eq, Nat.add_zero]
      have hshift : ∑ k ∈ Finset.range as.length, |matEntryR n rowsL rowsB i (j0 + (k + 1))| =
          ∑ k ∈ Finset.range as.length, |matEntryR n rowsL rowsB i (j0 + 1 + k)| :=
        Finset.sum_congr rfl fun k _ => by congr 2; omega
      rw [hshift]; ring
    · intro t ht
      cases t with
      | zero => simp [List.getD, he_eq]
      | succ t' =>
        have ht' : t' < as.length := Nat.lt_of_succ_lt_succ ht
        have := hos_eq t' ht'
        simpa [List.getD, show j0 + (t' + 1) = j0 + 1 + t' by omega] using this
  | _, _ :: _, [], _, _, _, _, _, hls, _, _, _, _ => by simp at hls
  | _, _ :: _, _ :: _, [], _, _, _, _, _, hos, _, _, _ => by simp at hos
  | _, [], _ :: _, _, _, _, _, _, hls, _, _, _, _ => by simp at hls
  | _, [], [], _ :: _, _, _, _, _, _, hos, _, _, _ => by simp at hos

private theorem checkUpperRows_sound {n : Nat} {rowsL rowsB : List (List Nat)}
    (hL : ∀ k, k < n → (rowsL.getD k []).length = k + 1)
    (hB : ∀ k, k < n → (rowsB.getD k []).length = n - k) :
    ∀ (i : Nat) (remB remL off : List (List Nat) → List (List Nat) → List Nat → Prop), True := by
  intro _ _ _ _; trivial

private theorem checkUpperRows_sdd {n : Nat} {rowsL rowsB : List (List Nat)}
    (hL : ∀ k, k < n → (rowsL.getD k []).length = k + 1)
    (hB : ∀ k, k < n → (rowsB.getD k []).length = n - k) :
    ∀ (i : Nat) (remB remL : List (List Nat)) (off : List Nat),
      i + remB.length = n →
      remL.length = remB.length →
      off.length = remB.length →
      (∀ t, t < remB.length → remB.getD t [] = rowsB.getD (i + t) []) →
      (∀ t, t < remL.length → remL.getD t [] = rowsL.getD (i + t) []) →
      (∀ t, t < off.length → (off.getD t 0 : ℝ) = ∑ r ∈ Finset.range i, |matEntryR n rowsL rowsB r (i + t)|) →
      checkUpperRows remB remL off = true →
      ∀ k, i ≤ k → k < n →
        ∑ j ∈ (Finset.range n).erase k, |matEntryR n rowsL rowsB k j| + 1 ≤ matEntryR n rowsL rowsB k k
  | i, [], [], [], hlen, _, _, _, _, _, _, k, hik, hkn => by simp at hlen; omega
  | i, rowBi :: restB, rowLi :: restL, oi :: offTail, hlen, hLlen, hoffLen, hBeq, hLeq, hoffEq, h, k, hik, hkn => by
    have hi : i < n := by simp at hlen; omega
    have hrowBi_eq : rowBi = rowsB.getD i [] := by simpa using hBeq 0 (by simp)
    have hrowLi_eq : rowLi = rowsL.getD i [] := by simpa using hLeq 0 (by simp)
    have hrowBi_len : rowBi.length = n - i := by rw [hrowBi_eq]; exact hB i hi
    cases rowBi with
    | nil => simp at hrowBi_len; omega
    | cons aii aTail =>
      simp only [checkUpperRows] at h
      have haTail_len : aTail.length = restB.length := by
        simp only [List.length_cons] at hrowBi_len hlen; omega
      have hrestL_len : restL.length = aTail.length := by
        simp only [List.length_cons] at hLlen; omega
      have hoffTail_len : offTail.length = aTail.length := by
        simp only [List.length_cons] at hoffLen; omega
      have hscan := scanRow_sound hL hi (diagDiffOff (S2 * aii) (rowsL.getD i []) S2O 0 0)
        (checkUpperRows restB restL) (i + 1) aTail restL offTail oi []
        (Nat.lt_succ_self i) (by simp only [List.length_cons] at hlen; omega)
        hrestL_len hoffTail_len
        (fun t ht => by
          have : (aii :: aTail).getD (t + 1) 0 = aTail.getD t 0 := rfl
          rw [← this, hrowBi_eq]
          congr 1; omega)
        (fun t ht => by
          have := hLeq (t + 1) (by simp; omega)
          simpa [List.getD, show i + (t + 1) = i + 1 + t by omega] using this)
        (by simpa [hrowLi_eq] using h)
      obtain ⟨oi_end, os_end, hdiag, hcont, hoi_end_eq, hos_end_len, hos_end_eq⟩ := hscan
      simp only [revAcc] at hcont
      by_cases hki : k = i
      · subst k
        have hdiagR := diagDiffOff_sound (S2 * aii) (rowsL.getD i []) oi_end hdiag
        rw [offDotR_rowsL_eq hL le_rfl hi] at hdiagR
        have haii_eq : aii = (rowsB.getD i []).getD 0 0 := by
          rw [← hrowBi_eq]; rfl
        have hRii : matEntryR n rowsL rowsB i i =
            (S2 * aii : Nat) - (S2 : ℝ) * (O : ℝ) -
              ∑ t ∈ Finset.range n, matEntryL rowsL i t * matEntryL rowsL i t := by
          unfold matEntryR matEntryB
          rw [if_pos le_rfl, Nat.sub_self, ← haii_eq]
          push_cast; ring
        have hoi_prev : (oi : ℝ) = ∑ r ∈ Finset.range i, |matEntryR n rowsL rowsB r i| := by
          simpa [List.getD] using hoffEq 0 (by simp)
        -- Combine `< i` (from `oi`) and `> i` (from `aTail`) into `(Finset.range n).erase i`!
        have hsum_split : ∑ j ∈ (Finset.range n).erase i, |matEntryR n rowsL rowsB i j| =
            (∑ r ∈ Finset.range i, |matEntryR n rowsL rowsB r i|) +
            (∑ t ∈ Finset.range aTail.length, |matEntryR n rowsL rowsB i (i + 1 + t)|) := by
          have hdisj : Disjoint (Finset.range i)
              ((Finset.range aTail.length).map ⟨fun t => i + 1 + t, fun a b h => by dsimp only at h; omega⟩) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_range] at hx1
            rw [Finset.mem_map] at hx2
            rcases hx2 with ⟨t, _, rfl⟩
            change i + 1 + t < i at hx1
            omega
          have hunion : (Finset.range n).erase i =
              Finset.range i ∪ (Finset.range aTail.length).map ⟨fun t => i + 1 + t, fun a b h => by dsimp only at h; omega⟩ := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_map]
            constructor
            · rintro ⟨hne, hxn⟩
              by_cases hxi : x < i
              · exact Or.inl hxi
              · right; refine ⟨x - (i + 1), by simp only [List.length_cons] at hlen; omega, by change i + 1 + (x - (i + 1)) = x; omega⟩
            · rintro (hxi | ⟨t, ht, rfl⟩)
              · exact ⟨by omega, by omega⟩
              · change i + 1 + t ≠ i ∧ i + 1 + t < n
                exact ⟨by omega, by simp only [List.length_cons] at hlen; omega⟩
          rw [hunion, Finset.sum_union hdisj, Finset.sum_map]
          congr 1
          exact Finset.sum_congr rfl fun r _ => by rw [matEntryR_symm]
        rw [hRii, hsum_split]
        linarith only [hdiagR, hoi_end_eq, hoi_prev]
      · exact checkUpperRows_sdd hL hB (i + 1) restB restL os_end
          (by simp only [List.length_cons] at hlen; omega)
          (by simp only [List.length_cons] at hLlen; omega)
          (by omega)
          (fun t ht => by
            have := hBeq (t + 1) (by simp; exact ht)
            simpa [List.getD, show i + (t + 1) = i + 1 + t by omega] using this)
          (fun t ht => by
            have := hLeq (t + 1) (by simp; exact ht)
            simpa [List.getD, show i + (t + 1) = i + 1 + t by omega] using this)
          (fun t ht => by
            have ht' : t < aTail.length := by omega
            rw [hos_end_eq t ht', Finset.sum_range_succ]
            have hprev := hoffEq (t + 1) (by simp; omega)
            simpa [List.getD, show i + (t + 1) = i + 1 + t by omega] using hprev)
          hcont k (by omega) hkn
  | _, _ :: _, [], _, _, hLlen, _, _, _, _, _, _, _, _ => by simp at hLlen
  | _, _ :: _, _ :: _, [], _, _, hoffLen, _, _, _, _, _, _, _ => by simp at hoffLen
  | _, [], _ :: _, _, _, hLlen, _, _, _, _, _, _, _, _ => by simp at hLlen
  | _, [], [], _ :: _, _, _, hoffLen, _, _, _, _, _, _, _ => by simp at hoffLen

private theorem zeros_length (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [zeros, ih]

private theorem zeros_getD (n t : Nat) : (zeros n).getD t 0 = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    cases t with
    | zero => rfl
    | succ t' => simpa [zeros, List.getD] using ih t'

/-- Core PSD theorem for `checkMatNat`:
if `checkMatNat n rowsL rowsB = true`, then the offset-`O` symmetric matrix `matEntryB rowsB`
is positive semidefinite on `ℝ^n`! -/
theorem checkMatNat_psd {n : Nat} {rowsL rowsB : List (List Nat)}
    (h : checkMatNat n rowsL rowsB = true) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntryB rowsB i.val j.val * x i * x j := by
  unfold checkMatNat at h
  split_ifs at h with hsh
  · obtain ⟨hLlen, hBlen, hshapes⟩ := checkShapes_spec n 1 rowsL rowsB hsh
    have hL : ∀ k, k < n → (rowsL.getD k []).length = k + 1 := fun k hk => by
      have := (hshapes k hk).1; omega
    have hB : ∀ k, k < n → (rowsB.getD k []).length = n - k := fun k hk => by
      have := (hshapes k hk).2; omega
    have hsdd := checkUpperRows_sdd hL hB 0 rowsB rowsL (zeros n)
      (by omega) (by omega) (by rw [zeros_length, hBlen])
      (fun t _ => by simp) (fun t _ => by simp)
      (fun t _ => by rw [zeros_getD]; simp) h
    -- 1. `x^T R x ≥ 0` by strict diagonal dominance + AM-GM!
    have hR_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntryR n rowsL rowsB i.val j.val * x i * x j := by
      -- For each off-diagonal `(i, j)`, `R_{ij} x_i x_j ≥ -|R_{ij}| (x_i^2 + x_j^2) / 2`!
      have hterm (i j : Fin n) (hij : i ≠ j) :
          -|matEntryR n rowsL rowsB i.val j.val| * (x i ^ 2 + x j ^ 2) / 2 ≤
            matEntryR n rowsL rowsB i.val j.val * x i * x j := by
        have h1 : |matEntryR n rowsL rowsB i.val j.val * x i * x j| ≤
            |matEntryR n rowsL rowsB i.val j.val| * ((x i ^ 2 + x j ^ 2) / 2) := by
          rw [abs_mul, abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := sq_nonneg (|x i| - |x j|)
          rw [sub_sq, sq_abs, sq_abs] at this
          linarith
        have h2 := neg_abs_le (matEntryR n rowsL rowsB i.val j.val * x i * x j)
        linarith
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, matEntryR n rowsL rowsB i.val j.val * x i * x j =
          (∑ i : Fin n, matEntryR n rowsL rowsB i.val i.val * x i ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then matEntryR n rowsL rowsB i.val j.val * x i * x j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · ring
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [ne_comm]
      have hoff_ge :
          -(∑ i : Fin n, (∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) * x i ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then matEntryR n rowsL rowsB i.val j.val * x i * x j else 0 := by
        have hsum_ineq :
            ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j then -|matEntryR n rowsL rowsB i.val j.val| * (x i ^ 2 + x j ^ 2) / 2 else 0) ≤
            ∑ i : Fin n, ∑ j : Fin n,
              if i ≠ j then matEntryR n rowsL rowsB i.val j.val * x i * x j else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs with hij
            · exact hterm i j hij
            · exact le_rfl
        have hlhs_eq :
            ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j then -|matEntryR n rowsL rowsB i.val j.val| * (x i ^ 2 + x j ^ 2) / 2 else 0) =
            -(∑ i : Fin n, (∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) * x i ^ 2) := by
          have h1 : ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j then -|matEntryR n rowsL rowsB i.val j.val| * (x i ^ 2 + x j ^ 2) / 2 else 0) =
              -(∑ i : Fin n, ∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| * x i ^ 2 / 2 else 0) -
              (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| * x j ^ 2 / 2 else 0) := by
            rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          have h2 : ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| * x j ^ 2 / 2 else 0) =
              ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| * x i ^ 2 / 2 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · simp [hij]
            · rw [if_pos (Ne.symm hij), if_pos hij, matEntryR_symm]
          rw [h1, h2]
          have h3 : ∑ i : Fin n, (∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) * x i ^ 2 =
              2 * ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| * x i ^ 2 / 2 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          linarith
        linarith
      have hdiag_ge :
          ∑ i : Fin n, (∑ j : Fin n, if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) * x i ^ 2 ≤
          ∑ i : Fin n, matEntryR n rowsL rowsB i.val i.val * x i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hdom := hsdd i.val (Nat.zero_le _) i.isLt
        have hsum_eq : ∑ j : Fin n, (if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) =
            ∑ j ∈ (Finset.range n).erase i.val, |matEntryR n rowsL rowsB i.val j| := by
          have h1 : ∑ j : Fin n, (if i ≠ j then |matEntryR n rowsL rowsB i.val j.val| else 0) =
              ∑ j : Fin n, (if i.val ≠ j.val then |matEntryR n rowsL rowsB i.val j.val| else 0) :=
            Finset.sum_congr rfl fun j _ => by simp [Fin.ext_iff]
          rw [h1, Fin.sum_univ_eq_sum_range (fun j => if i.val ≠ j then |matEntryR n rowsL rowsB i.val j| else 0)]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [ne_comm, and_comm]
        linarith
      linarith
    -- 2. `x^T (L L^T) x = ∑_t (∑_i L_{it} x_i)^2 ≥ 0`!
    have hLL_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (∑ t ∈ Finset.range n, matEntryL rowsL i.val t * matEntryL rowsL j.val t) * x i * x j := by
      have hid : ∑ i : Fin n, ∑ j : Fin n,
          (∑ t ∈ Finset.range n, matEntryL rowsL i.val t * matEntryL rowsL j.val t) * x i * x j =
          ∑ t ∈ Finset.range n, (∑ i : Fin n, matEntryL rowsL i.val t * x i) ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hid]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- 3. `S2 * (x^T B x) = x^T R x + x^T (L L^T) x ≥ 0`!
    have hS2_pos : (0 : ℝ) < (S2 : ℝ) := by norm_num [S2]
    have hcomb : (S2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, matEntryB rowsB i.val j.val * x i * x j) =
        (∑ i : Fin n, ∑ j : Fin n, matEntryR n rowsL rowsB i.val j.val * x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n,
          (∑ t ∈ Finset.range n, matEntryL rowsL i.val t * matEntryL rowsL j.val t) * x i * x j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold matEntryR; ring
    nlinarith only [hS2_pos, hR_nn, hLL_nn, hcomb]

/-! ### 4. Downshift + Gershgorin rounding soundness (`flatToUpperChecked` & `BlocksPD`) -/

/-- Exact index of upper-triangular entry `(i, j)` (`i ≤ j < d`) in row-major flat storage. -/
def upperIdx (d i j : Nat) : Nat :=
  i * d - i * (i - 1) / 2 + (j - i)

/-- Extract a flat `List ℝ` (row-major upper triangle of `d × d`) into a symmetric real matrix. -/
def flatToSymMat (d : Nat) (xs : List ℝ) (i j : Nat) : ℝ :=
  if i ≤ j then xs.getD (upperIdx d i j) 0
  else xs.getD (upperIdx d j i) 0

theorem flatToSymMat_symm (d : Nat) (xs : List ℝ) (i j : Nat) :
    flatToSymMat d xs i j = flatToSymMat d xs j i := by
  unfold flatToSymMat
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := Nat.le_antisymm h1 h2; subst this; simp
    · simp [h1, h2]
  · have h2 : j ≤ i := Nat.le_of_not_ge h1
    simp [h1, h2]

private theorem takeRow_spec (sh dim : Nat) :
    ∀ (k : Nat) (isDiag : Bool) (xs : List S) (r : List Nat) (tail : List S),
      flatToUpperChecked.takeRow sh dim k isDiag xs = some (r, tail) →
      r.length = k ∧ xs.length = k + tail.length ∧
      (∀ t, t < k → ∃ x, xs[t]? = some x ∧
        S.toOffNatChecked sh dim (isDiag && decide (t = 0)) x = some (r.getD t 0)) ∧
      (∀ t, tail[t]? = xs[k + t]?)
  | 0, _, xs, r, tail, h => by
    simp only [flatToUpperChecked.takeRow, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ => by simp⟩
  | k + 1, isDiag, [], _, _, h => by simp [flatToUpperChecked.takeRow] at h
  | k + 1, isDiag, x :: xs, r, tail, h => by
    simp only [flatToUpperChecked.takeRow] at h
    cases hv : S.toOffNatChecked sh dim isDiag x with
    | none => rw [hv] at h; simp at h
    | some v =>
      cases ht : flatToUpperChecked.takeRow sh dim k false xs with
      | none => rw [hv, ht] at h; simp at h
      | some pr =>
        rcases pr with ⟨r', tail'⟩
        rw [hv, ht] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hr_len, hxs_len, hmem, htail⟩ := takeRow_spec sh dim k false xs r' tail' ht
        refine ⟨by simp [hr_len], by simp [hxs_len]; omega, ?_, ?_⟩
        · intro t htk
          cases t with
          | zero => exact ⟨x, rfl, by simpa [List.getD] using hv⟩
          | succ t' =>
            obtain ⟨y, hy, hyok⟩ := hmem t' (Nat.lt_of_succ_lt_succ htk)
            exact ⟨y, hy, by simpa [List.getD] using hyok⟩
        · intro t
          simpa [Nat.succ_add] using htail t

private theorem flatToUpperChecked_spec (sh dim : Nat) :
    ∀ (rem : Nat) (xs : List S) (B : List (List Nat)) (rest : List S),
      flatToUpperChecked sh dim rem xs = some (B, rest) →
      B.length = rem ∧ xs.length = rem * (rem + 1) / 2 + rest.length ∧
      (∀ i j, i ≤ j → j < rem →
        ∃ x, xs[upperIdx rem i j]? = some x ∧
          S.toOffNatChecked sh dim (decide (i = j)) x = some ((B.getD i []).getD (j - i) 0)) ∧
      (∀ t, rest[t]? = xs[rem * (rem + 1) / 2 + t]?)
  | 0, xs, B, rest, h => by
    simp only [flatToUpperChecked, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => by simp⟩
  | rem + 1, xs, B, rest, h => by
    simp only [flatToUpperChecked] at h
    cases htr : flatToUpperChecked.takeRow sh dim (rem + 1) true xs with
    | none => rw [htr] at h; simp at h
    | some pr1 =>
      rcases pr1 with ⟨r, tail⟩
      rw [htr] at h
      dsimp only at h
      cases hrec : flatToUpperChecked sh dim rem tail with
      | none => rw [hrec] at h; simp at h
      | some pr2 =>
        rcases pr2 with ⟨rs, fin⟩
        rw [hrec] at h
        dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨_, hxs_len, hrow, htail⟩ := takeRow_spec sh dim (rem + 1) true xs r tail htr
        obtain ⟨hrs_len, htail_len, hrest, hfin⟩ := flatToUpperChecked_spec sh dim rem tail rs fin hrec
        have htri : (rem + 1) * (rem + 1 + 1) / 2 = (rem + 1) + rem * (rem + 1) / 2 := by
          have : (rem + 1) * (rem + 1 + 1) = 2 * (rem + 1) + rem * (rem + 1) := by ring
          rw [this, Nat.mul_add_div (by omega)]
        refine ⟨by simp [hrs_len], by omega, ?_, ?_⟩
        · intro i j hij hj
          cases i with
          | zero =>
            obtain ⟨x, hx, hxok⟩ := hrow j hj
            refine ⟨x, ?_, ?_⟩
            · simpa [upperIdx] using hx
            · simpa [List.getD, eq_comm] using hxok
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              obtain ⟨x, hx, hxok⟩ := hrest i' j' (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)
              have hidx : (rem + 1) + upperIdx rem i' j' = upperIdx (rem + 1) (i' + 1) (j' + 1) := by
                unfold upperIdx
                have h1 : i' * (i' + 1) / 2 = i' + i' * (i' - 1) / 2 := by
                  cases i' with
                  | zero => simp
                  | succ m =>
                    have : (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m := by ring
                    rw [this, Nat.mul_add_div (by omega)]; simp
                have h2 : i' * (i' - 1) / 2 ≤ i' * rem := by
                  have : i' * (i' - 1) ≤ 2 * (i' * rem) := by
                    have : i' - 1 ≤ rem := by omega
                    nlinarith
                  omega
                have h3 : (i' + 1) * i' / 2 ≤ (i' + 1) * (rem + 1) := by
                  have : (i' + 1) * i' ≤ 2 * ((i' + 1) * (rem + 1)) := by
                    have : i' ≤ rem := by omega
                    nlinarith
                  omega
                have hcomm : (i' + 1) * i' = i' * (i' + 1) := Nat.mul_comm _ _
                have hsub : (i' + 1) - 1 = i' := Nat.add_sub_cancel i' 1
                rw [hsub, hcomm, h1]
                have hm : (i' + 1) * (rem + 1) = (rem + 1) + i' * rem + i' := by ring
                omega
              refine ⟨x, ?_, ?_⟩
              · rw [← hidx, ← htail]; exact hx
              · simpa [List.getD, Nat.succ_sub_succ] using hxok
        · intro t
          rw [hfin t, htail, ← Nat.add_assoc, ← htri]

/-- Downshift + Gershgorin rounding + `checkMatNat` gives PSD of the ORIGINAL unshifted
symmetric matrix `flatToSymMat d (flat.map (fun s => (s.toInt : ℝ)))`! -/
theorem flatToUpperChecked_psd {sh d : Nat} {flat rest : List S} {B L : List (List Nat)}
    (hfl : flatToUpperChecked sh d d flat = some (B, rest))
    (hpd : checkMatNat d L B = true) (x : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d,
      flatToSymMat d (flat.map fun s => (s.toInt : ℝ)) i.val j.val * x i * x j := by
  obtain ⟨_, _, hspec, _⟩ := flatToUpperChecked_spec sh d d flat B rest hfl
  set A := fun i j => flatToSymMat d (flat.map fun s => (s.toInt : ℝ)) i j
  have h2pos : (0 : ℝ) < (2 ^ sh : ℝ) := by positivity
  -- Define rounding residual `E i j = A i j / 2^sh - (B i j + d * δ_{ij}) ∈ [0, 1]`!
  let E : Nat → Nat → ℝ := fun i j =>
    A i j / (2 ^ sh : ℝ) - (matEntryB B i j + if i = j then (d : ℝ) else 0)
  have hE_bounds (i j : Fin d) : 0 ≤ E i.val j.val ∧ E i.val j.val ≤ 1 := by
    by_cases hij : i.val ≤ j.val
    · obtain ⟨s, hs, hsok⟩ := hspec i.val j.val hij j.isLt
      have hsnd := S.toOffNatChecked_sound hsok
      have hA_eq : A i.val j.val = (s.toInt : ℝ) := by
        simp only [A, flatToSymMat, if_pos hij, List.getD, List.getElem?_map, hs, Option.map_some,
          Option.getD_some]
      have hB_eq : matEntryB B i.val j.val = ((B.getD i.val []).getD (j.val - i.val) 0 : ℝ) - (O : ℝ) := by
        simp [matEntryB, hij]
      dsimp only [E]
      rw [hA_eq, hB_eq]
      by_cases heq : i.val = j.val
      · simp only [heq, ↓reduceIte, decide_true] at hsnd ⊢; exact hsnd
      · simp only [heq, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero] at hsnd ⊢; exact hsnd
    · have hji : j.val ≤ i.val := Nat.le_of_not_ge hij
      obtain ⟨s, hs, hsok⟩ := hspec j.val i.val hji i.isLt
      have hsnd := S.toOffNatChecked_sound hsok
      have hA_eq : A i.val j.val = (s.toInt : ℝ) := by
        simp only [A, flatToSymMat, if_neg hij, List.getD, List.getElem?_map, hs, Option.map_some,
          Option.getD_some]
      have hB_eq : matEntryB B i.val j.val = ((B.getD j.val []).getD (i.val - j.val) 0 : ℝ) - (O : ℝ) := by
        simp [matEntryB, hij]
      have hne : i.val ≠ j.val := by omega
      have hne' : j.val ≠ i.val := Ne.symm hne
      dsimp only [E]
      rw [hA_eq, hB_eq]
      simp only [hne, hne', ↓reduceIte, decide_false, Bool.false_eq_true, add_zero] at hsnd ⊢
      exact hsnd
  -- Gershgorin: `x^T (d I + E) x ≥ ∑_i (d - (d - 1)) x_i^2 = ∑_i x_i^2 ≥ 0`!
  have hGersh : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
      ((if i.val = j.val then (d : ℝ) else 0) + E i.val j.val) * x i * x j := by
    have h1 : ∑ i : Fin d, ∑ j : Fin d,
        ((if i.val = j.val then (d : ℝ) else 0) + E i.val j.val) * x i * x j =
        (∑ i : Fin d, ((d : ℝ) + E i.val i.val) * x i ^ 2) +
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then E i.val j.val * x i * x j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp; ring
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr (by ext j; simp [ne_comm]) fun j hj => ?_
        have hne : i.val ≠ j.val := fun h => (Finset.mem_filter.mp hj).2 (Fin.ext h)
        simp [hne]
    have hoff : -(∑ i : Fin d, ((d : ℝ) - 1) * x i ^ 2) ≤
        ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then E i.val j.val * x i * x j else 0 := by
      have hterm (i j : Fin d) (hij : i ≠ j) :
          -(x i ^ 2 + x j ^ 2) / 2 ≤ E i.val j.val * x i * x j := by
        have ⟨h0, h1⟩ := hE_bounds i j
        have habs : |E i.val j.val| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
        have hcs : |E i.val j.val * x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          rw [abs_mul, abs_mul, mul_assoc]
          calc |E i.val j.val| * (|x i| * |x j|)
              ≤ 1 * ((x i ^ 2 + x j ^ 2) / 2) := by
                refine mul_le_mul habs ?_ (by positivity) (by norm_num)
                have := sq_nonneg (|x i| - |x j|)
                rw [sub_sq, sq_abs, sq_abs] at this; linarith
            _ = (x i ^ 2 + x j ^ 2) / 2 := one_mul _
        linarith [neg_abs_le (E i.val j.val * x i * x j)]
      have hsum_le : ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then -(x i ^ 2 + x j ^ 2) / 2 else 0) ≤
          ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then E i.val j.val * x i * x j else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · exact hterm i j hij
          · exact le_rfl
      have hlhs : ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then -(x i ^ 2 + x j ^ 2) / 2 else 0) =
          -(∑ i : Fin d, ((d : ℝ) - 1) * x i ^ 2) := by
        have hsplit : ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then -(x i ^ 2 + x j ^ 2) / 2 else 0) =
            -(∑ i : Fin d, ∑ j : Fin d, if i ≠ j then x i ^ 2 / 2 else 0) -
            (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then x j ^ 2 / 2 else 0) := by
          rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have hswap : ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then x j ^ 2 / 2 else 0) =
            ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then x i ^ 2 / 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            by_cases hij : i = j <;> simp [hij, Ne.symm]
        have hcnt (i : Fin d) : ∑ j : Fin d, (if i ≠ j then x i ^ 2 / 2 else 0) =
            ((d : ℝ) - 1) * (x i ^ 2 / 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun j : Fin d => i ≠ j)).card = d - 1 := by
            have : Finset.univ.filter (fun j : Fin d => i ≠ j) = Finset.univ.erase i := by
              ext j; simp [ne_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [hcard]
          have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 i)
          have : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by
            have hR : ((d - 1 : Nat) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd1
            linarith
          rw [this]
        rw [hsplit, hswap]
        simp_rw [hcnt]
        have h2 : ∀ a : ℝ, -a - a = -(a + a) := fun _ => by ring
        rw [h2, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hdiag : ∑ i : Fin d, ((d : ℝ) - 1) * x i ^ 2 ≤
        ∑ i : Fin d, ((d : ℝ) + E i.val i.val) * x i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [(hE_bounds i i).1]) (sq_nonneg _)
    linarith
  have hB_nn := checkMatNat_psd hpd x
  have htotal : (∑ i : Fin d, ∑ j : Fin d, A i.val j.val * x i * x j) / (2 ^ sh : ℝ) =
      (∑ i : Fin d, ∑ j : Fin d, matEntryB B i.val j.val * x i * x j) +
      (∑ i : Fin d, ∑ j : Fin d,
        ((if i.val = j.val then (d : ℝ) else 0) + E i.val j.val) * x i * x j) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [E]; ring
  have hdiv_nn : 0 ≤ (∑ i : Fin d, ∑ j : Fin d, A i.val j.val * x i * x j) / (2 ^ sh : ℝ) := by
    linarith
  have hmul := mul_nonneg hdiv_nn h2pos.le
  rwa [div_mul_cancel₀ _ h2pos.ne'] at hmul

private theorem upperIdx_lt : ∀ (d a b : Nat), a ≤ b → b < d → upperIdx d a b < d * (d + 1) / 2
  | 0, _, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | d + 1, 0, b, _, hb => by
    simp only [upperIdx, Nat.zero_mul, Nat.sub_zero]
    have htri : (d + 1) * (d + 1 + 1) / 2 = (d + 1) + d * (d + 1) / 2 := by
      have : (d + 1) * (d + 1 + 1) = 2 * (d + 1) + d * (d + 1) := by ring
      rw [this, Nat.mul_add_div (by omega)]
    omega
  | d + 1, a + 1, 0, hab, _ => by omega
  | d + 1, a + 1, b + 1, hab, hb => by
    have ih := upperIdx_lt d a b (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hb)
    have htri : (d + 1) * (d + 1 + 1) / 2 = (d + 1) + d * (d + 1) / 2 := by
      have : (d + 1) * (d + 1 + 1) = 2 * (d + 1) + d * (d + 1) := by ring
      rw [this, Nat.mul_add_div (by omega)]
    have hidx : (d + 1) + upperIdx d a b = upperIdx (d + 1) (a + 1) (b + 1) := by
      unfold upperIdx
      have h1 : a * (a + 1) / 2 = a + a * (a - 1) / 2 := by
        cases a with
        | zero => simp
        | succ m =>
          have : (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m := by ring
          rw [this, Nat.mul_add_div (by omega)]; simp
      have h2 : a * (a - 1) / 2 ≤ a * d := by
        have hle : a - 1 ≤ d := by omega
        have : a * (a - 1) ≤ 2 * (a * d) := by nlinarith
        omega
      have h3 : (a + 1) * a / 2 ≤ (a + 1) * (d + 1) := by
        have hle : a ≤ d := by omega
        have : (a + 1) * a ≤ 2 * ((a + 1) * (d + 1)) := by nlinarith
        omega
      have hcomm : (a + 1) * a = a * (a + 1) := Nat.mul_comm _ _
      have hsub : (a + 1) - 1 = a := Nat.add_sub_cancel a 1
      rw [hsub, hcomm, h1]
      have hm : (a + 1) * (d + 1) = (d + 1) + a * d + a := by ring
      omega
    omega

private theorem list_drop_zipWith {α β γ : Type} (f : α → β → γ) :
    ∀ (k : Nat) (xs : List α) (ys : List β),
      (List.zipWith f xs ys).drop k = List.zipWith f (xs.drop k) (ys.drop k)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | k + 1, _ :: xs, _ :: ys => list_drop_zipWith f k xs ys

/-- Recursive blockwise PSD predicate on a flat list of real upper-triangular entries! -/
def BlocksPSDReal : List Nat → List ℝ → Prop
  | [], [] => True
  | d :: ds, flat =>
    let step := d * (d + 1) / 2
    step ≤ flat.length ∧
    (∀ x : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, flatToSymMat d (flat.take step) i.val j.val * x i * x j) ∧
    BlocksPSDReal ds (flat.drop step)
  | _, _ => False

/-- Convex cone property: nonnegative linear combinations preserve `BlocksPSDReal`! -/
theorem blocksPSDReal_add : ∀ (dims : List Nat) (xs ys : List ℝ),
    BlocksPSDReal dims xs → BlocksPSDReal dims ys →
    BlocksPSDReal dims (List.zipWith (· + ·) xs ys)
  | [], [], [], _, _ => trivial
  | d :: ds, xs, ys, ⟨hxlen, hxpsd, hxrest⟩, ⟨hylen, hypsd, hyrest⟩ => by
    let step := d * (d + 1) / 2
    refine ⟨by simp [List.length_zipWith]; omega, ?_, ?_⟩
    · intro x
      have hterm (i j : Fin d) :
          flatToSymMat d ((List.zipWith (· + ·) xs ys).take step) i.val j.val =
            flatToSymMat d (xs.take step) i.val j.val + flatToSymMat d (ys.take step) i.val j.val := by
        unfold flatToSymMat
        by_cases hij : i.val ≤ j.val
        · rw [if_pos hij, if_pos hij, if_pos hij]
          have hlt : upperIdx d i.val j.val < step := upperIdx_lt d i.val j.val hij j.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt, List.getElem?_zipWith,
            List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hxlen),
            List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hylen), Option.getD_some]
        · rw [if_neg hij, if_neg hij, if_neg hij]
          have hlt : upperIdx d j.val i.val < step := upperIdx_lt d j.val i.val (Nat.le_of_not_ge hij) i.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt, List.getElem?_zipWith,
            List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hxlen),
            List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hylen), Option.getD_some]
      have hsum : ∑ i : Fin d, ∑ j : Fin d,
          flatToSymMat d ((List.zipWith (· + ·) xs ys).take step) i.val j.val * x i * x j =
          (∑ i : Fin d, ∑ j : Fin d, flatToSymMat d (xs.take step) i.val j.val * x i * x j) +
          (∑ i : Fin d, ∑ j : Fin d, flatToSymMat d (ys.take step) i.val j.val * x i * x j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hterm i j]; ring
      rw [hsum]
      exact add_nonneg (hxpsd x) (hypsd x)
    · rw [list_drop_zipWith]
      exact blocksPSDReal_add ds _ _ hxrest hyrest
  | [], _ :: _, _, h, _ => False.elim h
  | [], [], _ :: _, _, h => False.elim h

theorem blocksPSDReal_smul (c : ℝ) (hc : 0 ≤ c) : ∀ (dims : List Nat) (xs : List ℝ),
    BlocksPSDReal dims xs → BlocksPSDReal dims (xs.map (c * ·))
  | [], [], _ => trivial
  | d :: ds, xs, ⟨hlen, hpsd, hrest⟩ => by
    let step := d * (d + 1) / 2
    refine ⟨by simpa [List.length_map] using hlen, ?_, ?_⟩
    · intro x
      have hterm (i j : Fin d) :
          flatToSymMat d ((xs.map (c * ·)).take step) i.val j.val =
            c * flatToSymMat d (xs.take step) i.val j.val := by
        unfold flatToSymMat
        by_cases hij : i.val ≤ j.val
        · rw [if_pos hij, if_pos hij]
          have hlt : upperIdx d i.val j.val < step := upperIdx_lt d i.val j.val hij j.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt, List.getElem?_map]
          cases xs[upperIdx d i.val j.val]? <;> simp
        · rw [if_neg hij, if_neg hij]
          have hlt : upperIdx d j.val i.val < step := upperIdx_lt d j.val i.val (Nat.le_of_not_ge hij) i.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt, List.getElem?_map]
          cases xs[upperIdx d j.val i.val]? <;> simp
      have hsum : ∑ i : Fin d, ∑ j : Fin d,
          flatToSymMat d ((xs.map (c * ·)).take step) i.val j.val * x i * x j =
          c * ∑ i : Fin d, ∑ j : Fin d, flatToSymMat d (xs.take step) i.val j.val * x i * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hterm i j]; ring
      rw [hsum]
      exact mul_nonneg hc (hpsd x)
    · rw [← List.map_drop]
      exact blocksPSDReal_smul c hc ds _ hrest
  | [], _ :: _, h => False.elim h

/-- Main blockwise soundness: `BlocksPD dims flat` implies `BlocksPSDReal dims (flat.map S.toInt)`! -/
theorem blocksPD_sound : ∀ (dims : List Nat) (flat : List S),
    BlocksPD dims flat → BlocksPSDReal dims (flat.map fun s => (s.toInt : ℝ))
  | [], [], _ => trivial
  | 1 :: ds, a :: rest, ⟨h1, hrest⟩ => by
    refine ⟨by simp, ?_, blocksPD_sound ds rest hrest⟩
    intro x
    simp only [Fin.sum_univ_one, Fin.val_zero, flatToSymMat, le_rfl, ↓reduceIte, upperIdx,
      Nat.zero_mul, Nat.sub_zero, Nat.add_zero, List.map_cons, List.take_succ_cons, List.take_zero,
      List.getD]
    norm_num
    have ha := checkBlock1_sound h1
    nlinarith [sq_nonneg (x 0)]
  | 2 :: ds, a :: b :: c :: rest, ⟨h2, hrest⟩ => by
    refine ⟨by simp, ?_, blocksPD_sound ds rest hrest⟩
    intro x
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, flatToSymMat, le_rfl, ↓reduceIte,
      show (0 : Nat) ≤ 1 by omega, show ¬ ((1 : Nat) ≤ 0) by omega, upperIdx,
      List.map_cons, List.take_succ_cons, List.take_zero, List.getD]
    norm_num
    have hq := checkBlock2_sound h2 (x 0) (x 1)
    linarith
  | (d' + 3) :: ds, flat, ⟨sh, B, L, rest, hfl, hpd, hrest⟩ => by
    obtain ⟨_, hlen, _, htail⟩ := flatToUpperChecked_spec sh (d' + 3) (d' + 3) flat B rest hfl
    have hdrop : flat.drop ((d' + 3) * (d' + 3 + 1) / 2) = rest := by
      refine List.ext_getElem? fun t => ?_
      rw [List.getElem?_drop, htail t]
    refine ⟨by simp only [List.length_map, hlen]; omega, ?_, ?_⟩
    · intro x
      have hpsd := flatToUpperChecked_psd hfl hpd x
      have htake_eq (i j : Fin (d' + 3)) :
          flatToSymMat (d' + 3) ((flat.map fun s => (s.toInt : ℝ)).take ((d' + 3) * (d' + 3 + 1) / 2)) i.val j.val =
            flatToSymMat (d' + 3) (flat.map fun s => (s.toInt : ℝ)) i.val j.val := by
        unfold flatToSymMat
        by_cases hij : i.val ≤ j.val
        · rw [if_pos hij, if_pos hij]
          have hlt := upperIdx_lt (d' + 3) i.val j.val hij j.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt]
        · rw [if_neg hij, if_neg hij]
          have hlt := upperIdx_lt (d' + 3) j.val i.val (Nat.le_of_not_ge hij) i.isLt
          simp only [List.getD, List.getElem?_take_of_lt hlt]
      simpa only [htake_eq] using hpsd
    · rw [← List.map_drop, hdrop]
      exact blocksPD_sound ds rest hrest
  | [], _ :: _, h => by simp [BlocksPD] at h
  | 0 :: ds, flat, h => by
    rcases h with ⟨sh, B, L, rest, hfl, _, hrest⟩
    simp only [flatToUpperChecked, Option.some.injEq, Prod.mk.injEq] at hfl
    rcases hfl with ⟨_, rfl⟩
    exact ⟨by simp, fun x => by simp, blocksPD_sound ds flat hrest⟩
  | 1 :: _, [], h => by
    rcases h with ⟨sh, B, L, rest, hfl, _, _⟩
    simp [flatToUpperChecked, flatToUpperChecked.takeRow] at hfl
  | 2 :: _, [], h => by
    rcases h with ⟨sh, B, L, rest, hfl, _, _⟩
    simp [flatToUpperChecked, flatToUpperChecked.takeRow] at hfl
  | 2 :: _, [a], h => by
    rcases h with ⟨sh, B, L, rest, hfl, _, _⟩
    cases ha : S.toOffNatChecked sh 2 true a <;>
      simp [flatToUpperChecked, flatToUpperChecked.takeRow, ha] at hfl
  | 2 :: _, [a, b], h => by
    rcases h with ⟨sh, B, L, rest, hfl, _, _⟩
    cases ha : S.toOffNatChecked sh 2 true a <;> cases hb : S.toOffNatChecked sh 2 false b <;>
      simp [flatToUpperChecked, flatToUpperChecked.takeRow, ha, hb] at hfl

/-! ### 5. Exact Bernstein basis identity (`axisNat` & `evalControlsFlat`) → `sectionOK_psd` -/

theorem chooseNat_eq (n k : Nat) : chooseNat n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [chooseNat, Nat.choose_succ_succ, ih]

theorem lcmNat_eq (a b : Nat) : lcmNat a b = Nat.lcm a b := by
  unfold lcmNat Nat.lcm
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : (Nat.beq a 0 || Nat.beq b 0) = false := by
        cases h' : Nat.beq a 0 <;> cases h'' : Nat.beq b 0 <;> simp_all [Nat.beq_eq]
      rw [if_neg (by simp [h1])]
      simp only [nat_mul_eq, nat_div_eq]
      exact Nat.div_mul_right_comm (Nat.gcd_dvd_left a b) b

theorem lcmBinom_pos_and_dvd (n : Nat) :
    0 < lcmBinom n ∧ ∀ j, j ≤ n → Nat.choose n j ∣ lcmBinom n := by
  unfold lcmBinom
  suffices ∀ m acc, 0 < acc → m ≤ n + 1 →
      0 < lcmBinom.go n m acc ∧ (acc ∣ lcmBinom.go n m acc) ∧
      (∀ j, j < m → Nat.choose n j ∣ lcmBinom.go n m acc) by
    obtain ⟨hpos, _, hdvd⟩ := this (n + 1) 1 (by omega) le_rfl
    exact ⟨hpos, fun j hj => hdvd j (Nat.lt_succ_of_le hj)⟩
  intro m
  induction m with
  | zero =>
    intro acc hacc _
    exact ⟨hacc, dvd_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m' ih =>
    intro acc hacc hm
    unfold lcmBinom.go
    rw [lcmNat_eq, chooseNat_eq]
    have hch_pos : 0 < Nat.choose n m' := Nat.choose_pos (by omega)
    have hlcm_pos : 0 < Nat.lcm acc (Nat.choose n m') := Nat.lcm_pos hacc hch_pos
    obtain ⟨hpos, hdvd_acc, hdvd_lt⟩ := ih (Nat.lcm acc (Nat.choose n m')) hlcm_pos (by omega)
    refine ⟨hpos, dvd_trans (Nat.dvd_lcm_left _ _) hdvd_acc, fun j hj => ?_⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt => exact hdvd_lt j hlt
    | inr heq => subst heq; exact dvd_trans (Nat.dvd_lcm_right _ _) hdvd_acc

/-- Bernstein basis polynomial `B_{m, k}(t) = C(m, k) t^k (1 - t)^(m - k)`. -/
def bernB (m k : Nat) (t : ℝ) : ℝ :=
  (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)

theorem bernB_nonneg (m k : Nat) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernB m k t := by
  unfold bernB
  have h1t : 0 ≤ 1 - t := by linarith
  positivity

private theorem sumAxisTerm_eq (a h n L d k : Nat) :
    sumAxisTerm a h n L d k =
      ∑ j ∈ Finset.range (min d k + 1),
        Nat.choose d j * a ^ (d - j) * (h ^ j * Nat.choose k j) * (L / Nat.choose n j) := by
  unfold sumAxisTerm
  have hmin : (if Nat.ble d k then d else k) = min d k := by
    by_cases hdk : d ≤ k
    · simp [Nat.ble_eq.mpr hdk, min_eq_left hdk]
    · have hb : Nat.ble d k = false := by
        cases h' : Nat.ble d k with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h') hdk
      simp [hb, min_eq_right (Nat.le_of_not_ge hdk)]
  rw [hmin]
  suffices ∀ rem acc, sumAxisTerm.go a h n L d k rem acc =
      acc + ∑ j ∈ Finset.range rem,
        Nat.choose d j * a ^ (d - j) * (h ^ j * Nat.choose k j) * (L / Nat.choose n j) by
    simpa using this (min d k + 1) 0
  intro rem
  induction rem with
  | zero => intro acc; simp [sumAxisTerm.go]
  | succ r ih =>
    intro acc
    unfold sumAxisTerm.go
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_pow_eq]
    rw [ih, Finset.sum_range_succ, chooseNat_eq, chooseNat_eq, chooseNat_eq]
    ring

/-- Core univariate Bernstein conversion identity for `sumAxisTerm`! -/
private theorem sumAxisTerm_bernstein (a h n d : Nat) (hdn : d ≤ n) (t : ℝ) :
    (lcmBinom n : ℝ) * ((a : ℝ) + (h : ℝ) * t) ^ d =
      ∑ k ∈ Finset.range (n + 1),
        (sumAxisTerm a h n (lcmBinom n) d k : ℝ) * bernB n k t := by
  have ⟨_, hLdvd⟩ := lcmBinom_pos_and_dvd n
  -- Expand `(a + h t)^d = ∑_{j=0}^d C(d,j) a^(d-j) h^j t^j` and multiply each `t^j` by `(t + (1-t))^(n-j)`!
  have hexp : ((a : ℝ) + (h : ℝ) * t) ^ d =
      ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℝ) * (a : ℝ) ^ (d - j) * (h : ℝ) ^ j * t ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  have htpow (j : Nat) (hjn : j ≤ n) :
      (lcmBinom n : ℝ) * t ^ j =
        ∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            ((Nat.choose k j * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) * bernB n k t
          else 0 := by
    have h1 : (1 : ℝ) = (t + (1 - t)) ^ (n - j) := by ring
    have h2 : t ^ j = ∑ r ∈ Finset.range (n - j + 1),
        (Nat.choose (n - j) r : ℝ) * t ^ (j + r) * (1 - t) ^ (n - (j + r)) := by
      calc t ^ j = t ^ j * (t + (1 - t)) ^ (n - j) := by rw [← h1, mul_one]
        _ = t ^ j * ∑ r ∈ Finset.range (n - j + 1),
              t ^ r * (1 - t) ^ (n - j - r) * (Nat.choose (n - j) r : ℝ) := by rw [add_pow]
        _ = ∑ r ∈ Finset.range (n - j + 1),
              (Nat.choose (n - j) r : ℝ) * t ^ (j + r) * (1 - t) ^ (n - (j + r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by
              rw [pow_add, Nat.sub_sub]; ring
    rw [h2, Finset.mul_sum]
    -- Reindex `k = j + r` (`r ∈ range (n - j + 1)` ↔ `k ∈ range (n + 1), j ≤ k`)!
    have hrhs : ∑ k ∈ Finset.range (n + 1),
        (if j ≤ k then ((Nat.choose k j * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) * bernB n k t else 0) =
        ∑ r ∈ Finset.range (n - j + 1),
          ((Nat.choose (j + r) j * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) * bernB n (j + r) t := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      symm
      refine Finset.sum_nbij (fun r => j + r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
      · intro r1 _ r2 _ heq; dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro r _; rfl
    rw [hrhs]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : j + r ≤ n := by have := Finset.mem_range.mp hr; omega
    -- Key identity: `L * C(n - j, r) = C(j + r, j) * (L / C(n, j)) * C(n, j + r)`!
    have hcomb : lcmBinom n * Nat.choose (n - j) r =
        Nat.choose (j + r) j * (lcmBinom n / Nat.choose n j) * Nat.choose n (j + r) := by
      have hmul := Nat.choose_mul (n := n) (k := j + r) (s := j) (Nat.le_add_right j r)
      -- `hmul : C(n, j+r) * C(j+r, j) = C(n, j) * C(n - j, (j+r) - j)`
      rw [Nat.add_sub_cancel_left] at hmul
      have hdiv := Nat.mul_div_cancel' (hLdvd j hjn)
      calc lcmBinom n * Nat.choose (n - j) r
          = (Nat.choose n j * (lcmBinom n / Nat.choose n j)) * Nat.choose (n - j) r := by rw [hdiv]
        _ = (lcmBinom n / Nat.choose n j) * (Nat.choose n j * Nat.choose (n - j) r) := by ring
        _ = (lcmBinom n / Nat.choose n j) * (Nat.choose n (j + r) * Nat.choose (j + r) j) := by rw [hmul]
        _ = Nat.choose (j + r) j * (lcmBinom n / Nat.choose n j) * Nat.choose n (j + r) := by ring
    have hcombR : (lcmBinom n : ℝ) * (Nat.choose (n - j) r : ℝ) =
        ((Nat.choose (j + r) j * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) * (Nat.choose n (j + r) : ℝ) := by
      exact_mod_cast hcomb
    unfold bernB
    linear_combination (t ^ (j + r) * (1 - t) ^ (n - (j + r))) * hcombR
  rw [hexp, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (d + 1),
        (lcmBinom n : ℝ) * ((Nat.choose d j : ℝ) * (a : ℝ) ^ (d - j) * (h : ℝ) ^ j * t ^ j)
      = ∑ j ∈ Finset.range (d + 1),
        ((Nat.choose d j : ℝ) * (a : ℝ) ^ (d - j) * (h : ℝ) ^ j) *
          ∑ k ∈ Finset.range (n + 1),
            if j ≤ k then ((Nat.choose k j * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) * bernB n k t else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← htpow j (by have := Finset.mem_range.mp hj; omega)]; ring
    _ = ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (d + 1),
          if j ≤ k then
            ((Nat.choose d j * a ^ (d - j) * (h ^ j * Nat.choose k j) * (lcmBinom n / Nat.choose n j) : Nat) : ℝ) *
              bernB n k t
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast; ring
        · ring
    _ = ∑ k ∈ Finset.range (n + 1), (sumAxisTerm a h n (lcmBinom n) d k : ℝ) * bernB n k t := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sumAxisTerm_eq, Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

private theorem succ_mul_choose_eq : ∀ (n k : Nat),
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1)
  | n, 0 => by simp
  | 0, k + 1 => by
    have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simpa [Nat.choose_zero_succ] using congrArg (fun x => (k + 2) * x) h0.symm
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq n k
    have h2 := succ_mul_choose_eq n (k + 1)
    rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add, ← h2]
    have h3 : (n + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) := by
      rw [Nat.choose_succ_succ n k, mul_add]
    linarith

/-- Exact univariate Bernstein identity for `axisEntry N a h r n d k` (`r = 0` and `r = 1`)! -/
theorem axisEntry_bernstein {N a h n d : Nat} (hN : 0 < N) (hdn : d ≤ n) (t : ℝ) :
    let C : ℝ := ((n + 1 : Nat) : ℝ) * (N : ℝ) ^ n * (lcmBinom n : ℝ)
    (C * (1 - t) * (((a : ℝ) + (h : ℝ) * t) / (N : ℝ)) ^ d =
      ∑ k ∈ Finset.range (n + 1), (axisEntry N a h 0 n d k : ℝ) * bernB (n + 1) k t) ∧
    (C * t * (((a : ℝ) + (h : ℝ) * t) / (N : ℝ)) ^ d =
      ∑ k ∈ Finset.range (n + 1), (axisEntry N a h 1 n d k : ℝ) * bernB (n + 1) (k + 1) t) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow : (N : ℝ) ^ n * (((a : ℝ) + (h : ℝ) * t) / (N : ℝ)) ^ d =
      (N : ℝ) ^ (n - d) * ((a : ℝ) + (h : ℝ) * t) ^ d := by
    rw [div_pow, ← mul_div_assoc, mul_comm ((N : ℝ) ^ n), mul_div_assoc]
    have h1 : (N : ℝ) ^ n / (N : ℝ) ^ d = (N : ℝ) ^ (n - d) := by
      rw [div_eq_iff (pow_ne_zero d hNR), ← pow_add, Nat.sub_add_cancel hdn]
    rw [h1, mul_comm]
  constructor
  · -- `r = 0`: `(n + 1) * (1 - t) * bernB n k t = (n + 1 - k) * bernB (n + 1) k t`!
    calc ((n + 1 : Nat) : ℝ) * (N : ℝ) ^ n * (lcmBinom n : ℝ) * (1 - t) *
            (((a : ℝ) + (h : ℝ) * t) / (N : ℝ)) ^ d
        = ((n + 1 : Nat) : ℝ) * (1 - t) * (N : ℝ) ^ (n - d) *
            ((lcmBinom n : ℝ) * ((a : ℝ) + (h : ℝ) * t) ^ d) := by
          linear_combination ((n + 1 : Nat) : ℝ) * (lcmBinom n : ℝ) * (1 - t) * hpow
      _ = ∑ k ∈ Finset.range (n + 1),
            ((n + 1 : Nat) : ℝ) * (1 - t) * (N : ℝ) ^ (n - d) *
              ((sumAxisTerm a h n (lcmBinom n) d k : ℝ) * bernB n k t) := by
          rw [sumAxisTerm_bernstein a h n d hdn t, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (n + 1), (axisEntry N a h 0 n d k : ℝ) * bernB (n + 1) k t := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hchoose : (n + 1) * Nat.choose n k = (n + 1 - k) * Nat.choose (n + 1) k := by
            have hsym1 : Nat.choose (n + 1) k = Nat.choose (n + 1) (n + 1 - k) :=
              (Nat.choose_symm (by omega)).symm
            have hsym2 : Nat.choose n k = Nat.choose n (n - k) :=
              (Nat.choose_symm hkn).symm
            have hsub : n + 1 - k = (n - k) + 1 := by omega
            rw [hsym1, hsym2, hsub]
            exact succ_mul_choose_eq n (n - k)
          have hchooseR : ((n + 1 : Nat) : ℝ) * (Nat.choose n k : ℝ) =
              ((n + 1 - k : Nat) : ℝ) * (Nat.choose (n + 1) k : ℝ) := by exact_mod_cast hchoose
          have hpow1t : (1 - t) * (1 - t) ^ (n - k) = (1 - t) ^ (n + 1 - k) := by
            rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ, mul_comm]
          simp only [axisEntry, Nat.beq_eq, zero_ne_one, ↓reduceIte, bernB, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq]
          simp only [Nat.cast_mul, Nat.cast_pow]
          linear_combination (N : ℝ) ^ (n - d) * (sumAxisTerm a h n (lcmBinom n) d k : ℝ) *
            t ^ k * ((1 - t) ^ (n + 1 - k) * hchooseR +
              ((n + 1 : Nat) : ℝ) * (Nat.choose n k : ℝ) * hpow1t)
  · -- `r = 1`: `(n + 1) * t * bernB n k t = (k + 1) * bernB (n + 1) (k + 1) t`!
    calc ((n + 1 : Nat) : ℝ) * (N : ℝ) ^ n * (lcmBinom n : ℝ) * t *
            (((a : ℝ) + (h : ℝ) * t) / (N : ℝ)) ^ d
        = ((n + 1 : Nat) : ℝ) * t * (N : ℝ) ^ (n - d) *
            ((lcmBinom n : ℝ) * ((a : ℝ) + (h : ℝ) * t) ^ d) := by
          linear_combination ((n + 1 : Nat) : ℝ) * (lcmBinom n : ℝ) * t * hpow
      _ = ∑ k ∈ Finset.range (n + 1),
            ((n + 1 : Nat) : ℝ) * t * (N : ℝ) ^ (n - d) *
              ((sumAxisTerm a h n (lcmBinom n) d k : ℝ) * bernB n k t) := by
          rw [sumAxisTerm_bernstein a h n d hdn t, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (n + 1), (axisEntry N a h 1 n d k : ℝ) * bernB (n + 1) (k + 1) t := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hchoose : (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) :=
            succ_mul_choose_eq n k
          have hchooseR : ((n + 1 : Nat) : ℝ) * (Nat.choose n k : ℝ) =
              ((k + 1 : Nat) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) := by exact_mod_cast hchoose
          simp only [axisEntry, Nat.beq_eq, ↓reduceIte, bernB, Nat.succ_sub_succ, pow_succ, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq]
          simp only [Nat.cast_mul, Nat.cast_pow]
          linear_combination (N : ℝ) ^ (n - d) * (sumAxisTerm a h n (lcmBinom n) d k : ℝ) *
            t ^ k * t * (1 - t) ^ (n - k) * hchooseR

/-! ### 6. Connecting 4-stage `evalControlsFlat` to `evalEntriesReal` -/

/-- Direct real evaluation of sparse polynomial `entries` at multiplier vector `r : Nat → ℝ`
and coordinates `(v, w)`. -/
def evalEntriesReal (r : Nat → ℝ) (v w : ℝ) (entries : Entries) : List ℝ :=
  entries.map fun e =>
    (e.map fun p =>
      v ^ p.1 * (p.2.map fun q =>
        w ^ q.1 * (q.2.map fun c => r c.1 * (c.2.toInt : ℝ)).sum).sum).sum

/-- Bilinear interpolation of four corner multiplier vectors `r00, r01, r10, r11` at `(t, u)`. -/
def rInterp (r00 r01 r10 r11 : List S) (t u : ℝ) (idx : Nat) : ℝ :=
  (1 - t) * (1 - u) * ((nthS r00 idx).toInt : ℝ) +
  (1 - t) * u * ((nthS r01 idx).toInt : ℝ) +
  t * (1 - u) * ((nthS r10 idx).toInt : ℝ) +
  t * u * ((nthS r11 idx).toInt : ℝ)

private theorem nthNat_axisNat {N a h r n d k : Nat} (hd : d ≤ n) (hk : k ≤ n) :
    nthNat (nthListNat (axisNat N a h r n) d) k = axisEntry N a h r n d k := by
  have hnth_list : ∀ (xs : List (List Nat)) (i : Nat), nthListNat xs i = xs.getD i [] := by
    intro xs
    induction xs with
    | nil => intro i; cases i <;> rfl
    | cons x xs ih => intro i; cases i with | zero => rfl | succ i' => simpa [nthListNat, List.getD] using ih i'
  have hnth_nat : ∀ (xs : List Nat) (i : Nat), nthNat xs i = xs.getD i 0 := by
    intro xs
    induction xs with
    | nil => intro i; cases i <;> rfl
    | cons x xs ih => intro i; cases i with | zero => rfl | succ i' => simpa [nthNat, List.getD] using ih i'
  have hrange : ∀ m i, i < m → (listRange m)[i]? = some i := fun m i hi => by
    have := getElem?_eq_of_eq_map m id (listRange m) (by simp) i hi
    exact this
  rw [hnth_list, hnth_nat]
  unfold axisNat
  simp only [List.getD, List.getElem?_map, hrange (n + 1) d (Nat.lt_succ_of_le hd),
    hrange (n + 1) k (Nat.lt_succ_of_le hk), Option.map_some, Option.getD_some]

private theorem evalDotPN_toInt (row : List S) :
    ∀ (cs : List (Nat × S)) (p n : Nat),
      ((evalDotPN row cs p n).toInt : ℝ) =
        (p : ℝ) - (n : ℝ) + (cs.map fun c => ((nthS row c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum
  | [], p, n => by
    simp only [evalDotPN, List.map_nil, List.sum_nil, add_zero, nat_sub_eq]
    by_cases h : n ≤ p
    · rw [if_pos (Nat.ble_eq.mpr h)]
      simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hR : ((p - n : Nat) : ℝ) + (n : ℝ) = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel h
      linarith
    · have hb : Nat.ble n p = false := by
        cases h' : Nat.ble n p with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h') h
      rw [if_neg (by simp [hb])]
      simp only [S.toInt, Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
      have hR : ((n - p : Nat) : ℝ) + (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      linarith
  | (idx, c) :: rest, p, n => by
    cases hr : nthS row idx <;> cases c <;>
    · simp only [evalDotPN, hr, nat_add_eq, nat_mul_eq]
      rw [evalDotPN_toInt]
      simp only [List.map_cons, List.sum_cons, hr, S.toInt, Int.ofNat_eq_natCast, Int.negOfNat_eq,
        Int.cast_natCast, Int.cast_neg, Nat.cast_add, Nat.cast_mul]
      ring

private theorem evalYDot_toInt (Y : List (List Nat)) (m_idx : Nat) :
    ∀ (js : List (Nat × S)) (p n : Nat),
      ((evalYDot Y m_idx js p n).toInt : ℝ) =
        (p : ℝ) - (n : ℝ) + (js.map fun q => (q.2.toInt : ℝ) * (nthNat (nthListNat Y q.1) m_idx : ℝ)).sum
  | [], p, n => by
    simp only [evalYDot, List.map_nil, List.sum_nil, add_zero, nat_sub_eq]
    by_cases h : n ≤ p
    · rw [if_pos (Nat.ble_eq.mpr h)]
      simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hR : ((p - n : Nat) : ℝ) + (n : ℝ) = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel h
      linarith
    · have hb : Nat.ble n p = false := by
        cases h' : Nat.ble n p with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h') h
      rw [if_neg (by simp [hb])]
      simp only [S.toInt, Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
      have hR : ((n - p : Nat) : ℝ) + (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      linarith
  | (j, v) :: rest, p, n => by
    cases v <;>
    · simp only [evalYDot, nat_add_eq, nat_mul_eq]
      rw [evalYDot_toInt]
      simp only [List.map_cons, List.sum_cons, S.toInt, Int.ofNat_eq_natCast, Int.negOfNat_eq,
        Int.cast_natCast, Int.cast_neg, Nat.cast_add, Nat.cast_mul]
      ring

private theorem evalXDot_toInt (X : List (List Nat)) (k_idx : Nat) :
    ∀ (is_ : List (Nat × S)) (p n : Nat),
      ((evalXDot X k_idx is_ p n).toInt : ℝ) =
        (p : ℝ) - (n : ℝ) + (is_.map fun q => (q.2.toInt : ℝ) * (nthNat (nthListNat X q.1) k_idx : ℝ)).sum
  | [], p, n => by
    simp only [evalXDot, List.map_nil, List.sum_nil, add_zero, nat_sub_eq]
    by_cases h : n ≤ p
    · rw [if_pos (Nat.ble_eq.mpr h)]
      simp only [S.toInt, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hR : ((p - n : Nat) : ℝ) + (n : ℝ) = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel h
      linarith
    · have hb : Nat.ble n p = false := by
        cases h' : Nat.ble n p with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h') h
      rw [if_neg (by simp [hb])]
      simp only [S.toInt, Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
      have hR : ((n - p : Nat) : ℝ) + (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      linarith
  | (i, v) :: rest, p, n => by
    cases v <;>
    · simp only [evalXDot, nat_add_eq, nat_mul_eq]
      rw [evalXDot_toInt]
      simp only [List.map_cons, List.sum_cons, S.toInt, Int.ofNat_eq_natCast, Int.negOfNat_eq,
        Int.cast_natCast, Int.cast_neg, Nat.cast_add, Nat.cast_mul]
      ring

/-- Pointwise evaluation of `evalControlsFlat` at index `idx` of `entries`! -/
private theorem evalControlsFlat_entry {N a c h nx ny : Nat}
    (r00 r01 r10 r11 : List S) (entries : Entries) (k m : Nat) :
    (evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries k m).map (fun s => (s.toInt : ℝ)) =
      entries.map fun e =>
        let X0 := axisNat N a h 0 nx
        let X1 := axisNat N a h 1 nx
        let Y0 := axisNat N c h 0 ny
        let Y1 := axisNat N c h 1 ny
        let term (r_s : List S) (X : List (List Nat)) (Y : List (List Nat)) (kx my : Nat) : ℝ :=
          (e.map fun p =>
            (p.2.map fun q =>
              (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                (nthNat (nthListNat Y q.1) my : ℝ)).sum *
              (nthNat (nthListNat X p.1) kx : ℝ)).sum
        (if k ≤ nx then
          (if m ≤ ny then term r00 X0 Y0 k m else 0) +
          (if 1 ≤ m then term r01 X0 Y1 k (m - 1) else 0)
        else 0) +
        (if 1 ≤ k then
          (if m ≤ ny then term r10 X1 Y0 (k - 1) m else 0) +
          (if 1 ≤ m then term r11 X1 Y1 (k - 1) (m - 1) else 0)
        else 0) := by
  unfold evalControlsFlat evalFlatKM evalStageY evalCorner
  dsimp only
  set X0 := axisNat N a h 0 nx
  set X1 := axisNat N a h 1 nx
  set Y0 := axisNat N c h 0 ny
  set Y1 := axisNat N c h 1 ny
  have hcombine (r0 r1 : List S) (e : List (Nat × List (Nat × List (Nat × S)))) :
      combineYEntry ny m Y0 Y1
        (e.map fun p => (p.1, p.2.map fun q => (q.1, evalDotPN r0 q.2 0 0)))
        (e.map fun p => (p.1, p.2.map fun q => (q.1, evalDotPN r1 q.2 0 0))) =
      e.map fun p =>
        (p.1, S.add
          (if Nat.ble m ny then evalYDot Y0 m (p.2.map fun q => (q.1, evalDotPN r0 q.2 0 0)) 0 0 else S.p 0)
          (if Nat.ble 1 m then evalYDot Y1 (m - 1) (p.2.map fun q => (q.1, evalDotPN r1 q.2 0 0)) 0 0 else S.p 0)) := by
    induction e with
    | nil => rfl
    | cons p rest ih => simp [combineYEntry, ih]
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    congr 1
    rw [hcombine r00 r01 e, hcombine r10 r11 e]
    rw [S.toInt_add, Int.cast_add]
    have hbranch (r0 r1 : List S) (X : List (List Nat)) (cond : Bool) (kx : Nat) :
        ((if cond then
            evalXDot X kx
              (e.map fun p => (p.1, S.add
                (if Nat.ble m ny then evalYDot Y0 m (p.2.map fun q => (q.1, evalDotPN r0 q.2 0 0)) 0 0 else S.p 0)
                (if Nat.ble 1 m then evalYDot Y1 (m - 1) (p.2.map fun q => (q.1, evalDotPN r1 q.2 0 0)) 0 0 else S.p 0)))
              0 0
          else S.p 0).toInt : ℝ) =
        if cond then
          (if m ≤ ny then
            (e.map fun p =>
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r0 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (nthNat (nthListNat Y0 q.1) m : ℝ)).sum *
                (nthNat (nthListNat X p.1) kx : ℝ)).sum
          else 0) +
          (if 1 ≤ m then
            (e.map fun p =>
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r1 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (nthNat (nthListNat Y1 q.1) (m - 1) : ℝ)).sum *
                (nthNat (nthListNat X p.1) kx : ℝ)).sum
          else 0)
        else 0 := by
      cases cond with
      | false => simp [S.toInt]
      | true =>
        simp only [↓reduceIte]
        rw [evalXDot_toInt]
        simp only [Nat.cast_zero, sub_self, zero_add, List.map_map, Function.comp_def]
        have hsum_add : ∀ (l : List (Nat × List (Nat × List (Nat × S)))) (f g : _ → ℝ),
            (l.map fun p => f p + g p).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons a t iht => simp [iht]; ring
        have hstep (p : Nat × List (Nat × List (Nat × S))) :
            ((S.add
              (if Nat.ble m ny then evalYDot Y0 m (p.2.map fun q => (q.1, evalDotPN r0 q.2 0 0)) 0 0 else S.p 0)
              (if Nat.ble 1 m then evalYDot Y1 (m - 1) (p.2.map fun q => (q.1, evalDotPN r1 q.2 0 0)) 0 0 else S.p 0)).toInt : ℝ) *
              (nthNat (nthListNat X p.1) kx : ℝ) =
            (if m ≤ ny then
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r0 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (nthNat (nthListNat Y0 q.1) m : ℝ)).sum * (nthNat (nthListNat X p.1) kx : ℝ)
            else 0) +
            (if 1 ≤ m then
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r1 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (nthNat (nthListNat Y1 q.1) (m - 1) : ℝ)).sum * (nthNat (nthListNat X p.1) kx : ℝ)
            else 0) := by
          rw [S.toInt_add, Int.cast_add, add_mul]
          congr 1
          · by_cases hm : m ≤ ny
            · rw [if_pos (Nat.ble_eq.mpr hm), if_pos hm, evalYDot_toInt]
              simp only [Nat.cast_zero, sub_self, zero_add, List.map_map, Function.comp_def]
              congr 1; congr 1
              refine List.map_congr_left fun q _ => ?_
              rw [evalDotPN_toInt]; simp
            · have hb : Nat.ble m ny = false := by
                cases h' : Nat.ble m ny with | false => rfl | true => exact absurd (Nat.ble_eq.mp h') hm
              rw [if_neg (by simp [hb]), if_neg hm]; simp [S.toInt]
          · by_cases hm : 1 ≤ m
            · rw [if_pos (Nat.ble_eq.mpr hm), if_pos hm, evalYDot_toInt]
              simp only [Nat.cast_zero, sub_self, zero_add, List.map_map, Function.comp_def]
              congr 1; congr 1
              refine List.map_congr_left fun q _ => ?_
              rw [evalDotPN_toInt]; simp
            · have hb : Nat.ble 1 m = false := by
                cases h' : Nat.ble 1 m with | false => rfl | true => exact absurd (Nat.ble_eq.mp h') hm
              rw [if_neg (by simp [hb]), if_neg hm]; simp [S.toInt]
        simp_rw [hstep]
        rw [hsum_add]
        congr 1
        · by_cases hm : m ≤ ny <;> simp [hm]
        · by_cases hm : 1 ≤ m <;> simp [hm]
    simp only [nat_sub_eq]
    rw [hbranch r00 r01 X0 (Nat.ble k nx) k, hbranch r10 r11 X1 (Nat.ble 1 k) (k - 1)]
    congr 1
    · by_cases hk : k ≤ nx
      · rw [if_pos (Nat.ble_eq.mpr hk), if_pos hk]
      · have hb : Nat.ble k nx = false := by
          cases h' : Nat.ble k nx with | false => rfl | true => exact absurd (Nat.ble_eq.mp h') hk
        rw [if_neg (by simp [hb]), if_neg hk]
    · by_cases hk : 1 ≤ k
      · rw [if_pos (Nat.ble_eq.mpr hk), if_pos hk]
      · have hb : Nat.ble 1 k = false := by
          cases h' : Nat.ble 1 k with | false => rfl | true => exact absurd (Nat.ble_eq.mp h') hk
        rw [if_neg (by simp [hb]), if_neg hk]

/-- Sum of a finite family of equal-length real lists via `List.zipWith (· + ·)`. -/
def sumListFin {ι : Type} (l : List ι) (n : Nat) (f : ι → List ℝ) : List ℝ :=
  l.foldr (fun x acc => List.zipWith (· + ·) (f x) acc) (List.replicate n 0)

private theorem blocksPSDReal_zeros : ∀ (dims : List Nat),
    BlocksPSDReal dims (List.replicate (dims.map fun d => d * (d + 1) / 2).sum 0)
  | [] => trivial
  | d :: ds => by
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by simp, ?_, ?_⟩
    · intro x
      have h0 (i j : Fin d) :
          flatToSymMat d (List.replicate (d * (d + 1) / 2) (0 : ℝ)) i.val j.val = 0 := by
        unfold flatToSymMat
        split_ifs <;> simp only [List.getD, List.getElem?_replicate] <;> split_ifs <;> rfl
      rw [List.take_replicate, Nat.min_eq_left (Nat.le_add_right _ _)]
      simp [h0]
    · rw [List.drop_replicate, Nat.add_sub_cancel_left]
      exact blocksPSDReal_zeros ds

private theorem sumListFin_psd {ι : Type} (dims : List Nat) (l : List ι) (f : ι → List ℝ)
    (hf : ∀ x ∈ l, BlocksPSDReal dims (f x)) :
    BlocksPSDReal dims (sumListFin l (dims.map fun d => d * (d + 1) / 2).sum f) := by
  induction l with
  | nil => exact blocksPSDReal_zeros dims
  | cons a rest ih =>
    simp only [sumListFin, List.foldr_cons]
    exact blocksPSDReal_add dims _ _ (hf a (List.mem_cons_self ..))
      (ih fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem sumListFin_getElem? {ι : Type} (l : List ι) (n : Nat) (f : ι → List ℝ)
    (hlen : ∀ x ∈ l, (f x).length = n) (idx : Nat) (hidx : idx < n) :
    (sumListFin l n f)[idx]? = some ((l.map fun x => (f x).getD idx 0).sum) := by
  induction l with
  | nil => simp [sumListFin, List.getElem?_replicate, hidx]
  | cons a rest ih =>
    simp only [sumListFin, List.foldr_cons, List.map_cons, List.sum_cons]
    have hrest := ih (fun x hx => hlen x (List.mem_cons_of_mem a hx))
    have ha_len : (f a).length = n := hlen a (List.mem_cons_self ..)
    have ha_get : (f a)[idx]? = some ((f a).getD idx 0) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : idx < (f a).length)]
    dsimp only [sumListFin] at hrest
    rw [List.getElem?_zipWith, ha_get, hrest]

private theorem blocksPSDReal_length : ∀ (dims : List Nat) (xs : List ℝ),
    BlocksPSDReal dims xs → xs.length = (dims.map fun d => d * (d + 1) / 2).sum
  | [], [], _ => rfl
  | d :: ds, xs, ⟨hlen, _, hrest⟩ => by
    have ih := blocksPSDReal_length ds (xs.drop (d * (d + 1) / 2)) hrest
    simp only [List.length_drop] at ih
    simp only [List.map_cons, List.sum_cons]
    omega
  | [], _ :: _, h => False.elim h

/-- **MAIN SOUNDNESS THEOREM OF `BernsteinCore`**:
If `SectionOK N a c h nx ny dims r00 r01 r10 r11 entries` holds, `0 < N`, and every entry in
`entries` has coordinate degrees `(i, j) ≤ (nx, ny)`, then for EVERY `(t, u) ∈ [0, 1]²`,
the bilinearly interpolated matrix blocks at `v = (a + h*t)/N, w = (c + h*u)/N` satisfy
`BlocksPSDReal dims`! -/
theorem sectionOK_psd {N a c h nx ny : Nat} (hN : 0 < N) {dims : List Nat}
    {r00 r01 r10 r11 : List S} {entries : Entries}
    (hdeg : ∀ e ∈ entries, ∀ p ∈ e, p.1 ≤ nx ∧ ∀ q ∈ p.2, q.1 ≤ ny)
    (hok : SectionOK N a c h nx ny dims r00 r01 r10 r11 entries)
    {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    BlocksPSDReal dims
      (evalEntriesReal (rInterp r00 r01 r10 r11 t u)
        (((a : ℝ) + (h : ℝ) * t) / (N : ℝ))
        (((c : ℝ) + (h : ℝ) * u) / (N : ℝ)) entries) := by
  set Cx : ℝ := ((nx + 1 : Nat) : ℝ) * (N : ℝ) ^ nx * (lcmBinom nx : ℝ)
  set Cy : ℝ := ((ny + 1 : Nat) : ℝ) * (N : ℝ) ^ ny * (lcmBinom ny : ℝ)
  have hCx_pos : 0 < Cx := by
    have h1 : 0 < lcmBinom nx := (lcmBinom_pos_and_dvd nx).1
    positivity
  have hCy_pos : 0 < Cy := by
    have h1 : 0 < lcmBinom ny := (lcmBinom_pos_and_dvd ny).1
    positivity
  have hCxy_pos : 0 < Cx * Cy := mul_pos hCx_pos hCy_pos
  set v : ℝ := ((a : ℝ) + (h : ℝ) * t) / (N : ℝ)
  set w : ℝ := ((c : ℝ) + (h : ℝ) * u) / (N : ℝ)
  -- Build the list of all `(k, m)` grid points `k < nx + 2, m < ny + 2`!
  let grid : List (Nat × Nat) :=
    (List.range (nx + 2)).flatMap fun k => (List.range (ny + 2)).map fun m => (k, m)
  let termKM (km : Nat × Nat) : List ℝ :=
    (evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries km.1 km.2).map
      fun s => bernB (nx + 1) km.1 t * bernB (ny + 1) km.2 u * (s.toInt : ℝ)
  have hgrid_mem : ∀ km ∈ grid, km.1 < nx + 2 ∧ km.2 < ny + 2 := by
    intro km hkm
    simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range] at hkm
    rcases hkm with ⟨k, hk, m, hm, rfl⟩
    exact ⟨hk, hm⟩
  have hterm_psd : ∀ km ∈ grid, BlocksPSDReal dims (termKM km) := by
    intro km hkm
    obtain ⟨hk, hm⟩ := hgrid_mem km hkm
    have hpd := blocksPD_sound dims _ (hok km.1 km.2 hk hm)
    have hwt : 0 ≤ bernB (nx + 1) km.1 t * bernB (ny + 1) km.2 u :=
      mul_nonneg (bernB_nonneg _ _ ht0 ht1) (bernB_nonneg _ _ hu0 hu1)
    have hsm := blocksPSDReal_smul _ hwt dims _ hpd
    simpa [termKM, List.map_map, Function.comp_def] using hsm
  have hdim_len : entries.length = (dims.map fun d => d * (d + 1) / 2).sum := by
    have h00 := blocksPD_sound dims _ (hok 0 0 (by omega) (by omega))
    have hlen := blocksPSDReal_length dims _ h00
    have heval := evalControlsFlat_entry (N := N) (a := a) (c := c) (h := h) (nx := nx) (ny := ny)
      r00 r01 r10 r11 entries 0 0
    have : ((evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries 0 0).map fun s => (s.toInt : ℝ)).length =
        entries.length := by rw [heval, List.length_map]
    rw [List.length_map] at this
    rw [List.length_map] at hlen
    omega
  have hsum_psd := sumListFin_psd dims grid termKM hterm_psd
  -- Show `sumListFin grid _ termKM = (evalEntriesReal ...).map (Cx * Cy * ·)`!
  have hsum_eq : sumListFin grid (dims.map fun d => d * (d + 1) / 2).sum termKM =
      (evalEntriesReal (rInterp r00 r01 r10 r11 t u) v w entries).map (fun val => (Cx * Cy) * val) := by
    refine List.ext_getElem? fun idx => ?_
    by_cases hidx : idx < entries.length
    · have hterm_len : ∀ km ∈ grid, (termKM km).length = (dims.map fun d => d * (d + 1) / 2).sum :=
        fun km hkm => blocksPSDReal_length dims _ (hterm_psd km hkm)
      rw [sumListFin_getElem? grid _ termKM hterm_len idx (by omega)]
      simp only [evalEntriesReal, List.map_map, Function.comp_def, List.getElem?_map,
        List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq]
      set e := entries[idx]
      have he_mem : e ∈ entries := List.getElem_mem hidx
      have he_deg := hdeg e he_mem
      -- Rewrite each `(termKM km).getD idx 0` via `evalControlsFlat_entry`!
      have hget (k m : Nat) :
          (termKM (k, m)).getD idx 0 =
            bernB (nx + 1) k t * bernB (ny + 1) m u *
              ((if k ≤ nx then
                  (if m ≤ ny then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                  else 0) +
                  (if 1 ≤ m then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                  else 0)
                else 0) +
               (if 1 ≤ k then
                  (if m ≤ ny then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                  else 0) +
                  (if 1 ≤ m then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                  else 0)
                else 0)) := by
        have h1 : termKM (k, m) = ((evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries k m).map
            fun s => (s.toInt : ℝ)).map (fun val => bernB (nx + 1) k t * bernB (ny + 1) m u * val) := by
          simp [termKM, List.map_map, Function.comp_def]
        rw [h1, evalControlsFlat_entry]
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx, e]
      -- Convert `grid.map ... .sum` to `∑ k ∈ range (nx+2), ∑ m ∈ range (ny+2), ...`!
      have hgrid_sum (F : Nat → Nat → ℝ) :
          (grid.map fun km => F km.1 km.2).sum =
            ∑ k ∈ Finset.range (nx + 2), ∑ m ∈ Finset.range (ny + 2), F k m := by
        have hlist_range (M : Nat) (G : Nat → ℝ) :
            ((List.range M).map G).sum = ∑ i ∈ Finset.range M, G i := by
          induction M with
          | zero => simp
          | succ m' ih => simp [List.range_succ, Finset.sum_range_succ, ih]
        have hflat (M My : Nat) :
            (((List.range M).flatMap fun k => (List.range My).map fun m => (k, m)).map
              fun km => F km.1 km.2).sum =
            ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range My, F k m := by
          induction M with
          | zero => simp
          | succ m' ih =>
            rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
              Finset.sum_range_succ, ih]
            congr 1
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]
            exact hlist_range My (F m')
        exact hflat (nx + 2) (ny + 2)
      rw [hgrid_sum (fun k m => (termKM (k, m)).getD idx 0)]
      simp_rw [hget]
      -- Factor out the 4 corner terms `(r, s) ∈ {0,1} × {0,1}`!
      have hcorner (r_s : List S) (rx sy : Nat) (hrx : rx ≤ 1) (hsy : sy ≤ 1) :
          ∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + rx) t * bernB (ny + 1) (m + sy) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h rx nx) p.1) k : ℝ)).sum =
          Cx * Cy * ((if rx = 0 then 1 - t else t) * (if sy = 0 then 1 - u else u)) *
            (e.map fun p =>
              v ^ p.1 * (p.2.map fun q =>
                w ^ q.1 * (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum).sum := by
        -- Swap `∑ k, ∑ m` inside `e.map ... .sum` and `p.2.map ... .sum`!
        have hlist_sum {α : Type} (S_fin : Finset Nat) (l : List α) (g : Nat → α → ℝ) :
            ∑ i ∈ S_fin, (l.map fun x => g i x).sum = (l.map fun x => ∑ i ∈ S_fin, g i x).sum := by
          induction l with
          | nil => simp
          | cons a rest ih => simp [Finset.sum_add_distrib, ih]
        have hlist_mul {α : Type} (C : ℝ) (l : List α) (g : α → ℝ) :
            C * (l.map g).sum = (l.map fun x => C * g x).sum := by
          induction l with
          | nil => simp
          | cons a rest ih => simp [mul_add, ih]
        rw [hlist_mul]
        -- Pull `bernB` inside `e.map`!
        have hstep1 : ∀ k ∈ Finset.range (nx + 1), ∀ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + rx) t * bernB (ny + 1) (m + sy) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h rx nx) p.1) k : ℝ)).sum =
            (e.map fun p =>
              (bernB (nx + 1) (k + rx) t * (nthNat (nthListNat (axisNat N a h rx nx) p.1) k : ℝ)) *
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (bernB (ny + 1) (m + sy) u * (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ))).sum).sum := by
          intro k _ m _
          rw [hlist_mul]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          have := hlist_mul (bernB (ny + 1) (m + sy) u) p.2
            (fun q => (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
              (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ))
          have h1 : (p.2.map fun q =>
              (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                (bernB (ny + 1) (m + sy) u * (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ))).sum =
              bernB (ny + 1) (m + sy) u * (p.2.map fun q =>
                (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ)).sum := by
            rw [this]; congr 1
            refine List.map_congr_left fun q _ => by ring
          rw [h1]; ring
        trans ∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            (e.map fun p =>
              (bernB (nx + 1) (k + rx) t * (nthNat (nthListNat (axisNat N a h rx nx) p.1) k : ℝ)) *
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (bernB (ny + 1) (m + sy) u * (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ))).sum).sum
        · exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => hstep1 k hk m hm
        simp_rw [hlist_sum]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨hpx, hpq⟩ := he_deg p hp
        -- Factor the `(k, m)` product sum!
        have hkm_fact :
            ∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
              (bernB (nx + 1) (k + rx) t * (nthNat (nthListNat (axisNat N a h rx nx) p.1) k : ℝ)) *
              (p.2.map fun q =>
                (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                  (bernB (ny + 1) (m + sy) u * (nthNat (nthListNat (axisNat N c h sy ny) q.1) m : ℝ))).sum =
            (∑ k ∈ Finset.range (nx + 1),
              (axisEntry N a h rx nx p.1 k : ℝ) * bernB (nx + 1) (k + rx) t) *
            (p.2.map fun q =>
              (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                ∑ m ∈ Finset.range (ny + 1),
                  (axisEntry N c h sy ny q.1 m : ℝ) * bernB (ny + 1) (m + sy) u).sum := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [nthNat_axisNat hpx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
          · rw [hlist_sum]
            congr 1
            refine List.map_congr_left fun q hq => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [nthNat_axisNat (hpq q hq) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; ring
        rw [hkm_fact]
        have hax := axisEntry_bernstein (N := N) (a := a) (h := h) hN hpx t
        have hXval : ∑ k ∈ Finset.range (nx + 1),
            (axisEntry N a h rx nx p.1 k : ℝ) * bernB (nx + 1) (k + rx) t =
            Cx * (if rx = 0 then 1 - t else t) * v ^ p.1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrx with rfl | rfl
          · simpa [Cx, v] using hax.1.symm
          · simpa [Cx, v] using hax.2.symm
        rw [hXval]
        have hYmap : (p.2.map fun q =>
            (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
              ∑ m ∈ Finset.range (ny + 1),
                (axisEntry N c h sy ny q.1 m : ℝ) * bernB (ny + 1) (m + sy) u).sum =
            Cy * (if sy = 0 then 1 - u else u) *
              (p.2.map fun q => w ^ q.1 * (q.2.map fun c => ((nthS r_s c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum := by
          rw [hlist_mul]
          congr 1
          refine List.map_congr_left fun q hq => ?_
          have hay := axisEntry_bernstein (N := N) (a := c) (h := h) hN (hpq q hq) u
          have hYval : ∑ m ∈ Finset.range (ny + 1),
              (axisEntry N c h sy ny q.1 m : ℝ) * bernB (ny + 1) (m + sy) u =
              Cy * (if sy = 0 then 1 - u else u) * w ^ q.1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsy with rfl | rfl
            · simpa [Cy, w] using hay.1.symm
            · simpa [Cy, w] using hay.2.symm
          rw [hYval]; ring
        rw [hYmap]; ring
      -- Split `∑_{k=0}^{nx+1} ∑_{m=0}^{ny+1}` into the 4 shifted sums `(rx, sy) ∈ {0,1}²`!
      have hshift_sum (M : Nat) (F0 F1 : Nat → ℝ) :
          ∑ k ∈ Finset.range (M + 2), ((if k ≤ M then F0 k else 0) + (if 1 ≤ k then F1 (k - 1) else 0)) =
          (∑ k ∈ Finset.range (M + 1), F0 k) + (∑ k ∈ Finset.range (M + 1), F1 k) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun k hk => if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        · rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun k _ => by simp
      -- Apply `hshift_sum` on `m` and then on `k`!
      have h4split :
          ∑ k ∈ Finset.range (nx + 2), ∑ m ∈ Finset.range (ny + 2),
            bernB (nx + 1) k t * bernB (ny + 1) m u *
              ((if k ≤ nx then
                  (if m ≤ ny then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                  else 0) +
                  (if 1 ≤ m then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                  else 0)
                else 0) +
               (if 1 ≤ k then
                  (if m ≤ ny then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                  else 0) +
                  (if 1 ≤ m then
                    (e.map fun p =>
                      (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                  else 0)
                else 0)) =
          (∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + 0) t * bernB (ny + 1) (m + 0) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
          (∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + 0) t * bernB (ny + 1) (m + 1) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
          ((∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + 1) t * bernB (ny + 1) (m + 0) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 1 nx) p.1) k : ℝ)).sum) +
           (∑ k ∈ Finset.range (nx + 1), ∑ m ∈ Finset.range (ny + 1),
            bernB (nx + 1) (k + 1) t * bernB (ny + 1) (m + 1) u *
              (e.map fun p =>
                (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 1 nx) p.1) k : ℝ)).sum)) := by
        have hinner (k : Nat) :
            ∑ m ∈ Finset.range (ny + 2),
              bernB (nx + 1) k t * bernB (ny + 1) m u *
                ((if k ≤ nx then
                    (if m ≤ ny then
                      (e.map fun p =>
                        (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                    else 0) +
                    (if 1 ≤ m then
                      (e.map fun p =>
                        (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum
                    else 0)
                  else 0) +
                 (if 1 ≤ k then
                    (if m ≤ ny then
                      (e.map fun p =>
                        (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                    else 0) +
                    (if 1 ≤ m then
                      (e.map fun p =>
                        (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum
                    else 0)
                  else 0)) =
            (if k ≤ nx then
              (∑ m ∈ Finset.range (ny + 1),
                bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p =>
                    (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
              (∑ m ∈ Finset.range (ny + 1),
                bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                  (e.map fun p =>
                    (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum)
            else 0) +
            (if 1 ≤ k then
              (∑ m ∈ Finset.range (ny + 1),
                bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p =>
                    (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum) +
              (∑ m ∈ Finset.range (ny + 1),
                bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                  (e.map fun p =>
                    (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum)
            else 0) := by
          have hstep_m (m : Nat) :
              bernB (nx + 1) k t * bernB (ny + 1) m u *
                ((if k ≤ nx then
                    (if m ≤ ny then
                      (e.map fun p => (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0) +
                    (if 1 ≤ m then
                      (e.map fun p => (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0)
                  else 0) +
                 (if 1 ≤ k then
                    (if m ≤ ny then
                      (e.map fun p => (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0) +
                    (if 1 ≤ m then
                      (e.map fun p => (p.2.map fun q =>
                        (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0)
                  else 0)) =
              (if k ≤ nx then
                (if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0) +
                (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0)
              else 0) +
              (if 1 ≤ k then
                (if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0) +
                (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0)
              else 0) := by split_ifs <;> ring
          simp_rw [hstep_m, Finset.sum_add_distrib]
          congr 1
          · by_cases hk : k ≤ nx
            · simp only [hk, ↓reduceIte]
              have hrewrite :
                  ∑ m ∈ Finset.range (ny + 2),
                    ((if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0) +
                     (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0)) =
                  ∑ m ∈ Finset.range (ny + 2),
                    ((if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0) +
                     (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) (m - 1 + 1) u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum else 0)) :=
                Finset.sum_congr rfl fun m _ => by
                  congr 1; by_cases hm : 1 ≤ m
                  · rw [if_pos hm, if_pos hm, Nat.sub_add_cancel hm]
                  · rw [if_neg hm, if_neg hm]
              rw [hrewrite]
              exact hshift_sum ny
                (fun m => bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum)
                (fun m => bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum)
            · simp [hk]
          · by_cases hk : 1 ≤ k
            · simp only [hk, ↓reduceIte]
              have hrewrite :
                  ∑ m ∈ Finset.range (ny + 2),
                    ((if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0) +
                     (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0)) =
                  ∑ m ∈ Finset.range (ny + 2),
                    ((if m ≤ ny then bernB (nx + 1) k t * bernB (ny + 1) m u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0) +
                     (if 1 ≤ m then bernB (nx + 1) k t * bernB (ny + 1) (m - 1 + 1) u *
                        (e.map fun p => (p.2.map fun q =>
                          (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                            (nthNat (nthListNat (axisNat N c h 1 ny) q.1) (m - 1) : ℝ)).sum *
                          (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum else 0)) :=
                Finset.sum_congr rfl fun m _ => by
                  congr 1; by_cases hm : 1 ≤ m
                  · rw [if_pos hm, if_pos hm, Nat.sub_add_cancel hm]
                  · rw [if_neg hm, if_neg hm]
              rw [hrewrite]
              exact hshift_sum ny
                (fun m => bernB (nx + 1) k t * bernB (ny + 1) m u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum)
                (fun m => bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                  (e.map fun p => (p.2.map fun q =>
                    (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum)
            · simp [hk]
        simp_rw [hinner]
        have hrew_k :
            ∑ k ∈ Finset.range (nx + 2),
              ((if k ≤ nx then
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) m u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum)
              else 0) +
              (if 1 ≤ k then
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) m u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum) +
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum)
              else 0)) =
            ∑ k ∈ Finset.range (nx + 2),
              ((if k ≤ nx then
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) m u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum)
              else 0) +
              (if 1 ≤ k then
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) (k - 1 + 1) t * bernB (ny + 1) m u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum) +
                (∑ m ∈ Finset.range (ny + 1),
                  bernB (nx + 1) (k - 1 + 1) t * bernB (ny + 1) (m + 1) u *
                    (e.map fun p => (p.2.map fun q =>
                      (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                        (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                      (nthNat (nthListNat (axisNat N a h 1 nx) p.1) (k - 1) : ℝ)).sum)
              else 0)) :=
          Finset.sum_congr rfl fun k _ => by
            congr 1; by_cases hk : 1 ≤ k
            · rw [if_pos hk, if_pos hk, Nat.sub_add_cancel hk]
            · rw [if_neg hk, if_neg hk]
        rw [hrew_k]
        have houter := hshift_sum nx
          (fun k =>
            (∑ m ∈ Finset.range (ny + 1),
              bernB (nx + 1) k t * bernB (ny + 1) m u *
                (e.map fun p => (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum) +
            (∑ m ∈ Finset.range (ny + 1),
              bernB (nx + 1) k t * bernB (ny + 1) (m + 1) u *
                (e.map fun p => (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 0 nx) p.1) k : ℝ)).sum))
          (fun k =>
            (∑ m ∈ Finset.range (ny + 1),
              bernB (nx + 1) (k + 1) t * bernB (ny + 1) m u *
                (e.map fun p => (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 0 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 1 nx) p.1) k : ℝ)).sum) +
            (∑ m ∈ Finset.range (ny + 1),
              bernB (nx + 1) (k + 1) t * bernB (ny + 1) (m + 1) u *
                (e.map fun p => (p.2.map fun q =>
                  (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum *
                    (nthNat (nthListNat (axisNat N c h 1 ny) q.1) m : ℝ)).sum *
                  (nthNat (nthListNat (axisNat N a h 1 nx) p.1) k : ℝ)).sum))
        rw [houter, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Nat.add_zero]
      rw [h4split, hcorner r00 0 0 (by omega) (by omega), hcorner r01 0 1 (by omega) (by omega),
        hcorner r10 1 0 (by omega) (by omega), hcorner r11 1 1 (by omega) (by omega)]
      simp only [↓reduceIte, one_ne_zero]
      -- Combine the 4 corner bilinearly-weighted evaluations into `evalEntriesReal (rInterp ...)`!
      have hlin (e' : List (Nat × List (Nat × List (Nat × S)))) :
          Cx * Cy * ((1 - t) * (1 - u)) *
            (e'.map fun p => v ^ p.1 * (p.2.map fun q => w ^ q.1 *
              (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum).sum +
          Cx * Cy * ((1 - t) * u) *
            (e'.map fun p => v ^ p.1 * (p.2.map fun q => w ^ q.1 *
              (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum).sum +
          (Cx * Cy * (t * (1 - u)) *
            (e'.map fun p => v ^ p.1 * (p.2.map fun q => w ^ q.1 *
              (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum).sum +
           Cx * Cy * (t * u) *
            (e'.map fun p => v ^ p.1 * (p.2.map fun q => w ^ q.1 *
              (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum).sum) =
          Cx * Cy *
            (e'.map fun p => v ^ p.1 * (p.2.map fun q => w ^ q.1 *
              (q.2.map fun c => rInterp r00 r01 r10 r11 t u c.1 * (c.2.toInt : ℝ)).sum).sum).sum := by
        induction e' with
        | nil => simp
        | cons p rest ihp =>
          simp only [List.map_cons, List.sum_cons]
          have hq : ∀ (js : List (Nat × List (Nat × S))),
              Cx * Cy * ((1 - t) * (1 - u)) * (v ^ p.1 * (js.map fun q => w ^ q.1 *
                (q.2.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum) +
              Cx * Cy * ((1 - t) * u) * (v ^ p.1 * (js.map fun q => w ^ q.1 *
                (q.2.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum) +
              (Cx * Cy * (t * (1 - u)) * (v ^ p.1 * (js.map fun q => w ^ q.1 *
                (q.2.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum) +
               Cx * Cy * (t * u) * (v ^ p.1 * (js.map fun q => w ^ q.1 *
                (q.2.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum).sum)) =
              Cx * Cy * (v ^ p.1 * (js.map fun q => w ^ q.1 *
                (q.2.map fun c => rInterp r00 r01 r10 r11 t u c.1 * (c.2.toInt : ℝ)).sum).sum) := by
            intro js
            induction js with
            | nil => simp
            | cons q qrest ihq =>
              simp only [List.map_cons, List.sum_cons]
              have hc : ∀ (cs : List (Nat × S)),
                  ((1 - t) * (1 - u)) * (cs.map fun c => ((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum +
                  ((1 - t) * u) * (cs.map fun c => ((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum +
                  (t * (1 - u)) * (cs.map fun c => ((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum +
                  (t * u) * (cs.map fun c => ((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)).sum =
                  (cs.map fun c => rInterp r00 r01 r10 r11 t u c.1 * (c.2.toInt : ℝ)).sum := by
                intro cs
                induction cs with
                | nil => simp
                | cons c crest ihc =>
                  simp only [List.map_cons, List.sum_cons]
                  have h0 : ((1 - t) * (1 - u)) * (((nthS r00 c.1).toInt : ℝ) * (c.2.toInt : ℝ)) +
                      ((1 - t) * u) * (((nthS r01 c.1).toInt : ℝ) * (c.2.toInt : ℝ)) +
                      (t * (1 - u)) * (((nthS r10 c.1).toInt : ℝ) * (c.2.toInt : ℝ)) +
                      (t * u) * (((nthS r11 c.1).toInt : ℝ) * (c.2.toInt : ℝ)) =
                      rInterp r00 r01 r10 r11 t u c.1 * (c.2.toInt : ℝ) := by
                    dsimp only [rInterp]; ring
                  linear_combination ihc + h0
              linear_combination ihq + Cx * Cy * v ^ p.1 * w ^ q.1 * hc q.2
          linear_combination ihp + hq p.2
      exact hlin e
    · have hlen1 : (sumListFin grid (dims.map fun d => d * (d + 1) / 2).sum termKM).length = entries.length := by
        rw [blocksPSDReal_length dims _ hsum_psd, hdim_len]
      have hlen2 : ((evalEntriesReal (rInterp r00 r01 r10 r11 t u) v w entries).map (fun val => (Cx * Cy) * val)).length =
          entries.length := by simp [evalEntriesReal]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  -- Divide out the positive scalar `Cx * Cy`!
  rw [hsum_eq] at hsum_psd
  have hinv := blocksPSDReal_smul ((Cx * Cy)⁻¹) (inv_nonneg.mpr hCxy_pos.le) dims _ hsum_psd
  have hcancel : ((evalEntriesReal (rInterp r00 r01 r10 r11 t u) v w entries).map (fun val => (Cx * Cy) * val)).map
      ((Cx * Cy)⁻¹ * ·) = evalEntriesReal (rInterp r00 r01 r10 r11 t u) v w entries := by
    rw [List.map_map]
    exact List.map_id'' (fun val => by
      simp only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hCxy_pos.ne', one_mul]) _
  rwa [hcancel] at hinv

#print axioms S.toOffNatChecked_sound
#print axioms checkMatNat_psd
#print axioms flatToUpperChecked_psd
#print axioms blocksPD_sound
#print axioms axisEntry_bernstein
#print axioms sectionOK_psd

end Qutrit.BernsteinSoundness


