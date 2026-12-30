import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-!
Ternary square shift. Two half-words, with the least significant digit first.
All the proof inputs below are arithmetic. No conjectural axiom or search table.
-/
namespace HalfRuns

def MirrorDigits (L X : ℕ) : Prop := ∀ t : ℕ, t ≤ L → 2 * (X % 3^t) < 3^t

def SFAWindow (L x y : ℕ) : Prop :=
  2*y^2 + 1 = 2*x^2 + 3^L ∧ 2*x^2 < 3^L ∧ 3^L ≤ 3*x^2

def SFAFirst (L X : ℕ) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i+1 < L ∧ X / 3^i % 3 = 2 ∧ MirrorDigits i X

def block (X s r : ℕ) : ℕ := X / 3^s % 3^r

def Same (h X s r : ℕ) : Prop := block X s r = block X (h+s) r

def Opp (h X s r : ℕ) : Prop :=
  2 * (block X s r + block X (h+s) r) + 1 = 3^r

theorem block_small {L X s r : ℕ} (hw : MirrorDigits L X) (hi : s+r ≤ L) :
    2 * block X s r < 3^r := by
  have h := hw (s+r) hi
  rw [pow_add] at h
  have hd := Nat.mod_add_div (X % (3^s * 3^r)) (3^s)
  rw [Nat.mod_mul_right_div_self] at hd
  unfold block
  by_contra! hn
  have hm := Nat.mul_le_mul_left (3^s) hn
  rw [← mul_assoc, mul_comm (3^s) 2, mul_assoc] at hm
  omega

theorem blocks_decomp (X s r : ℕ) :
    X = X % 3^s + 3^s * block X s r + (3^s * 3^r) * (X / 3^(s+r)) := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  unfold block
  calc
    X = X % 3^s + 3^s * (X / 3^s) := (Nat.mod_add_div _ _).symm
    _ = _ := by
      have h := Nat.mod_add_div (X / 3^s) (3^r)
      linear_combination (3^s) * h.symm

theorem mirror_iff {L X : ℕ} :
    MirrorDigits L X ↔ ∀ i < L, X / 3^i % 3 ≤ 1 := by
  constructor
  · intro h i hi
    have hb := block_small (s:=i) (r:=1) h hi
    simp only [block, pow_one] at hb
    omega
  · intro h t ht
    induction t with
    | zero => simp [Nat.mod_one]
    | succ t ih =>
      have h0 := ih (by omega)
      have h1 := h t ht
      have h2 := Nat.mod_add_div (X % (3^t * 3)) (3^t)
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h2
      have h3 := Nat.mul_le_mul_left (3^t) h1
      rw [pow_succ]
      omega

theorem window_bottom {L x y : ℕ} (hL : 0 < L) (hw : SFAWindow L x y) : 9 ∣ x^2 := by
  have he := hw.1
  have h3 : 3 ∣ 3^L := dvd_pow_self _ hL.ne'
  have hx : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
    have hb := Nat.mod_lt x (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases x % 3 <;> decide
  have hy : y^2 % 3 = 0 ∨ y^2 % 3 = 1 := by
    have hb := Nat.mod_lt y (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases y % 3 <;> decide
  have hx3 : x^2 % 3 = 0 := by omega
  have hd : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hx3)
  exact pow_dvd_pow_of_dvd hd 2

theorem window_first {L x y : ℕ} (hw : SFAWindow L x y) (h : ¬ MirrorDigits L (x^2)) :
    SFAFirst L (x^2) := by
  classical
  have hex : ∃ i, i < L ∧ x^2 / 3^i % 3 > 1 := by
    by_contra! hn
    exact h (mirror_iff.mpr hn)
  let i := Nat.find hex
  have hi : i < L ∧ x^2 / 3^i % 3 > 1 := Nat.find_spec hex
  have hb := Nat.mod_lt (x^2 / 3^i) (by decide : 0 < 3)
  have he : x^2 / 3^i % 3 = 2 := by omega
  have h9 := window_bottom (by omega) hw
  have hlo : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> norm_num at he <;> omega
  have hhi : i+1 < L := by
    by_contra! hn
    have hlt := hw.2.1
    rw [show L = i+1 by omega, pow_succ (3:ℕ) i] at hlt
    have hdiv := Nat.mod_add_div (x^2) (3^i)
    have htwo : 2 ≤ x^2 / 3^i := he.symm.le.trans (Nat.mod_le _ _)
    have hmul := Nat.mul_le_mul_left (3^i) htwo
    omega
  refine ⟨i,hlo,hhi,he,mirror_iff.mpr ?_⟩
  intro j hj
  have hn := Nat.find_min hex (show j < Nat.find hex from hj)
  exact le_of_not_gt (fun hgt => hn ⟨hj.trans hi.1,hgt⟩)
theorem two_chunks (X s r : ℕ) :
    X % 3^(s+r) = X % 3^s + 3^s * block X s r := by
  have he := Nat.mod_add_div (X % (3^s * 3^r)) (3^s)
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at he
  rw [pow_add]
  exact he.symm

theorem three_pow_odd (h : ℕ) : ∃ k : ℤ, (3:ℤ)^h = 2*k+1 := by
  induction h with
  | zero => exact ⟨0,by norm_num⟩
  | succ h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨3*k+1,by rw [pow_succ,hk]; ring⟩

theorem cast_coprime_cancel {a b : ℕ} {t : ℤ} (hc : a.Coprime b)
    (hd : (a:ℤ) ∣ (b:ℤ)*t) : (a:ℤ) ∣ t := by
  have h : a ∣ b*t.natAbs := by
    have hm := Int.dvd_natAbs.mpr hd
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hm
    exact Int.natCast_dvd_natCast.mp hm
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hc.dvd_of_dvd_mul_left h))

end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.block_small
#print axioms HalfRuns.blocks_decomp
#print axioms HalfRuns.mirror_iff
#print axioms HalfRuns.window_bottom
#print axioms HalfRuns.window_first
#print axioms HalfRuns.two_chunks
#print axioms HalfRuns.three_pow_odd
#print axioms HalfRuns.cast_coprime_cancel
