import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace ColumnDrop
open Polynomial

theorem bigChoose {d n : ℕ} (hd : 0 < d) (hn : d < n) : 1 < n.choose d := by
  cases d with
  | zero => omega
  | succ k =>
    have h := Nat.choose_le_choose (k+1) (show k+2 ≤ n by omega)
    rw [Nat.choose_succ_succ, Nat.choose_self] at h
    have hp : 0 < (k+1).choose k := Nat.choose_pos (by omega)
    omega

variable {K : Type*} [Field K]

theorem jetAtZero (Q : K[X]) (i : ℕ) :
    eval 0 (hasseDeriv i Q) = Q.coeff i := by
  rw [← coeff_zero_eq_eval_zero,hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul]

theorem dropToSmaller [CharZero K] {n d : ℕ} (Q : K[X]) (hd : 0 < d) (hn : d < n)
    (hdeg : Q.natDegree = d) (hlc : Q.leadingCoeff = (n.choose d : K))
    (h0 : eval 0 Q = 0) (h1 : eval 1 Q = 1)
    (hh : ∀ i < d, Q.coeff i ≠ 0 →
      ∃ t, eval t Q = 0 ∧ eval t (hasseDeriv i Q) = 0) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = d ∧
      (∀ i < d, ∃ t, eval t P = 0 ∧ eval t (hasseDeriv i P) = 0) ∧
      (∀ t : K, P ≠ (X-C t)^d) := by
  have hne : Q ≠ 0 := by
    intro h
    rw [h,eval_zero] at h1
    exact zero_ne_one h1
  have hnz := inv_ne_zero (leadingCoeff_ne_zero.mpr hne)
  refine ⟨C Q.leadingCoeff⁻¹ * Q, ?_, (natDegree_C_mul hnz).trans hdeg, ?_, ?_⟩
  · rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hne
  · intro i hi
    have hr : ∃ t, eval t Q = 0 ∧ eval t (hasseDeriv i Q) = 0 := by
      by_cases h : Q.coeff i = 0
      · exact ⟨0,h0,(jetAtZero Q i).trans h⟩
      exact hh i hi h
    obtain ⟨t,ht,hj⟩ := hr
    refine ⟨t, ?_, ?_⟩
    · rw [eval_mul,ht,mul_zero]
    · rw [C_mul',map_smul,smul_eq_C_mul,eval_mul,hj,mul_zero]
  · intro t heq
    have hz := congrArg (eval (0 : K)) heq
    rw [eval_mul,h0,mul_zero,eval_pow,eval_sub,eval_X,eval_C,zero_sub] at hz
    have ht : -t = 0 := (pow_eq_zero_iff hd.ne').mp hz.symm
    have ht0 : t = 0 := neg_eq_zero.mp ht
    have hu := congrArg (eval (1 : K)) heq
    rw [eval_mul,eval_C,h1,mul_one,eval_pow,eval_sub,eval_X,eval_C,
        ht0,sub_zero,one_pow] at hu
    have hc : Q.leadingCoeff = 1 := inv_eq_one.mp hu
    rw [hlc] at hc
    exact (Nat.cast_ne_one.mpr (ne_of_gt (bigChoose hd hn))) hc

theorem higherCarry {a e d n q r : ℕ} (ha : a ≤ e) (he : e ≤ d)
    (hd : d < q) (hq : q ∣ r) (hit : n % q < a) :
    n % r < e ↔ n % r < a := by
  constructor
  · intro h
    have hq' : n % r < q := by omega
    have hrem : n % r = n % q := by
      rw [← Nat.mod_eq_of_lt hq', Nat.mod_mod_of_dvd _ hq]
    exact hrem ▸ hit
  · omega

theorem activeJet (a b c L q t U : ℚ)
    (hq : 0 ≤ q) (h1 : q ≤ 1) (ha : a ≤ c+L) (hb : b ≤ c+L)
    (ht : c ≤ t) : q*a-L-U ≤ t-b+q*b-U := by
  have hr := mul_le_mul_of_nonneg_left ha hq
  have hs := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)
  linarith

theorem shiftLoss (q a L b g delta l T U : ℚ) (h : q*a-L ≤ g*delta)
    (ht : 0 ≤ T) (hg : g ≤ l) (hu : 0 ≤ U)
    (hb : g*(delta-T) ≤ b) : q*a-L-U-l*T ≤ b := by
  have hs := mul_le_mul_of_nonneg_right hg ht
  linarith

theorem termCost (e d f s T : ℚ) (hf : f ≤ e) (hd : d ≤ s) (ht : 0 ≤ T) :
    (d-e)*T ≤ (s-f)*T := by
  exact mul_le_mul_of_nonneg_right (by linarith) ht

end ColumnDrop
#print axioms ColumnDrop.bigChoose
#print axioms ColumnDrop.jetAtZero
#print axioms ColumnDrop.dropToSmaller
#print axioms ColumnDrop.higherCarry
#print axioms ColumnDrop.activeJet
#print axioms ColumnDrop.shiftLoss
#print axioms ColumnDrop.termCost
