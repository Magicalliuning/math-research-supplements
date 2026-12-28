import TwistSum
import Mathlib.Tactic.Ring

/-! The full matching cube, with integer weights. Each location contributes
the factor 4, 2 or 1, according to how many of its two excluded edges
are internal to a block. -/
namespace OMA.S_half_connected_spanning_subgraphs.CycleSwitch
open Finset

def sgn (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

def parity {h : ℕ} (w : Fin h → Bool) : ℤ := ∏ i, sgn (w i)

lemma parity_sq {h : ℕ} (w : Fin h → Bool) : parity w * parity w = 1 := by
  simp [parity,← Finset.prod_mul_distrib]

lemma parity_pm {h : ℕ} (w : Fin h → Bool) : parity w = 1 ∨ parity w = -1 := by
  have e : (parity w - 1) * (parity w + 1) = 0 := by
    nlinarith [parity_sq w]
  simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using e

theorem expand (h : ℕ) (f : Fin h → Bool → ℤ) :
    ∑ w : Fin h → Bool, parity w * ∏ i, f i (w i) =
        ∏ i, (f i false - f i true) := by
  induction h with
  | zero => simp [parity]
  | succ h ih =>
    rw [Twist.split_bits, Fin.prod_univ_succ]
    have hn (b : Bool) (w : Fin h → Bool) :
        parity (Fin.cons b w) * (∏ i, f i (Fin.cons b w i)) =
        sgn b * f 0 b * (parity w * ∏ i, f i.succ (w i)) := by
      simp only [parity,Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [hn,← mul_sum,ih (fun i => f i.succ),sgn,if_false,if_true,
      Bool.false_eq_true]
    ring

theorem parity_sum (k : ℕ) : ∑ w : Fin (k+1) → Bool, parity w = 0 := by
  simpa using expand (k+1) (fun _ _ => 1)

/-- If the two isomorphism classes are indexed by swap parity, all
partition terms can be factored before computing their difference. -/
theorem factor {ι : Type*} (s : Finset ι) (k : ℕ) (A B : ℤ)
    (weight : ι → ℤ) (f : ι → Fin (k+1) → Bool → ℤ)
    (he : ∀ w : Fin (k+1) → Bool,
       ∑ p ∈ s, weight p * ∏ i, f p i (w i) =
        if parity w = 1 then A else B) :
    2^k * (A - B) = ∑ p ∈ s, weight p * ∏ i, (f p i false - f p i true) := by
  let g := fun w : Fin (k+1) → Bool => if parity w = 1 then A else B
  have ht (w : Fin (k+1) → Bool) :
      2 * (parity w * g w) = (A+B) * parity w + (A-B) := by
    rcases parity_pm w with h | h <;> simp [g,h] <;> ring
  have hs : 2 * (∑ w, parity w * g w) = 2 * (2^k * (A-B)) := by
    rw [mul_sum]
    simp only [ht,sum_add_distrib,←mul_sum,parity_sum,mul_zero,zero_add,
      sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring
  have hsc : (∑ w, parity w * g w) = 2^k * (A-B) := by linarith
  rw [← hsc]
  unfold g
  simp only [← he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← expand (k+1) (f p), mul_sum]
  apply sum_congr rfl
  intro w _
  ring

#print axioms expand
#print axioms factor
end OMA.S_half_connected_spanning_subgraphs.CycleSwitch
