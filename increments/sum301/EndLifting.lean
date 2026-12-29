import BlockArithmetic
import Crossings
import NoTail

/-!
# Repeating an eventual nonzero terminal block
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Ends
open OMA.S_oeis_a301743
open Crossings

/-- An eventual last nonzero digit at a fixed place propagates
backwards within every sufficiently large term by guarded cuts. -/
theorem lift_terminal {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    {b r t d : ℕ} (base : b = 10^(t+1)) (res : r=10^t*d)
    (hd : 0 < d) (hd' : d < 10) (ending : ∃ M, ∀ i ≥ M, a i % b = r)
    (k : ℕ) : ∃ N, ∀ i ≥ N, b^k ∣ (b-1)*a i+r := by
  have hb : 1 < b := by rw [base]; exact Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨M,hM⟩ := ending
  induction k with
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    let H := (Finset.range N).sup a
    obtain ⟨K,hK⟩ := late_large ha.2.1 (b*(H+1))
    refine ⟨K+M+s,?_⟩
    intro i hi
    let q := a i / b
    have hq : H+1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by
      rw [Nat.mul_comm];exact hK i (by omega))
    have eq : r+b*q = a i := by
      rw [←hM i (by omega)]
      exact Nat.mod_add_div _ _
    have ex : a i = 10^t*(d+10*q) := by
      rw [←eq,base,res,pow_succ]
      ring
    obtain ⟨j,_,he⟩ := cut_quotient cut (i:=i) (by omega) ex
      (by omega) (by omega)
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd', Nat.zero_add] at he
    have hj : N ≤ j := by
      by_contra! h
      have hle : a j ≤ H := Finset.le_sup (f:=a) (Finset.mem_range.mpr h)
      omega
    rw [←eq,shift_identity hb,←he,pow_succ']
    exact Nat.mul_dvd_mul_left _ (hN j hj)

/-- Appending a complete term respects the weighted congruence. -/
theorem at_term {a : ℕ → ℕ} {b r t i k : ℕ} (base : b=10^(t+1))
    (hr : 10^t ≤ r) (hl : r < b) (h : b^k ∣ (b-1)*a i+r) :
    b^k ∣ (b-1)*V (digitStr a (i+1))+r := by
  have hv : b^k ∣ 10^(D (a i)).length := by simpa only [D,List.length_reverse] using width_divides base hr hl h
  rw [last, Nat.mul_add, Nat.add_right_comm]
  exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hv _) _)

/-- A congruence at two neighboring terms also holds on the sum stream.
The second term alone is large enough to carry all k places. -/
theorem sum_congruence {a : ℕ → ℕ} {b r t i k : ℕ} (base : b=10^(t+1))
    (hr : 10^t ≤ r) (hl : r < b) (next : b^k ∣ (b-1)*a (i+1)+r) :
    b^k ∣ (b-1)*V (digitStr (sums a) (i+1)) + 2*r ↔
    b^k ∣ (b-1)*a i + r := by
  have hle : (D (a (i+1))).length ≤ (D (sums a i)).length :=
    len_mono (Nat.le_add_left _ _)
  have hv : b^k ∣ 10^(D (sums a i)).length :=
    (width_divides base hr hl next).trans (Nat.pow_dvd_pow 10 (by simpa only [D,List.length_reverse] using hle))
  rw [last, show (b-1)*(sums a i + 10^(D (sums a i)).length*V (digitStr (sums a) i)) + 2*r =
      ((b-1)*a i+r) + ((b-1)*a (i+1)+r) +
      (b-1)*(10^(D (sums a i)).length*V (digitStr (sums a) i)) by unfold sums;ring]
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hv _) _)).symm.trans
    (Nat.dvd_add_iff_left next).symm

/-- At a late sum boundary take the incomplete prefix of the term
containing that boundary, interpreted as zero in the aligned case. -/
theorem cut_value {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    {i : ℕ} (hi : s ≤ i)
    (ahead : (digitStr a (i+1)).length < (digitStr (sums a) (i+1)).length) :
    ∃ j ≥ i, ∃ p, (p=0 ∨ ∃ l, a l=p) ∧
    V (digitStr (sums a) (i+1)) = p + 10^(D p).length * V (digitStr a (j+1)) := by
  obtain ⟨j,hj,w,d,v,hd,hs,he⟩ := locate ha ahead
  cases j with
  | zero => omega
  | succ j =>
    have norm : D (V w) = w := by
      have valid : ∀ x ∈ w, x < 10 := by
        intro x hx
        have h : x ∈ D (a (j+1)) := by rw [he]; exact List.mem_append_left _ hx
        exact Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp h)
      have nz : ∀ u, w ≠ 0::u := by
        intro u e
        obtain ⟨b,t,hb,hn⟩ := starts (ha.1 (j+1))
        rw [he,e] at hb
        exact hn (List.cons.inj hb).1.symm
      unfold D V
      rw [Nat.digits_ofDigits 10 (by decide) _ (fun v h => valid _ (List.mem_reverse.mp h)) ?_,
        List.reverse_reverse]
      intro hn
      cases w with
      | nil => simp at hn
      | cons x l =>
        have h : x ≠ 0 := fun e => nz _ (by rw [e])
        rw [List.getLast_eq_head_reverse hn]
        simpa using h
    refine ⟨j,by omega,V w,?_,by rw [hs,concat,norm]⟩
    rcases Nat.eq_zero_or_pos (V w) with hz|hz
    · exact Or.inl hz
    · have hh : D (a (j+1)) = D (V w) ++ d::v := by rw [norm,he]
      obtain ⟨l,_,hl⟩ := cut (j+1) (by omega) _ _ _ hz hd hh
      exact Or.inr ⟨l,hl⟩

end Sum301.Ends
