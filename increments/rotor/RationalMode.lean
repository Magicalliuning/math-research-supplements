import Extraction

/-!
An arithmetic angular test using only the actual final arrows.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual RotorOdometer RotorDepartures OMA.S_oeis_a402155

def arrow (n : ℕ) (p : Pt) :=
  if 1 ≤ p.2 then (st (stopTime n)).rot p else 0

lemma arrow_eq (n : ℕ) (p : Pt) : arrow n p = U n p % 4 := by
  by_cases hy : 1 ≤ p.2
  · rw [arrow,if_pos hy,phase_eq _ p (by omega),U,RotorCycles.row,if_pos hy]
  · simp [arrow,U,RotorCycles.row,hy]

def rationalCell (x y : ℤ) (a : ℕ) : ℚ :=
  let X := (x:ℚ)
  let Y := (y:ℚ)
  ((if a=1 ∨ a=2 then X^2-Y^2 else 0) +
    (if a=2 ∨ a=3 then 2*X*Y else 0)) / (X^2+Y^2)^2

def term (n : ℕ) (m : ℤ) (p : Pt) :=
  rationalCell (p.1-m) (p.2-1) (arrow n p)

def rationalMode (n : ℕ) (m : ℤ) := ∑ᶠ p : Pt, term n m p

lemma cast_term (n : ℕ) (m : ℤ) (p : Pt) :
    (term n m p:ℝ) = Real.pi * angular m (U n p) p := by
  have cancel (a b : ℝ) : Real.pi * (a / (Real.pi*b)) = a/b := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    calc
      _ = Real.pi * Real.pi⁻¹ * (a*b⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
  have h := Nat.mod_lt (U n p) (by decide : 0 < 4)
  simp only [term,arrow_eq,angular,tag,vert,horiz,rationalCell]
  interval_cases t : U n p % 4 <;>
    norm_num [mul_add,cancel,add_div]

theorem cast_mode (n : ℕ) (m : ℤ) : (rationalMode n m:ℝ) = Real.pi * mode n m := by
  obtain ⟨R,h⟩ := large n
  have b := h R le_rfl
  have in_R : rationalMode n m = ∑ p ∈ faces R, term n m p := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    have ne : U n p ≠ 0 := by
      intro z
      have e : term n m p = 0 := by norm_num [term,arrow_eq,z,rationalCell]
      exact hp e
    have := b.2 p ne
    change p ∈ faces R
    simp only [faces,mem_product,mem_Icc]
    omega
  rw [in_R,sum_mode b m,mul_sum,Rat.cast_sum]
  exact sum_congr rfl (fun p _ => cast_term n m p)

theorem arithmetic (n : ℕ) (m : ℤ) :
    |Real.pi*((c n m:ℝ)-n*q m) + rationalMode n m| ≤ Real.pi * 12500421 := by
  rw [cast_mode,← mul_add,abs_mul,abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (uniform n m) Real.pi_pos.le

theorem test_iff (m : ℤ) :
    (∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ)-n*q m| ≤ B) ↔
    (∃ D : ℕ, ∀ n : ℕ, |rationalMode n m| ≤ D) := by
  rw [at_site]
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨D,hD⟩ := exists_nat_gt (Real.pi * B)
    refine ⟨D,fun n => ?_⟩
    have z : |(rationalMode n m:ℝ)| ≤ (D:ℝ) := by
      rw [cast_mode,abs_mul,abs_of_pos Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left (h n) Real.pi_pos.le).trans hD.le
    exact_mod_cast z
  · rintro ⟨D,h⟩
    refine ⟨(D:ℝ)/Real.pi,fun n => ?_⟩
    have z : |(rationalMode n m:ℝ)| ≤ (D:ℝ) := by exact_mod_cast h n
    rw [cast_mode,abs_mul,abs_of_pos Real.pi_pos] at z
    rw [le_div_iff₀ Real.pi_pos,mul_comm]
    exact z

end RotorMode
end
#print axioms RotorMode.arrow_eq
#print axioms RotorMode.arithmetic
#print axioms RotorMode.test_iff
