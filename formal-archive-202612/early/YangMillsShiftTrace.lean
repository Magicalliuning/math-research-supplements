import Mathlib.Tactic

/-! Finite joint eigenvalue lists of a positive transfer and a commuting shift.
The auxiliary trace time and the original physical periodic reading are distinct. -/
namespace YangMillsShiftTrace
open scoped BigOperators
noncomputable section

/-- h_i are n-step eigenvalues after vacuum normalization, b_i spatial
stencil eigenvalues. A vacuum mode has h_i=1 and peak=max b_i h_i. -/
theorem auxiliary_trace {ι : Type*} [Fintype ι] (M : ℕ) (h b : ι → ℝ)
    (hn : ∀ i, 0 ≤ h i) (hu : ∀ i, h i ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (iv ip : ι) (vac : h iv = 1) (peak : ∀ i, b i*h i ≤ b ip*h ip) :
    (b ip*h ip)^M / Fintype.card ι ≤
      (∑ i, (b i*h i)^M)/(∑ i, (h i)^M) ∧
    (∑ i, (b i*h i)^M)/(∑ i, (h i)^M) ≤ Fintype.card ι * (b ip*h ip)^M := by
  have h1 : 1 ≤ ∑ i, (h i)^M := by
    calc
      _ = h iv^M := by rw [vac,one_pow]
      _ ≤ _ := Finset.single_le_sum (fun i _ => pow_nonneg (hn i) _) (Finset.mem_univ iv)
  have hc : (∑ i, (h i)^M) ≤ (Fintype.card ι : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_one₀ (hn i) (hu i) (n := M))
  have hp (i : ι) : 0 ≤ (b i*h i)^M := pow_nonneg (mul_nonneg (hb i) (hn i)) _
  have lower := Finset.single_le_sum (f := fun i => (b i*h i)^M) (fun i _ => hp i) (Finset.mem_univ ip)
  have upper : (∑ i, (b i*h i)^M) ≤ Fintype.card ι * (b ip*h ip)^M := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀
      (mul_nonneg (hb i) (hn i)) (peak i) M)
  have hd : 0 < ∑ i, (h i)^M := by linarith
  exact ⟨(div_le_div_of_nonneg_left (hp ip) hd hc).trans (div_le_div_of_nonneg_right lower hd.le),
    (div_le_self (Finset.sum_nonneg (fun i _ => hp i)) h1).trans upper⟩

/-- For X=|j><i|, the finite-period OS ratio reads an eigenvalue quotient.
The scalar a labels the positive initial thermal eigenvalue, c the final one. -/
theorem thermal_ratio {a c b : ℝ} (ha : 0 < a) (P n : ℕ) (hn : n ≤ P) :
    a^(P-n)*c^n*b/a^P = (c/a)^n*b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left,pow_add,div_pow]
  field_simp

/-- A thermal transition from a small eigenvalue to the vacuum can exceed
the spatial stencil bound for the vacuum-normalized one-step transfer. -/
theorem reversed_transition (P : ℕ) (hn : 1 ≤ P) :
    (1/2:ℝ)^(P-1)*1^1*2/(1/2:ℝ)^P = 4 := by
  rw [thermal_ratio (by norm_num : (0:ℝ) < 1/2) P 1 hn]
  norm_num
/-- One thermal column, before averaging over background modes. -/
theorem thermal_column {ι : Type*} [Fintype ι] (h b shifted x : ι → ℝ)
    {a c d : ℝ} (hn : ∀ j, 0 ≤ h j) (hu : ∀ j, h j ≤ 1)
    (hx : ∀ j, 0 ≤ x j) (hd : 0 ≤ d) (peak : ∀ j, h j*b j ≤ c)
    (phase : ∀ j, shifted j ≤ b j+d) :
    (∑ j, h j*shifted j*x j)-c*a*(∑ j, x j) ≤
      (c*(1-a)+d)*(∑ j, x j) := by
  have one (j) : h j*shifted j ≤ c+d := by
    have z := mul_le_mul_of_nonneg_left (phase j) (hn j)
    nlinarith [mul_le_mul_of_nonneg_right (hu j) hd, peak j]
  have z := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_right (one j) (hx j))
  rw [← Finset.mul_sum] at z
  linarith

end
end YangMillsShiftTrace

#print axioms YangMillsShiftTrace.auxiliary_trace
#print axioms YangMillsShiftTrace.thermal_ratio
#print axioms YangMillsShiftTrace.reversed_transition

#print axioms YangMillsShiftTrace.thermal_column
