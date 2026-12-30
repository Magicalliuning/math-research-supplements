import Mathlib

namespace YangMillsMarkedCumulant
open Finset
noncomputable section

/-- Moment product indexed by an ordered allocation of the labelled insertions. -/
def momentProduct {m j : ℕ} (M : Finset (Fin m) → ℝ) (f : Fin m → Fin j) :=
  ∏ r, M (univ.filter fun i => f i = r)

/-- Ordered partitions of m indices, with the coefficient of the logarithm.
Permuting the j occupied boxes gives precisely the usual (j-1)! coefficient. -/
def joint (m : ℕ) (M : Finset (Fin m) → ℝ) : ℝ :=
  ∑ j ∈ range m, ((-1:ℝ)^j / (j+1)) *
    ∑ f : Fin m → Fin (j+1), if Function.Surjective f then momentProduct M f else 0

private theorem product_error {I : Type*} (s : Finset I) (u v : I → ℝ) {δ : ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (hd : ∀ i, |u i-v i| ≤ δ) :
    |(∏ i ∈ s, u i)-(∏ i ∈ s, v i)| ≤ s.card*δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have pb : |∏ x ∈ s, v x| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun x _ => hv x)
    let U := ∏ x ∈ s, u x
    let V := ∏ x ∈ s, v x
    change |u i*U-v i*V| ≤ _
    calc
      _ = |u i*(U-V)+(u i-v i)*V| := by congr 1; ring
      _ ≤ |u i| * |U-V| + |u i-v i| * |V| := by simpa only [abs_mul] using abs_add_le (u i*(U-V)) ((u i-v i)*V)
      _ ≤ 1*(s.card*δ)+δ*1 := add_le_add (mul_le_mul (hu i) ih (abs_nonneg _) zero_le_one)
        (mul_le_mul (hd i) pb (abs_nonneg _) ((abs_nonneg _).trans (hd i)))
      _ = _ := by push_cast; ring

theorem joint_lipschitz (m : ℕ) (M N : Finset (Fin m) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ s, |M s| ≤ 1) (hN : ∀ s, |N s| ≤ 1) (hd : ∀ s, |M s-N s| ≤ δ) :
    |joint m M-joint m N| ≤ (m:ℝ)^(m+1)*δ := by
  classical
  unfold joint
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ range m, (m:ℝ)^m*δ := by
      apply sum_le_sum
      intro j hj
      have hjm : j+1 ≤ m := mem_range.mp hj
      have jp : (0:ℝ) < j+1 := by positivity
      rw [← mul_sub,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos jp,← sum_sub_distrib]
      have summand (f : Fin m → Fin (j+1)) :
          |(if Function.Surjective f then momentProduct M f else 0)-
            (if Function.Surjective f then momentProduct N f else 0)| ≤ (j+1)*δ := by
        by_cases h : Function.Surjective f
        · simp only [if_pos h,momentProduct]
          simpa using product_error univ _ _ (fun r => hM (univ.filter fun i => f i=r))
            (fun r => hN (univ.filter fun i => f i=r)) (fun r => hd (univ.filter fun i => f i=r))
        · simp only [if_neg h,sub_zero,abs_zero]; positivity
      have b := (Finset.abs_sum_le_sum_abs _ (univ : Finset (Fin m → Fin (j+1)))).trans (Finset.sum_le_sum fun f _ => summand f)
      have bound : (1/((j:ℝ)+1)) * (((j:ℝ)+1)^m*((j+1)*δ)) = ((j:ℝ)+1)^m*δ := by
        field_simp
      have bb := b
      simp at bb
      rw [sum_sub_distrib]
      have power : ((j:ℝ)+1)^m ≤ (m:ℝ)^m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hjm) _
      exact (mul_le_mul_of_nonneg_left bb (by positivity) |>.trans_eq bound).trans
        (mul_le_mul_of_nonneg_right power hδ)
    _ = _ := by simp [pow_succ]; ring

end
end YangMillsMarkedCumulant
