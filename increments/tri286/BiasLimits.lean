import ParityBias

namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

variable {v : ℕ} {r : ℕ → ℕ}

/-- Under a single omission, inputs and opposite labels from the
strictly negative columns have combined density one within each parity.
The result only requires a linear upper bound on the fixed-cut flux. -/
theorem bias_sublinear (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (δ : ℝ) (hd : 0<δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(bias r w n:ℝ)| ≤ δ*n+D := by
  let ε := δ^2/2048
  have he : 0<ε := by dsimp [ε];positivity
  obtain ⟨B,hb⟩ := small_tilt r hr K upper ε he
  obtain ⟨A,ha,h⟩ := bias_control hr w bw phase K upper ε |B| he.le (abs_nonneg _) (fun n =>
    (le_abs_self _).trans ((hb n).trans (add_le_add le_rfl (le_abs_self B))))
  refine ⟨A/δ,fun n => ?_⟩
  have e : δ*(A/δ)=A := mul_div_cancel₀ _ hd.ne'
  have b := h n
  dsimp only [ε] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [b,mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (A/δ),
    congrArg (fun x : ℝ => x*n) e]

/-- Under two omissions the combined discrepancy in either parity has
square bounded by a constant times the cutoff, even for small cutoffs. -/
theorem bias_square (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (c d : ℤ) (ne : c≠d)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v)
    (md : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, (bias r w n:ℝ)^2 ≤ A*n := by
  obtain ⟨_,_,K,h⟩ := two_lines hr c d ne mc md
  have hk : (0:ℝ) ≤ K := by exact_mod_cast (abs_nonneg _).trans (h 0).1
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact mc (occurs_at_Y r hr c i (by omega))
  obtain ⟨L,hl⟩ := upper_missing r hr _ _ miss
  have b (n : ℕ) : (tilt r n:ℝ) ≤ 0*n+K := by
    rw [zero_mul,zero_add]
    exact_mod_cast (le_abs_self _).trans (h n).1
  simpa using bias_control hr w bw phase L hl 0 K le_rfl hk b

end Tri286.Transport
