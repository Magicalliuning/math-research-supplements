import Cut

/-! Two one-sided tests on the same two sums over strictly negative columns.
The positive test needs only the first omitted nonnegative column. -/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

theorem left_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, 2*(n:ℤ) ≤ flux r 0 0 n - (J:ℤ)*tilt r n + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr J 0 (by simpa using miss)
  refine ⟨3*(J:ℤ)^2-z,H,fun n hn => ?_⟩
  have b := negative_cut r hr J hJ miss n
  rw [h n hn] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem right_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (miss : ∀ i, r i+C ≠ i) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, (n:ℤ) ≤ flux r 0 0 n + (C:ℤ)*tilt r n + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr 0 C (by simpa using miss)
  obtain ⟨D,K,hK⟩ := positive_cut r hr C prior
  refine ⟨D-z,H+K,fun n hn => ?_⟩
  have b := hK n (by omega)
  rw [h n (by omega)] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem cover_left {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ J : ℕ, 0 < J → ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n - (J:ℤ)*tilt r n + B < 2*(n:ℤ))
    (c : ℤ) (hc : c < 0) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  let J := (-c).toNat
  have hj : 0 < J := by dsimp [J]; omega
  by_contra h
  have miss (i : ℕ) : r i ≠ i+J := by
    intro e
    apply h
    apply occurs_at_Y r hr c i
    dsimp [J] at e
    omega
  obtain ⟨B,H,hb⟩ := left_obstruction r hr J hj miss
  obtain ⟨n,hn,e⟩ := test J hj B H
  exact (hb n hn).not_gt e

theorem cover_right {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ C : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n + (C:ℤ)*tilt r n + B < (n:ℤ))
    (c : ℤ) (hc : 0 ≤ c) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  classical
  have hits (C : ℕ) : ∃ i, r i+C=i := by
    induction C using Nat.strong_induction_on with
    | h C ih =>
      by_contra! miss
      obtain ⟨B,H,hb⟩ := right_obstruction r hr C miss ih
      obtain ⟨n,hn,e⟩ := test C B H
      exact (hb n hn).not_gt e
  obtain ⟨i,hi⟩ := hits c.toNat
  exact occurs_at_Y r hr c i (by omega)

/-- One test suffices for all columns, including both remaining cases of R1.H2.R1. -/
theorem uniform {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ L : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ))
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  rcases lt_or_ge c 0 with h|h
  · refine cover_left r hr ?_ c h
    intro J _ B H
    obtain ⟨n,hn,he⟩ := test J B H
    refine ⟨n,hn,?_⟩
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (tilt r n)) (Int.natCast_nonneg J),
      Int.natCast_nonneg n]
  refine cover_right r hr ?_ c h
  intro C B H
  obtain ⟨n,hn,he⟩ := test C B H
  refine ⟨n,hn,?_⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (tilt r n)) (Int.natCast_nonneg C)]

theorem surjective
    (test : ∀ k : ℕ, 0 < k →
      (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
      ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
      ∀ L : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
        flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ)) :
    OMA.R_oeis_a286297_R1.H2 := by
  apply OMA.R_oeis_a286297_R1_H2_R1.main
  · intro c _
    choose r hr using fun i => actual_left_rays i 1
    apply uniform r hr _ c
    exact test 1 (by omega) (by
      intro v hv
      rw [show v=0 by omega]
      exact all_zero_columns_Q) r hr
  · intro k hk ih c _ _
    choose r hr using fun i => actual_left_rays i k
    exact uniform r hr (test k (by omega) ih r hr) c

end Tri286
