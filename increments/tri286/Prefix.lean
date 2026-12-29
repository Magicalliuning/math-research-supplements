import Gate

/-! A finite prefix verifier, using a ray index first and the actual
row as the stored field. All tests below are proved by the Lean kernel. -/
namespace Tri286.Gate
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

def legal (T : ℕ → ℕ → ℕ) (v i t : ℕ) : Prop :=
  (∀ w < v, T w i ≠ t) ∧
    ∀ j < i, T v j ≠ t ∧ j+t ≠ i+T v j ∧ j+2*t ≠ i+2*T v j

instance (T : ℕ → ℕ → ℕ) (v i t : ℕ) : Decidable (legal T v i t) := by
  unfold legal
  infer_instance

def Verified (T : ℕ → ℕ → ℕ) (k n : ℕ) : Prop :=
  ∀ v < k, ∀ i < n, i ≤ 2*T v i ∧ ∀ t < T v i+1, i ≤ 2*t → (t=T v i ↔ legal T v i t)

instance (T : ℕ → ℕ → ℕ) (k n : ℕ) : Decidable (Verified T k n) := by
  unfold Verified
  infer_instance

lemma correct {T : ℕ → ℕ → ℕ} {k n : ℕ} (tab : Verified T k n)
    (R : ℕ → ℕ → ℕ) (hr : ∀ v i, i≤2*R v i ∧ a (R v i*R v i+i)=v)
    (v : ℕ) (hv : v < k) (i : ℕ) (hi : i < n) : R v i = T v i := by
  induction v using Nat.strong_induction_on generalizing i with
  | h v prev =>
    induction i using Nat.strong_induction_on with
    | h i earlier =>
      obtain ⟨hi',check⟩ := tab v hv i hi
      have allowed := (check (T v i) (by omega) hi').mp rfl
      have lower : v ≤ a (T v i*T v i+i) := by
        by_contra! h
        have hc := actual_left_injective (hr _ i).1 hi' ((hr _ i).2.trans (Eq.refl _))
        exact allowed.1 _ h ((prev _ h (by omega) i hi).symm.trans hc)
      rcases le_or_gt (R v i) (T v i) with h|h
      · apply (check (R v i) (by omega) (hr v i).1).mpr
        constructor
        · intro w hw e
          have eq := (prev w hw (by omega) i hi).trans e
          have := (hr w i).2
          rw [eq,(hr v i).2] at this
          omega
        intro j hj
        rw [← earlier j hj (by omega)]
        exact ⟨fun he => hj.ne (row_inj_Y _ (hr v) he),
          fun he => hj.ne (projection_inj_Y _ (hr v) _ _ (Or.inl he)),
          fun he => hj.ne (projection_inj_Y _ (hr v) _ _ (Or.inr he))⟩
      obtain ⟨j,hj,e⟩ := earlier_Y _ (hr v) (T v i) i hi' h lower
      have hji : j < i := by omega
      have b := allowed.2 j hji
      rw [← earlier j hji (by omega)] at b
      omega

def data : List (List ℕ) :=
  [[0, 2, 4, 6, 3, 9, 11, 13, 15, 5, 7, 19, 10],
   [1, 3, 5, 2, 4, 10, 12, 14, 16, 6, 8, 15, 21],
   [2, 1, 6, 4, 9, 8, 3, 5, 7, 15, 17, 20, 22],
   [3, 5, 1, 8, 6, 11, 4, 7, 9, 16, 18, 21, 23],
   [4, 6, 2, 5, 7, 3, 13, 8, 17, 19, 16, 22, 9],
   [5, 4, 3, 7, 2, 12, 6, 15, 10, 18, 9, 8, 24],
   [6, 8, 10, 3, 5, 7, 15, 4, 11, 13, 20, 9, 17],
   [7, 9, 11, 13, 8, 4, 17, 10, 5, 14, 22, 6, 18],
   [8, 7, 12, 10, 15, 5, 9, 11, 4, 21, 19, 16, 13],
   [9, 11, 7, 14, 10, 6, 5, 19, 8, 12, 23, 25, 16],
   [10, 12, 8, 11, 13, 17, 7, 6, 21, 9, 5, 14, 19],
   [11, 10, 9, 15, 12, 18, 8, 21, 6, 24, 14, 7, 28],
   [12, 14, 16, 9, 11, 13, 10, 18, 23, 7, 6, 27, 29],
   [13, 15, 17, 12, 14, 16, 18, 9, 24, 8, 10, 28, 6],
   [14, 13, 18, 16, 21, 20, 24, 12, 19, 10, 29, 17, 7],
   [15, 17, 13, 20, 16, 14, 19, 25, 12, 11, 24, 10, 8],
   [16, 18, 14, 17, 19, 15, 25, 20, 13, 27, 11, 31, 33]]

def sample (v i : ℕ) := ((data[v]?).getD [])[i]?.getD 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem sample_ok : Verified sample 17 13 := by decide +kernel

end Tri286.Gate
