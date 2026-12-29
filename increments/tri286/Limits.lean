import Rigidity

namespace Tri286
open Search OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

/-- An omitted *negative* column for 2 forces F(n)/n to converge to two. -/
theorem two_negative_limit {r : ℕ → ℕ} (hr : rays 2 r) (j : ℕ) (hj : 0 < j)
    (miss : ∀ i, r i ≠ i+j) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ n ≥ H, |(flux r 0 0 n:ℝ)-2*n| ≤ ε*n := by
  obtain ⟨K,hK⟩ := upper_missing r hr j 0 (by simpa using miss)
  obtain ⟨b,H,h⟩ := two_flux hr miss
  obtain ⟨B,P,hP⟩ := reverse_cut hr hj miss
  let δ := ε/(2*j)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have eδ : (j:ℝ)*δ = ε/2 := by
    have eq : δ*(2*j) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨D,hD⟩ := small_tilt r hr K hK δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((3*(j:ℝ)^2-b+j*D)/(ε/2))
  obtain ⟨M,hM⟩ := exists_nat_gt (((b:ℝ)+B+j*(δ*(2*j)+D))/(ε/2))
  refine ⟨H+P+N+M,fun n hn => ?_⟩
  have lo := negative_cut r hr j hj miss n
  have hi := hP n (by omega)
  rw [h n (by omega)] at lo hi
  have h₁ : 3*(j:ℝ)^2-b+j*D < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hN.trans_le (by exact_mod_cast (by omega : N≤n)))
  have h₂ : (b:ℝ)+B+j*(δ*(2*j)+D) < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hM.trans_le (by exact_mod_cast (by omega : M≤n)))
  have hj' := Nat.cast_nonneg (α:=ℝ) j
  have f := mul_le_mul_of_nonneg_left (abs_le.mp (hD n)).1 hj'
  have g := mul_le_mul_of_nonneg_left (abs_le.mp (hD (n+2*j))).2 hj'
  push_cast at g
  have e := congrArg (fun t : ℝ => t*n) eδ
  have low : (n:ℝ)+b+n ≤ (flux r 0 0 n:ℝ) - j*(tilt r n:ℝ) + 3*(j:ℝ)^2 := by
    exact_mod_cast lo
  have high : (flux r 0 0 n:ℝ) ≤ (n:ℝ)+b+n+j*(tilt r (n+2*j):ℝ)+B := by
    exact_mod_cast hi
  rw [abs_le]
  constructor <;> linarith

/-- Thus a subsequence separated from slope two in either direction
is sufficient for the occurrence of 2 in every strictly negative column. -/
theorem two_negative {r : ℕ → ℕ} (hr : rays 2 r)
    (escape : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, ε*n < |(flux r 0 0 n:ℝ)-2*n|)
    (c : ℤ) (hc : c<0) : ∃ n : ℕ, |c| ≤ n ∧ V n c=2 := by
  by_contra h
  have miss (i : ℕ) : r i ≠ i+(-c).toNat := by
    intro e
    exact h (occurs_at_Y r hr c i (by omega))
  obtain ⟨ε,he,a⟩ := escape
  obtain ⟨H,hH⟩ := two_negative_limit hr _ (by omega) miss ε he
  obtain ⟨n,hn,hh⟩ := a H
  exact (hH n hn).not_gt hh

end Tri286
