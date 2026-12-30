import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Uniform comparison of the genuine transfer and its hard spatial compression. -/
namespace YangMillsHardTransfer

/-- A factor independent of the temporal extent disappears in the norm limit. -/
theorem remove_trace_prefactor {a b C : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, b^n ≤ C*a^n) : b ≤ a := by
  by_contra! hab
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div ha).mpr hab)
  rw [div_pow] at hn
  exact (not_lt_of_ge (h n)) ((lt_div_iff₀ (pow_pos ha n)).mp hn)

/-- No commutativity between the two normalized time evolutions is needed. -/
theorem power_distance {A : Type*} [NormedRing A] [NormOneClass A]
    (T U : A) (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖T^n-U^n‖ ≤ n*‖T-U‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ‖U^n‖ ≤ 1 := (norm_pow_le U n).trans (pow_le_one₀ (norm_nonneg U) hU)
    have he : T^(n+1)-U^(n+1) = (T^n-U^n)*T+U^n*(T-U) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]
      abel
    rw [he,Nat.cast_succ,add_mul,one_mul]
    calc
      _ ≤ ‖(T^n-U^n)*T‖+‖U^n*(T-U)‖ := norm_add_le _ _
      _ ≤ ‖T^n-U^n‖*‖T‖ + ‖U^n‖*‖T-U‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hT (norm_nonneg (T^n-U^n))
        have h₂ := mul_le_mul_of_nonneg_right hu (norm_nonneg (T-U))
        linarith

/-- Set X to the positive square root of the transfer, Q to the bad-slice
projection. Its sandwiched tail controls the amplitude of QX. -/
theorem cut_amplitude {A : Type*} [CStarAlgebra A] (X Q : A)
    (hX : star X=X) (hQ : star Q=Q) (hI : Q*Q=Q) :
    ‖Q*X‖^2 = ‖X*Q*X‖ := by
  rw [sq,← CStarRing.norm_star_mul_self]
  simp only [star_mul,hX,hQ]
  rw [mul_assoc X Q (Q*X),← mul_assoc Q Q X,hI,mul_assoc]

/-- With P the physical low-energy projection, write P = XY using the
inverse square root only on that spectral band. -/
theorem low_energy_projection {A : Type*} [CStarAlgebra A] (X Q P Y : A)
    (hX : star X=X) (hQ : star Q=Q) (hI : Q*Q=Q) (band : P=X*Y)
    {k loss : ℝ} (hy : ‖Y‖ ≤ k) (tail : ‖X*Q*X‖ ≤ loss) :
    ‖Q*P‖^2 ≤ loss*k^2 := by
  rw [band,← mul_assoc]
  have h := (norm_mul_le (Q*X) Y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  calc
    _ ≤ (‖Q*X‖*k)^2 := by simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h
    _ = ‖X*Q*X‖ * k^2 := by rw [mul_pow,cut_amplitude X Q hX hQ hI]
    _ ≤ _ := mul_le_mul_of_nonneg_right tail (sq_nonneg _)

/-- Same-Hilbert-space compression before vacuum normalization. -/
theorem actual_compression {A : Type*} [CStarAlgebra A] (X J Q : A)
    (hX : star X=X) (hQ : star Q=Q) (hJQ : J+Q=1)
    (hx : ‖X‖ ≤ 1) (hj : ‖J‖ ≤ 1) :
    ‖X*X - J*(X*X)*J‖ ≤ 2*‖Q*X‖ := by
  have h := congrArg (fun a : A => a*(X*X)) hJQ
  have k := congrArg (fun a : A => J*(X*X)*a) hJQ
  rw [add_mul,one_mul] at h
  rw [mul_add,mul_one] at k
  have he : X*X-J*(X*X)*J = (Q*X)*X + (J*X)*(X*Q) := by
    calc
      _ = (J*(X*X)+Q*(X*X))-J*(X*X)*J := congrArg (fun v => v-J*(X*X)*J) h.symm
      _ = (J*(X*X)*J+J*(X*X)*Q+Q*(X*X))-J*(X*X)*J :=
        congrArg (fun v => v+Q*(X*X)-J*(X*X)*J) k.symm
      _ = _ := by simp only [mul_assoc]; abel
  have hs : ‖X*Q‖ = ‖Q*X‖ := by
    rw [← norm_star (X*Q)]
    simp [hX,hQ]
  have hjx : ‖J*X‖ ≤ 1 := (norm_mul_le ..).trans (by simpa using mul_le_mul hj hx (norm_nonneg X) zero_le_one)
  rw [he]
  calc
    _ ≤ ‖(Q*X)*X‖ + ‖(J*X)*(X*Q)‖ := norm_add_le _ _
    _ ≤ ‖Q*X‖*‖X‖ + ‖J*X‖*‖X*Q‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ _ := by
      rw [hs]
      linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (Q*X)),
        mul_le_mul_of_nonneg_right hjx (norm_nonneg (Q*X))]

/-- Re-normalizing sorted eigenvalues to each operator's own Perron value
does not increase a uniform one-sided eigenvalue discrepancy. -/
theorem normalized_level {a b d e loss : ℝ} (hb : 0 ≤ b) (hub : b ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hd' : d ≤ loss) (he' : e ≤ loss)
    (id : a = (1-d)*b+e) : |a-b| ≤ loss := by
  rw [abs_le,id]
  constructor <;> nlinarith [mul_nonneg hd hb,mul_le_mul_of_nonneg_left hub hd]

end YangMillsHardTransfer
