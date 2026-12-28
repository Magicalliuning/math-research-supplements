import YangMillsCoarseBands
import YangMillsPlaquettePhase

namespace YangMillsNeutralBand

/-- Extract the half-step state norm from a reflected three-step sandwich.
Here P is the input band and T=S*S is the physical transfer. -/
theorem positive_middle {A : Type*} [CStarAlgebra A] (S T W P : A)
    (hs : star S=S) (hp : star P=P) (ht : S*S=T) :
    ‖S*W*P‖^2 = ‖P*(star W*T*W)*P‖ := by
  rw [sq,← CStarRing.norm_star_mul_self]
  congr 1
  rw [star_mul,star_mul,hp,hs]
  rw [← ht]
  simp only [mul_assoc]

theorem half_step_bound {A : Type*} [CStarAlgebra A] (S T W P U V : A) {b ε : ℝ}
    (hs : star S=S) (hp : star P=P) (ht : S*S=T)
    (hl : P=U*T) (hr : P=T*V) (hU : ‖U‖ ≤ b) (hV : ‖V‖ ≤ b)
    (he : 0 ≤ ε) (sandwich : ‖T*(star W*T*W)*T‖ ≤ ε^2) :
    ‖S*W*P‖ ≤ b*ε := by
  have hb := (norm_nonneg U).trans hU
  have h := YangMillsCoarseBands.two_bands T (star W*T*W) P P U V hU hV hl hr sandwich
  rw [← positive_middle S T W P hs hp ht] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb he)).mp (by nlinarith)

/-- Probability remaining above a cutoff after a norm-preserving insertion.
The projection and its complement act on the same output state. -/
theorem excited_weight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v lo hi : H) {ε : ℝ} (split : lo+hi=v) (orth : inner ℂ lo hi=0)
    (unit : ‖v‖=1) (bound : ‖lo‖ ≤ ε) : 1-ε^2 ≤ ‖hi‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero lo hi orth
  rw [split,unit] at h
  have sq := mul_self_le_mul_self (norm_nonneg lo) bound
  nlinarith

end YangMillsNeutralBand
