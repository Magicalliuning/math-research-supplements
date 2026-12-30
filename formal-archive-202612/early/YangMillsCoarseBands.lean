import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Conditional Wilson kernel bounds on two adjacent slabs lift to actual
low-energy transfer matrix elements without imposing a ground-state weight. -/
namespace YangMillsCoarseBands

/-- U₁ and U₂ are inverse transfers restricted to two finite energy bands.
No commutation between the middle observable and either band is assumed. -/
theorem two_bands {A : Type*} [NormedRing A] (T F P₁ P₂ U₁ U₂ : A)
    {k₁ k₂ η : ℝ} (h₁ : ‖U₁‖ ≤ k₁) (h₂ : ‖U₂‖ ≤ k₂)
    (l : P₁=U₁*T) (r : P₂=T*U₂) (h : ‖T*F*T‖ ≤ η) :
    ‖P₁*F*P₂‖ ≤ k₁*η*k₂ := by
  have km := (norm_nonneg U₁).trans h₁
  have em := (norm_nonneg _).trans h
  rw [l,r,show U₁*T*F*(T*U₂)=U₁*(T*F*T)*U₂ by simp only [mul_assoc]]
  calc
    _ ≤ ‖U₁*(T*F*T)‖*‖U₂‖ := norm_mul_le .. 
    _ ≤ _ := mul_le_mul ((norm_mul_le ..).trans (mul_le_mul h₁ h (norm_nonneg _) km))
      h₂ (norm_nonneg _) (mul_nonneg km em)

/-- Vacuum subtraction after a coarse multiplication. Orthogonal projection P
onto any nonvacuum band kills the constant Haar component exactly. -/
theorem vacuum_subtraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P T U : V →L[ℝ] V) (x Ω : V) {b k η : ℝ}
    (h : P=U*T) (zero : P Ω=0) (bd : ‖U‖ ≤ k) (sm : ‖T (x-b • Ω)‖ ≤ η) :
    ‖P x‖ ≤ k*η := by
  have eqn : P x = U (T (x-b • Ω)) := by
    calc
      _ = P (x-b • Ω) := by simp [zero]
      _ = _ := by rw [h]; rfl
  rw [eqn]
  exact (U.le_opNorm _).trans (mul_le_mul bd sm (norm_nonneg _) ((norm_nonneg _).trans bd))

/-- Deleting the centered bare subspace from the transfer when its one-step
output has small norm. Both projection and transfer are self-adjoint. -/
theorem delete_bare {A : Type*} [CStarAlgebra A] (T B J : A)
    {η : ℝ} (ht : star T=T) (hb : star B=B) (hj : ‖J‖ ≤ 1) (parts : B+J=1)
    (small : ‖T*B‖ ≤ η) : ‖T-J*T*J‖ ≤ 2*η := by
  have other : ‖B*T‖=‖T*B‖ := by rw [← norm_star (B*T)]; simp [hb,ht]
  have one := congrArg (fun x : A => x*T) parts
  change (B+J)*T=1*T at one
  rw [add_mul,one_mul] at one
  have two := congrArg (fun x : A => J*T*x) parts
  change J*T*(B+J)=J*T*1 at two
  rw [mul_add,mul_one] at two
  have id : T-J*T*J=B*T+J*(T*B) := calc
    _ = (B*T+J*T)-J*T*J := congrArg (fun v => v-J*T*J) one.symm
    _ = (B*T+(J*T*B+J*T*J))-J*T*J := congrArg (fun v => (B*T+v)-J*T*J) two.symm
    _ = _ := by simp only [mul_assoc]; abel
  rw [id]
  calc
    _ ≤ ‖B*T‖+‖J*(T*B)‖ := norm_add_le .. 
    _ ≤ ‖T*B‖+‖J‖*‖T*B‖ := by rw [other]; exact add_le_add_right (norm_mul_le J (T*B)) _
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hj (norm_nonneg (T*B))]

/-- Natural physical rate when the bare product has lattice length m. -/
theorem energy_window {c m β D E E' : ℝ} (hb : 0 < β) (hd : 0 < D)
    (scale : E+E' ≤ D*c*m/(2*β)) :
    Real.exp ((E+E')/D)*Real.exp (-c*m/β) ≤ Real.exp (-c*m/(2*β)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have q := (div_le_div_of_nonneg_right scale hd.le)
  have hh : D*c*m/(2*β)/D=c*m/(2*β) := by field_simp
  rw [hh] at q
  calc
    _ ≤ c*m/(2*β)+ -c*m/β := add_le_add_left q _
    _ = _ := by ring

end YangMillsCoarseBands
