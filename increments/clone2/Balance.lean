import Array
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Each star of the fidelity test can be balanced in the original finite dimension. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

open scoped Matrix.Norms.L2Operator in
theorem unitary_compact (H : Type) [Fintype H] [DecidableEq H] :
    IsCompact (unitaryGroup H ℂ : Set (Op H)) := by
  refine (isCompact_closedBall (0 : Op H) ‖(1 : Op H)‖).of_isClosed_subset ?_ ?_
  · have hs : (unitaryGroup H ℂ : Set (Op H)) = {U | U * star U = 1} :=
      Set.ext fun _ => mem_unitaryGroup_iff
    rw [hs]
    exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  · intro U hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have he := CStarRing.norm_coe_unitary_mul (⟨U, hu⟩ : unitary (Op H)) (1 : Op H)
    simpa using he.le

set_option maxHeartbeats 800000 in
theorem max_list (X : I → Op H) :
    ∃ U : I → Op H, (∀ i, U i ∈ unitaryGroup H ℂ) ∧
      ∀ V : I → Op H, (∀ i, V i ∈ unitaryGroup H ℂ) →
        mass (∑ i, X i * V i) ≤ mass (∑ i, X i * U i) := by
  let D := {U : I → Op H | ∀ i, U i ∈ unitaryGroup H ℂ}
  have hd : IsCompact D := isCompact_pi_infinite (X := fun _ : I => Op H)
    (s := fun _ => (unitaryGroup H ℂ : Set (Op H))) (fun _ => unitary_compact H)
  have hn : D.Nonempty := ⟨fun _ => 1, fun _ => one_mem _⟩
  let F := fun U : I → Op H => ∑ i, X i * U i
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  have h : Continuous (fun U => mass (F U)) :=
    Complex.continuous_re.comp (hF.mul hF.matrix_conjTranspose).matrix_trace
  obtain ⟨U, hU, hu⟩ := hd.exists_isMaxOn hn h.continuousOn
  exact ⟨U, hU, fun V hv => hu (show V ∈ D from hv)⟩

omit [DecidableEq H] in
theorem mass_sub (X Y : Op H) : mass (X-Y) = mass X + mass Y - 2 * pairing X Y := by
  rw [← pairing_self, pairing, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
  change pairing X X - pairing X Y - (pairing Y X - pairing Y Y) = _
  rw [pairing_self, pairing_self, pairing_symm Y X]
  ring

omit [DecidableEq H] in
theorem tangent_rigid (X Y : Op H) (hy : mass Y ≤ mass X) (hp : mass X ≤ pairing X Y) :
    X = Y := by
  have h : mass (X-Y) ≤ 0 := by rw [mass_sub]; linarith
  have p := posSemidef_self_mul_conjTranspose (X-Y)
  have h' := Complex.le_def.mp p.trace_nonneg
  have ht : ((X-Y)*(X-Y)ᴴ).trace = 0 := by
    apply Complex.ext
    · exact le_antisymm h h'.1
    · exact h'.2.symm
  exact sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp (p.trace_eq_zero_iff.mp ht))

def balanced (A : Op H) (R : I → Op H) : Prop :=
  (∑ i, root (Aᴴ * R i * A)) = Aᴴ * A

theorem balanced_value (A : Op H) (R : I → Op H) (h : balanced A R) :
    benefit 1 A R = mass A := by
  unfold balanced at h
  have he := congrArg (fun B : Op H => B.trace.re) h
  simp only [trace_sum, Complex.re_sum] at he
  simp only [benefit, fidelity, Matrix.mul_one, conjTranspose_conjTranspose, he]
  rw [trace_mul_comm, mass]
  ring

/-- Polar realignment at a maximum gives the full matrix equation, with no inverse. -/
theorem equilibrium (X : I → Op H) :
    ∃ A : Op H, A.PosSemidef ∧ balanced A (fun i => X i * (X i)ᴴ) ∧
      mass (∑ i, X i) ≤ mass A ∧
      ∀ P : Op H, (∀ i, P * X i = X i) → P * A = A := by
  obtain ⟨U, hu, hmax⟩ := max_list X
  let S := ∑ i, X i * U i
  let A := root (S * Sᴴ)
  have hg : A * Aᴴ = S * Sᴴ := root_gram (posSemidef_self_mul_conjTranspose S)
  have ha : mass A = mass S := by rw [mass, mass, hg]
  choose V hv he using fun i => square_alignment 1 A (X i)
  simp only [Matrix.mul_one, conjTranspose_conjTranspose] at he
  let Y := ∑ i, X i * V i
  have hy : mass Y ≤ mass A := by rw [ha]; exact hmax V hv
  have hb : mass S ≤ ∑ i, fidelity 1 A (X i * (X i)ᴴ) := by
    calc
      mass S = ∑ i, pairing S (X i * U i) := by
        rw [← pairing_self]
        unfold pairing
        conv_lhs => arg 1; arg 1; arg 2; unfold S
        rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa only [Matrix.one_mul, marg_right (X i) (U i) (hu i)] using
          overlap_bound 1 A S (X i * U i) hg
  have hp : mass A ≤ pairing A Y := by
    have eq : Aᴴ * Y = ∑ i, root (Aᴴ * (X i * (X i)ᴴ) * A) := by
      simp only [Y, Matrix.mul_sum, he]
    rw [ha, pairing, eq, trace_sum, Complex.re_sum]
    simpa only [fidelity, Matrix.mul_one, conjTranspose_conjTranspose] using hb
  have fix := tangent_rigid A Y hy hp
  refine ⟨A, root_pos _, ?_, ?_, ?_⟩
  · change (∑ i, root (Aᴴ * (X i * (X i)ᴴ) * A)) = Aᴴ * A
    calc
      _ = Aᴴ * Y := by simp only [Y, Matrix.mul_sum, he]
      _ = Aᴴ * A := congrArg (Aᴴ * ·) fix.symm
  · rw [ha]
    simpa only [Matrix.mul_one] using hmax (fun _ => 1) (fun _ => one_mem _)
  · intro P hP
    rw [fix]
    simp only [Y, Matrix.mul_sum, ← Matrix.mul_assoc, hP]

theorem projected_equilibrium (P : Op H) (hp : Pᴴ = P) (hi : P * P = P)
    (X : I → Op H) :
    ∃ A : Op H, A.PosSemidef ∧ P * A = A ∧ balanced A (fun i => X i * (X i)ᴴ) ∧
      mass (∑ i, P * X i) ≤ mass A := by
  obtain ⟨A, ha, hb, hm, hs⟩ := equilibrium (fun i => P * X i)
  have hf := hs P fun i => by rw [← Matrix.mul_assoc, hi]
  have he : Aᴴ * P = Aᴴ := by
    simpa only [conjTranspose_mul, hp] using congrArg conjTranspose hf
  refine ⟨A, ha, hf, ?_, hm⟩
  have eq (i) : Aᴴ * (P * X i * (P * X i)ᴴ) * A = Aᴴ * (X i * (X i)ᴴ) * A := by
    rw [conjTranspose_mul, hp, Matrix.mul_assoc _ _ A, Matrix.mul_assoc _ _ A,
      Matrix.mul_assoc _ P A, hf, ← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Aᴴ, he]
    simp only [Matrix.mul_assoc]
  simpa only [balanced, eq] using hb

end Clone2
