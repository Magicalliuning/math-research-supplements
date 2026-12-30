import TwoDirections
import SandwichEquality

/-! Closed convex collection of two-row remainders. Positivity of
the partial transpose is the one outstanding matrix condition. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.U711
open U117 Ray
abbrev Plane := Fin 2 × Fin 3
abbrev Two := SqM Plane
abbrev PlaneVec := Plane → ℂ

def includeTwo : Two →ₗ[ℝ] Op where
  toFun A := Zeta2.edge 0 1 A
  map_add' _ _ := Zeta2.rowMap_add ..
  map_smul' _ _ := Zeta2.rowMap_scale ..

def rev : Two →ₗ[ℝ] Two where
  toFun A := Zeta2.rowPT A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rev_rev (M : Two) : rev (rev M) = M := Zeta2.pt_involutive _

theorem rev_norm (A : Two) : ‖rev A‖^2 = ‖A‖^2 := by
  rw [fsum,fsum]
  let e : Equiv.Perm (Plane × Plane) :=
    { toFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      invFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Equiv.sum_comp e fun p => ‖A p.1 p.2‖^2
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun p : Plane × Plane => ‖A p.1 p.2‖^2)] at he
  exact he

def candidates (T : Op) (L : Two) : Set Two :=
  {M | M.PosSemidef ∧ (1-M).PosSemidef ∧ Sep (T-includeTwo M) ∧ (rev M-L).PosSemidef}

theorem candidates_closed (T : Op) (L : Two) : IsClosed (candidates T L) := by
  simp only [candidates,ofPred_and]
  exact closed_psd.inter ((closed_psd.preimage (continuous_const.sub continuous_id)).inter
    ((Joint.sep_closed.preimage (continuous_const.sub includeTwo.continuous_of_finiteDimensional)).inter
      (closed_psd.preimage (rev.continuous_of_finiteDimensional.sub continuous_const))))

theorem candidates_compact (T : Op) (L : Two) : IsCompact (candidates T L) := by
  apply (isCompact_closedBall 0 3).of_isClosed_subset (candidates_closed T L)
  rintro M ⟨hm,h1,_,_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have ht : 0 ≤ (M*(1-M)).trace.re := by
    obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
    have hp := h1.mul_mul_conjTranspose_same C
    have he := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    rw [trace_mul_cycle,← star_eq_conjTranspose,← hc] at he
    exact he
  have hs := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  change 0 ≤ (M * (1-M)).trace.re at ht
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at ht
  rw [trace_sub,Complex.sub_re,trace_one] at hs
  have he := gram_trace M
  rw [hm.1.eq] at he
  rw [he,Complex.ofReal_re] at ht
  norm_num [Plane] at hs
  nlinarith

theorem candidates_convex (T : Op) (L : Two) : Convex ℝ (candidates T L) := by
  rintro A ⟨ha,ha1,hsa,hla⟩ B ⟨hb,hb1,hsb,hlb⟩ a b hap hbp hab
  have he {E : Type} [AddCommGroup E] [Module ℝ E] (X Y Z : E) :
      X-(a • Y+b • Z) = a • (X-Y) + b • (X-Z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  refine ⟨(ha.smul hap).add (hb.smul hbp),?_,?_,?_⟩
  · rw [he]; exact (ha1.smul hap).add (hb1.smul hbp)
  · rw [map_add,map_smul,map_smul,he]
    exact Sep.add (.scale hap hsa) (.scale hbp hsb)
  · rw [map_add,map_smul,map_smul,← neg_sub L,he,neg_add,← smul_neg,← smul_neg,
      neg_sub,neg_sub]
    exact (hla.smul hap).add (hlb.smul hbp)

theorem select_residual {T : Op} {L : Two}
    (hl : OneBad L)
    (h : ∀ z ∈ unitSet Plane, ∃ M ∈ candidates T L, 0 ≤ energy (rev M) z) : Sep T := by
  have hU : (unitSet Plane).Nonempty := by
    refine ⟨Pi.single (0,0) 1,?_⟩
    change sqLen _ = 1
    have he : star (Pi.single (0,0) 1 : PlaneVec) ⬝ᵥ (Pi.single (0,0) 1 : PlaneVec) = 1 := by simp
    rw [sqLen_dot] at he
    exact_mod_cast he
  obtain ⟨z,hz⟩ := hU
  obtain ⟨M,hm,_⟩ := h z hz
  have hh : ∀ A ∈ rev '' candidates T L, A.IsHermitian := by
    rintro _ ⟨A,ha,rfl⟩
    exact Zeta2.pt_hermitian ha.1.1
  have ho : ∀ A ∈ rev '' candidates T L, OneBad A := by
    rintro _ ⟨A,ha,rfl⟩ u hu v hv huv h1 h2
    have he (y : PlaneVec) : energy L y ≤ energy (rev A) y := by
      have hi := energy_nonneg ha.2.2.2 y
      rw [energy_sub] at hi
      exact sub_nonneg.mp hi
    exact hl u hu v hv huv ((he _).trans_lt h1) ((he _).trans_lt h2)
  have hp : ∀ u ∈ unitSet Plane, ∃ A ∈ rev '' candidates T L, 0 ≤ energy A u := by
    intro u hu
    obtain ⟨A,ha,he⟩ := h u hu
    exact ⟨rev A,⟨_,ha,rfl⟩,he⟩
  obtain ⟨_,⟨A,ha,rfl⟩,hppt⟩ :=
    selection ((candidates_compact _ _).image rev.continuous_of_finiteDimensional)
      ((candidates_convex _ _).linear_image rev) ⟨_,M,hm,rfl⟩ hh ho hp
  have he : Sep (includeTwo A) :=
    sep_of_old (Zeta2.sep_edge 0 1 (Zeta2.ppt_of_two_three A ⟨ha.1,hppt⟩))
  simpa using Sep.add ha.2.2.1 he

#print axioms candidates_compact
#print axioms candidates_convex
#print axioms select_residual
end Qutrit.U711
