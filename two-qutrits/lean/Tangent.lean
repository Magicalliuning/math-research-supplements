import Orbit
import PureEdge
open Matrix Zeta2
open scoped ComplexOrder Real
namespace Wave
open Witness Edge
noncomputable section

/-- One fixed witness for each whole ray. This is a decomposable witness.
    It touches at the endpoint and detects NPT for every larger parameter. -/
def probe (p : ℕ) (r : ℝ) : I3 → ℝ :=
  if p=4 then fun i => if i=2 then r else 1+r
  else if p=5 then fun i => if i=0 then 2*(1+r) else if i=1 then r*(1+r) else r
  else fun i => if i=2 then 0 else 1

def pairAt (p : ℕ) (r : ℝ) : Prop := (p=4 ∧ r=t4) ∨ (p=5 ∧ r=t5) ∨ (p=6 ∧ r=2)
def detector (p : ℕ) (r : ℝ) : Vec :=
  (√(mass (diagv (probe p r))))⁻¹ • diagv (probe p r)
def witnessAt (p : ℕ) (r : ℝ) : Op := rowPT (ket (detector p r))

theorem at_positive {p : ℕ} {r : ℝ} (h : pairAt p r) : 0<r := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith [t4_pos]
  · linarith [t5_pos]
  · norm_num

theorem mass_diag (s : I3 → ℝ) : mass (diagv s) = (s 0)^2+(s 1)^2+(s 2)^2 := by
  rw [← diag_mass,dot_mass,Complex.ofReal_re]

theorem at_nonzero {p : ℕ} {r : ℝ} (h : pairAt p r) :
    0 < mass (diagv (probe p r)) := by
  have hr := at_positive h
  rw [mass_diag]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [probe,indices] <;> positivity

theorem at_balance {p : ℕ} {r : ℝ} (h : pairAt p r) :
    r * score (sym p) (probe p r) = (1+r)*mass (diagv (probe p r)) := by
  rw [mass_diag]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices,probe]
    linear_combination (1+t4)*t4_zero
  · have e := t5_zero
    unfold cubic at e
    norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices,probe]
    linear_combination (1+t5)*e
  · norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices,probe]

theorem detector_unit {p : ℕ} {r : ℝ} (h : pairAt p r) :
    star (detector p r) ⬝ᵥ detector p r = 1 :=
  (unit_normalize (at_nonzero h) (dot_mass _)).1

theorem witness_normal {p : ℕ} {r : ℝ} (h : pairAt p r) : Normal (witnessAt p r) :=
  normal_pt ⟨bp_pos (ket_pos _),unit_trace (detector_unit h)⟩

theorem witness_dual {p : ℕ} {r : ℝ} (h : pairAt p r) :
    (witnessAt p r * sym p).trace.re = 1+r⁻¹ := by
  have hr := at_positive h
  have hm := at_nonzero h
  rw [witnessAt,pt_bilinear,trace_mul_comm,detector,ket_scale,Matrix.mul_smul,
    tr_real_scale,trace_form,diag_formula,inv_pow,Real.sq_sqrt hm.le]
  field_simp
  linarith only [at_balance h]

theorem witness_value {p : ℕ} {r : ℝ} (h : pairAt p r) (t : ℝ) :
    (witnessAt p r * (1+t • bad p)).trace.re = 1-t/r := by
  rw [bad,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,trace_add,Complex.add_re,
      tr_real_scale,trace_sub,Complex.sub_re,(witness_normal h).2,witness_dual h,Complex.one_re]
  ring

theorem witness_ray {p : ℕ} {r : ℝ} (h : pairAt p r) (t : ℝ) :
    (witnessAt p r * rayState p t (bad p)).trace.re = (1-t/r)/(9+(p:ℝ)*t) := by
  rw [rayState,Matrix.mul_smul,tr_real_scale,witness_value h]
  ring

theorem witness_touch {p : ℕ} {r : ℝ} (h : pairAt p r) :
    (witnessAt p r * rayState p r (bad p)).trace.re = 0 := by
  rw [witness_ray h,div_self (at_positive h).ne',sub_self,zero_div]

theorem fixed_npt {p : ℕ} {r t : ℝ} (h : pairAt p r) (ht : r<t) :
    Density (rayState p t (bad p)) ∧ ¬ PPT (rayState p t (bad p)) := by
  have hr := at_positive h
  have h0 := hr.trans ht
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  refine ⟨ray_density (show IsProjection p (bad p) from ⟨bad_h _,bad_idem _,bad_rank hp⟩) h0.le, ?_⟩
  intro hn
  have hn' := (Complex.nonneg_iff.mp (hn.2.dotProduct_mulVec_nonneg (detector p r))).1
  rw [← trace_form, trace_mul_comm,← pt_bilinear] at hn'
  change 0 ≤ (witnessAt p r * rayState p t (bad p)).trace.re at hn'
  rw [witness_ray h] at hn'
  exact (div_neg_of_neg_of_pos (sub_neg.mpr ((one_lt_div hr).mpr ht)) (by positivity)).not_ge hn'

end
end Wave
#print axioms Wave.witness_normal
#print axioms Wave.witness_dual
#print axioms Wave.witness_ray
#print axioms Wave.witness_touch
#print axioms Wave.fixed_npt
