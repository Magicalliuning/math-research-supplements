import TiltMatrix
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

def weights (p : ℕ) (T z : ℝ) : I3 → ℝ :=
  if p=4 then fun i => if i=2 then 2*z else 1+T
  else if p=5 then fun i => if i=0 then 1+T else if i=1 then z*(1+T) else z
  else fun i => if i=2 then 0 else 1

def vector (p : ℕ) (T v : ℝ) : Vec :=
  (√(mass (diagv (weights p T (T*v)))))⁻¹ • diagv (weights p T (T*v))
def witness (p : ℕ) (T v : ℝ) : Op := rowPT (ket (vector p T v))

theorem nonzero {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    0 < mass (diagv (weights p T (T*v))) := by
  have ht := h.pos
  have hz := h.mag
  rw [mass_diag]
  rcases h.row with rfl|rfl|rfl <;> norm_num [weights,indices] <;> positivity

theorem balance {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    T * score (part p u v) (weights p T (T*v)) =
      (1+T)*mass (diagv (weights p T (T*v))) := by
  rw [mass_diag]
  have e := h.edge
  rcases h.row with rfl|rfl|rfl <;>
    norm_num [score,Fin.sum_univ_three,part,mask,keep,a_table,bVal,indices,weights,curve] at e ⊢
  · linear_combination 2*(1+T)*e
  · linear_combination (1+T)*e
  · linear_combination 2*e

theorem unit {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    star (vector p T v) ⬝ᵥ vector p T v=1 :=
  (unit_normalize (nonzero h) (dot_mass _)).1

theorem normal {p : ℕ} {T u v : ℝ} (h : Layout p T u v) : Normal (witness p T v) :=
  normal_pt ⟨bp_pos (ket_pos _),unit_trace (unit h)⟩

theorem contact {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    (witness p T v * part p u v).trace.re = 1+T⁻¹ := by
  have hr := h.pos
  have hm := nonzero h
  rw [witness,pt_bilinear,trace_mul_comm,vector,ket_scale,Matrix.mul_smul,
    tr_real_scale,trace_form,diag_formula,inv_pow,Real.sq_sqrt hm.le]
  field_simp
  linarith only [balance h]

theorem response {p : ℕ} {T u v : ℝ} (h : Layout p T u v) (s : ℝ) :
    (witness p T v * (1+s • plane p u v)).trace.re = 1-s/T := by
  rw [plane,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,trace_add,Complex.add_re,
      tr_real_scale,trace_sub,Complex.sub_re,(normal h).2,contact h,Complex.one_re]
  ring

theorem ray_response {p : ℕ} {T u v : ℝ} (h : Layout p T u v) (s : ℝ) :
    (witness p T v * rayState p s (plane p u v)).trace.re = (1-s/T)/(9+(p:ℝ)*s) := by
  rw [rayState,Matrix.mul_smul,tr_real_scale,response h]
  ring

end
end Wave.Tilt
#print axioms Wave.Tilt.unit
#print axioms Wave.Tilt.normal
#print axioms Wave.Tilt.balance
#print axioms Wave.Tilt.response
#print axioms Wave.Tilt.ray_response

