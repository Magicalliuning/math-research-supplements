import Readings
import Support
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Equality
open Wave.Edge Wave.Witness
noncomputable section

def excessR (B : Op) (i j : I3) := sumR B i j - charge B i j

set_option maxHeartbeats 1200000 in
theorem overlap_formula {p : ℕ} (hp : p=4 ∨ p=5 ∨ p=6) (B : Op) :
    2*(sym p*B).trace.re = 2*matched B p + excessR B 0 1 +
      (if p=6 then 0 else excessR B 0 2) + (if p=4 then excessR B 1 2 else 0) := by
  rcases hp with rfl|rfl|rfl <;>
    simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,sym_mult] <;>
    norm_num [matched,diagR,excessR,sumR,charge,mask,keep,indices,Complex.mul_re] <;> ring

theorem overlap {p : ℕ} {r : ℝ} (h : pairAt p r) {B : Op} (hb : Proj (9-p) B) :
    matched B p ≤ (sym p*B).trace.re := by
  have hg : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have he := overlap_formula hg B
  have hu : 0 ≤ excessR B 0 1 := sub_nonneg.mpr (cross_tools hb (by decide)).2
  have hv : 0 ≤ excessR B 0 2 := sub_nonneg.mpr (cross_tools hb (by decide)).2
  have hw : 0 ≤ excessR B 1 2 := sub_nonneg.mpr (cross_tools hb (by decide)).2
  split_ifs at he <;> linarith only [he,hu,hv,hw]

theorem projection_equal {k : ℕ} {A B : Op} (ha : Proj k A) (hb : Proj k B)
    (h : (k:ℝ) ≤ (A*B).trace.re) : A=B := by
  apply sub_eq_zero.mp
  apply zero_energy (ha.1.sub hb.1)
  rw [purity,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ha.2.1,hb.2.1,
    trace_sub,trace_sub,trace_sub,trace_mul_comm B A,ha.2.2,hb.2.2]
  simp only [Complex.sub_re,Complex.natCast_re]
  linarith only [h]

theorem saturated {p : ℕ} {r : ℝ} (h : pairAt p r) {B : Op} (hb : Proj (9-p) B)
    {s : Shape} (hs : ShapeOK s) (hh : Hit p r B s) : B = sym p :=
  (projection_equal (sym_projection h) hb ((match_all h hb hs hh).trans (overlap h hb))).symm

end
end Wave.Equality
#print axioms Wave.Equality.saturated
