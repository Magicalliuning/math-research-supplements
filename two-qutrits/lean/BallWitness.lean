import BallResidual
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

structure Extremal (A W : Op) (R : ℝ) : Prop where
  good : 0<R
  state : Sep A
  normal : Normal W
  full : purity W=1
  touch : (W*A).trace.re=0
  rest : Sep (A-R • (1-W))
  stop : ∃ B : Op, B.PosSemidef ∧ B.trace=1 ∧ purity B=1 ∧
    0 < 1-(B*W).trace.re ∧ (B*A).trace.re=R*(1-(B*W).trace.re)

theorem energy_sub (U V : Op) :
    purity (U-V)=purity U+purity V-2*(U*V).trace.re := by
  simp only [purity,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,trace_mul_comm V U]
  ring

theorem Extremal.stability {A W : Op} {R : ℝ} (h : Extremal A W R)
    {Z : Op} (hz : Normal Z) :
    R*purity (Z-W) ≤ 2*(Z*A).trace.re := by
  have hn := bp_sep hz.1 h.rest
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sub,mul_one,trace_sub,
    Complex.sub_re,tr_real_scale,trace_sub,Complex.sub_re,hz.2,Complex.one_re] at hn
  rw [energy_sub,h.full]
  linarith only [hn,mul_le_mul_of_nonneg_left (trace_normal hz) h.good.le]

theorem Extremal.unique {A W : Op} {R : ℝ} (h : Extremal A W R)
    {Z : Op} (hz : Normal Z) (he : (Z*A).trace.re=0) : Z=W := by
  apply sub_eq_zero.mp
  apply zero_energy (hz.1.1.sub h.normal.1.1)
  apply le_of_mul_le_mul_left _ h.good
  rw [mul_zero]
  simpa only [he,mul_zero] using h.stability hz

def plus (p : ℕ) : Vec :=
    Pi.single (0,mate p) 1 + Pi.single (mate p,0) 1
def edge (p : ℕ) := (1/2:ℝ) • ket (plus p)

theorem plus_mass (p : ℕ) : star (plus p) ⬝ᵥ plus p = (2:ℂ) := by
  unfold plus mate
  split <;> norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,Pi.single_apply,indices]
theorem edge_unit (p : ℕ) : (edge p).PosSemidef ∧ (edge p).trace=1 ∧ purity (edge p)=1 := by
  have ht : (ket (plus p)).trace=2 := by simpa [ket,Matrix.trace,vecMulVec,dotProduct,mul_comm] using (plus_mass p)
  have hs := ket_square (a:=2) (x:=plus p) (by simpa using plus_mass p)
  refine ⟨(ket_pos _).smul (by norm_num),?_,?_⟩
  · rw [edge,trace_smul,Complex.real_smul,ht]; norm_num
  · rw [purity,edge,Matrix.smul_mul,Matrix.mul_smul,hs,tr_real_scale,tr_real_scale,tr_real_scale,ht]
    norm_num

theorem read_edge (p : ℕ) (A : Op) :
    (edge p*A).trace =
    (A (0,mate p) (0,mate p)+A (0,mate p) (mate p,0)+
       A (mate p,0) (0,mate p)+A (mate p,0) (mate p,0))/2 := by
  rw [edge,Matrix.smul_mul,trace_smul,trace_mul_comm,trace_form,Complex.real_smul]
  simp [plus,Matrix.mulVec,dotProduct,Pi.single_apply,Finset.sum_add_distrib,
    add_mul,mul_add,apply_ite star,ite_mul,mul_ite]
  ring

theorem edge_values {p : ℕ} {r : ℝ} (h : pairAt p r) :
    (edge p*(1+r • bad p)).trace.re=1 ∧
    n2 p r * (edge p*witnessAt p r).trace.re=d2 p r := by
  rw [← tr_real_scale,← Matrix.mul_smul,raw_witness h,read_edge,read_edge]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    norm_num [mate,bad,sym,mask,keep,indices,Complex.real_smul,Matrix.one_apply,rowPT,ket,
      vecMulVec,diagv,d2,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_re] <;> constructor <;> ring

theorem canonical {p : ℕ} {r : ℝ} (h : pairAt p r) :
    Extremal (1+r • bad p) (witnessAt p r) (rad p r) := by
  obtain ⟨ha,hb⟩ := edge_values h
  have hn : 0<n2 p r := at_nonzero h
  have hg := denom_pos h
  have hu : 0 < 1-(edge p*witnessAt p r).trace.re := by
    apply pos_of_mul_pos_right _ hn.le
    rw [mul_sub,mul_one,hb]
    exact hg
  refine ⟨rad_pos h,(Short.coordinates h).separable,witness_normal h,
    purity_pure ⟨_,detector_unit h,rfl⟩,?_,residual_sep h,
    edge p,(edge_unit p).1,(edge_unit p).2.1,(edge_unit p).2.2,hu,?_⟩
  · rw [witness_value h,div_self (at_positive h).ne',sub_self]
  · rw [ha,rad,div_mul_eq_mul_div,mul_sub,mul_one,hb,div_self hg.ne']

end
end Wave.Contact
#print axioms Wave.Contact.Extremal.stability
#print axioms Wave.Contact.Extremal.unique
#print axioms Wave.Contact.edge_values
#print axioms Wave.Contact.canonical

