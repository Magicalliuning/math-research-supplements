import Tangent
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave
open Witness Edge
noncomputable section

theorem complement_proj {p : ℕ} {Q : Op} (hp : p ≤ 9) (hq : Proj (9-p) Q) :
    IsProjection p (1-Q) := by
  have hh := isHermitian_one.sub hq.1
  have hi := compl_idem hq.2.1
  have e := trace_rank hh hi
  rw [trace_sub,trace_one,hq.2.2,Fintype.card_prod,Fintype.card_fin,Nat.cast_sub hp] at e
  refine ⟨hh,hi,?_⟩
  have h : ((1-Q).rank:ℂ) = (p:ℂ) := by rw [← e]; push_cast; ring
  exact_mod_cast h

theorem sep_upper {p : ℕ} {r : ℝ} (hp : p ≤ 9) (hr : 0<r) (hs : AllSep p r)
    {W Q : Op} (hw : Normal W) (hq : Proj (9-p) Q) :
    (W*Q).trace.re ≤ 1+r⁻¹ := by
  obtain ⟨hh,hi,hk⟩ := complement_proj hp hq
  have h := bp_sep hw.1 (hs _ hh hi hk)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, trace_add,Complex.add_re,
    tr_real_scale,trace_sub,Complex.sub_re,hw.2,Complex.one_re] at h
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,mul_one,mul_inv_cancel₀ hr.ne']
  linarith only [h]

theorem sym_projection {p : ℕ} {r : ℝ} (h : pairAt p r) : Proj (9-p) (sym p) := by
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hk : p ≤ 9 := by omega
  have hb := trace_rank (bad_h p) (bad_idem p)
  rw [bad_rank hp,bad,trace_sub,trace_one,Fintype.card_prod,Fintype.card_fin] at hb
  refine ⟨sym_h p,sym_idem p,?_⟩
  rw [Nat.cast_sub hk]
  push_cast at hb ⊢
  linear_combination -hb

theorem attain_support {p : ℕ} {r : ℝ} (h : pairAt p r) (hs : AllSep p r) :
    MaxPair (9-p) (witnessAt p r) (sym p) ∧
    (witnessAt p r * sym p).trace.re = 1+r⁻¹ := by
  have hp : p ≤ 9 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  refine ⟨⟨witness_normal h,sym_projection h,?_⟩,witness_dual h⟩
  intro A B ha hb
  rw [witness_dual h]
  exact sep_upper hp (at_positive h) hs ha hb

end
end Wave
#print axioms Wave.sep_upper
#print axioms Wave.attain_support
