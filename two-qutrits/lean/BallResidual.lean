import BallData
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

set_option maxHeartbeats 2800000 in
theorem form (p : ℕ) (s : I3 → ℝ) (r n d : ℝ) :
    (n-d) • (1+r • bad p) - n • (1:Op) + rowPT (ket (diagv s)) =
    grid (s 0) (s 1) (s 2) d ((n-d)*r/2)
      (if p=4 ∨ p=5 then (n-d)*r/2 else 0)
      (if p=4 then (n-d)*r/2 else 0) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
    Matrix.one_apply,bad,sym,rowPT,of_apply,ket,vecMulVec_apply,Pi.star_apply,
    diagv,grid,block,Prod.swap_prod_mk]
  rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
    rcases index3 u with rfl|rfl|rfl <;> rcases index3 v with rfl|rfl|rfl <;>
    norm_num [Matrix.one_apply,mask,keep,indices,triples,Complex.star_def] <;>
    (try split_ifs) <;> push_cast <;> ring

theorem raw_sep {p : ℕ} {r : ℝ} (h : pairAt p r) :
    Sep ((n2 p r - d2 p r) • (1+r • bad p) - n2 p r • (1:Op) +
      rowPT (ket (diagv (probe p r)))) := by
  rw [form,n2,mass_diag,d2,mate]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [probe,indices] using grid4
  · simpa [probe,indices] using grid5
  · norm_num [probe,indices]; exact grid6

theorem raw_witness {p : ℕ} {r : ℝ} (h : pairAt p r) :
    n2 p r • witnessAt p r = rowPT (ket (diagv (probe p r))) := by
  have h0 := at_nonzero h
  rw [witnessAt,detector,ket_scale,inv_pow,Real.sq_sqrt h0.le]
  have e (a : ℝ) (A : Op) : rowPT (a • A) = a • rowPT A := by ext i j; rfl
  rw [e,n2,smul_smul,mul_inv_cancel₀ h0.ne',one_smul]

/-- The residual at the maximal scale is separable by a direct phase average. -/
theorem residual_sep {p : ℕ} {r : ℝ} (h : pairAt p r) :
    Sep ((1+r • bad p) - rad p r • ((1:Op)-witnessAt p r)) := by
  have hr := denom_pos h
  have he := raw_sep h
  have b (A B C : Op) : A-B+C=A-(B-C) := by abel
  rw [← raw_witness h,b,← smul_sub] at he
  have hs := Sep.scale (inv_pos.mpr hr).le he
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,smul_smul,mul_comm,
    ← div_eq_mul_inv] at hs
  exact hs

end
end Wave.Contact
#print axioms Wave.Contact.form
#print axioms Wave.Contact.raw_witness
#print axioms Wave.Contact.residual_sep

