import Schmidt
import BaseZ2
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker
namespace Wave
noncomputable section

def diagv (s : I3 → ℝ) : Vec := fun p => if p.1 = p.2 then s p.1 else 0

theorem expand_diagv (s : I3 → ℝ) (U V : Mat) (i a : I3) :
    ((U ⊗ₖ V) *ᵥ diagv s) (i,a) = ∑ j, U i j*(s j:ℂ)*V a j := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,diagv]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem swap13 (f : I3 → I3 → I3 → I3 → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ j, ∑ i, ∑ l, f i j k l := by
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun k j => ∑ i, ∑ l, f i j k l)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem pt_pull (U V : Mat) (P : Op) :
    rowPT ((carrier U V)ᴴ * P * carrier U V) = (U ⊗ₖ V)ᴴ * rowPT P * (U ⊗ₖ V) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [carrier, rowPT,of_apply,Matrix.mul_apply, Fintype.sum_prod_type,Finset.sum_mul,
    Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.kronecker_apply,star_mul,star_star]
  rw [swap13]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem diag_formula (s : I3 → ℝ) (B : Op) :
    (star (diagv s) ⬝ᵥ (rowPT B) *ᵥ diagv s).re = score B s := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,diagv,rowPT,score,Complex.re_sum,Complex.mul_re]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [if_true,Complex.ofReal_re,Complex.ofReal_im,zero_mul,Finset.sum_const_zero,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem bound_projection {P : Op} (hh : P.IsHermitian) (hp : P*P=P)
    {m t : ℝ} (hm : P.trace.re = m) (ht : 0 ≤ t) (hr : ScalarBound m t)
    (x : Vec) :
    t * (star x ⬝ᵥ rowPT P *ᵥ x).re ≤ (1+t)*(star x ⬝ᵥ x).re := by
  obtain ⟨U,V,s,hu,hv,hvd,hs,hx,he⟩ := schmidt x
  obtain ⟨hl,hll⟩ := carrier_iso hu hv hvd
  obtain ⟨hb,hc,hd⟩ := compression_psd hh hp hl hll
  have ex : x = (U ⊗ₖ V) *ᵥ diagv s := by
    funext ⟨i,a⟩
    rw [expand_diagv]
    exact he i a
  have H := compression_bound hb hc (hd.trans_eq hm) ht hr s hs
  rw [← diag_formula,pt_pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,← action_star,← ex] at H
  rwa [hx]

def AllPPT (k : ℕ) (t : ℝ) : Prop :=
  ∀ P : Op, P.IsHermitian → P*P=P → P.rank=k → PPT (1+t • P)

def AllSep (k : ℕ) (t : ℝ) : Prop :=
  ∀ P : Op, P.IsHermitian → P*P=P → P.rank=k → Sep (1+t • P)

theorem allSep_ppt {k : ℕ} {t : ℝ} (h : AllSep k t) : AllPPT k t :=
  fun P hh hp hr => sep_ppt (h P hh hp hr)

theorem universal {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hb : ScalarBound (9-k) t) :
    AllPPT k t := by
  intro P hh hp hr
  have ha : (1+t • P).PosSemidef := PosSemidef.one.add ((project_pos hh hp).smul ht)
  refine ⟨ha,positive_on_units (pt_hermitian ha.isHermitian) ?_⟩
  intro x hx
  have he : (1-P).trace.re = 9-(k:ℝ) := by rw [trace_complement hh hp,hr]
  have h := bound_projection (isHermitian_one.sub hh) (compl_idem hp) he ht hb x
  have e1 : rowPT (1-P) = 1 - rowPT P := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [rowPT, Matrix.one_apply,eq_comm]
  have e2 : rowPT (1+t • P) = 1+t • rowPT P := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [rowPT, Matrix.one_apply,eq_comm]
  rw [e1,Matrix.sub_mulVec,one_mulVec,dotProduct_sub,hx,Complex.sub_re,Complex.one_re] at h
  rw [trace_form,e2,Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_smul,hx,Complex.add_re,Complex.one_re,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [h]

theorem ppt4 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ t4) : AllPPT 4 t := by
  apply universal ht
  norm_num
  exact Weights.s4 ht h
theorem ppt5 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ t5) : AllPPT 5 t := by
  apply universal ht
  norm_num
  exact Weights.s5 ht h
theorem ppt6 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 2) : AllPPT 6 t := by
  apply universal ht
  norm_num
  exact Weights.s6 ht h
end
end Wave
#print axioms Wave.ppt4
#print axioms Wave.ppt5
#print axioms Wave.ppt6

