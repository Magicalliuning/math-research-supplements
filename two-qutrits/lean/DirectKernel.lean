import LocalClass
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave
open Witness Edge
noncomputable section

/-- On a canonical cut the off-diagonal coordinate lines are strictly positive
    eigenspaces of the partial transpose. -/
theorem off_axis {p : ℕ} {r : ℝ} (hr : 0 < r) {v : Vec}
    (hv : rowPT (1+r • bad p) *ᵥ v=0) (i j : I3) (hij : i≠j) : v (i,j)=0 := by
  have row : ∀ x : Idx, x ≠ (i,j) → rowPT (1+r • bad p) (i,j) x = 0 := by
    rintro ⟨u,s⟩ h
    have hx : ¬(u=i ∧ j=s) := fun ht => h (Prod.ext ht.1 ht.2.symm)
    simp [rowPT,bad,sym,Matrix.one_apply,hx,hij.symm]
  have h := congrFun hv (i,j)
  change (∑ x, rowPT (1+r • bad p) (i,j) x * v x)=0 at h
  rw [Finset.sum_eq_single (i,j) (fun a _ ha => by rw [row a ha,zero_mul])
    (fun ha => False.elim (ha (Finset.mem_univ _)))] at h
  apply (mul_eq_zero.mp h).resolve_left
  have hm : mask p (i,j)=0 ∨ mask p (i,j)=1 := by unfold mask; split <;> simp
  have hr' : 0 < 1+r/2 := by linarith
  have hr'' : 0 < 1+r := by linarith
  rcases hm with e|e
  · simpa [rowPT,bad,sym,hij.symm,e,Complex.real_smul] using
        (show ((1+r:ℝ):ℂ) ≠ 0 by exact_mod_cast hr''.ne')
  · have h1 : rowPT (1+r • bad p) (i,j) (i,j)=((1+r/2:ℝ):ℂ) := by
      simp [rowPT,bad,sym,hij.symm,e,Complex.real_smul]
      ring
    rw [h1]
    exact_mod_cast hr'.ne'

theorem axes_zero {p : ℕ} {r : ℝ} (hp : pairAt p r) {v : Vec}
    (hv : rowPT (1+r • bad p) *ᵥ v=0) (h00 : v (0,0)=0) : v (1,1)=0 ∧ v (2,2)=0 := by
  have h0 := congrFun hv (0,0)
  have h1 := congrFun hv (1,1)
  have h2 := congrFun hv (2,2)
  have hz : (r:ℂ) ≠ 0 := by exact_mod_cast (at_positive hp).ne'
  have hs : 1+(r:ℂ)/2 ≠ 0 := by exact_mod_cast (show 0<1+r/2 by linarith [at_positive hp]).ne'
  rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,rfl⟩
  · norm_num [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,rowPT,bad,sym,
      mask,keep,indices,Complex.real_smul,h00] at h0 h1
    have b : v (2,2)=0 := by
      apply (mul_eq_zero.mp (show (r:ℂ) * (1+r/2) * v (2,2)=0 from ?_)).resolve_left (mul_ne_zero hz hs)
      linear_combination -2*h0-(r:ℂ)*h1
    exact ⟨by rw [b] at h1; linear_combination h1,b⟩
  · norm_num [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,rowPT,bad,sym,
      mask,keep,indices,Complex.real_smul,h00] at h0 h1
    have b : v (1,1)=0 := by linear_combination h1
    refine ⟨b,?_⟩
    rw [b] at h0
    apply (mul_eq_zero.mp (show (r:ℂ)*v (2,2)=0 from ?_)).resolve_left hz
    linear_combination -2*h0
  · norm_num [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,rowPT,bad,sym,
      mask,keep,indices,Complex.real_smul,h00] at h0 h2
    exact ⟨by simpa using h0,by simpa using h2⟩

theorem cut_zero {p : ℕ} {r : ℝ} (h : pairAt p r) {v : Vec}
    (hv : rowPT (1+r • bad p) *ᵥ v=0) (h00 : v (0,0)=0) : v=0 := by
  obtain ⟨a,b⟩ := axes_zero h hv h00
  funext ⟨i,j⟩
  by_cases e : i=j
  · subst j
    have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl
    · exact h00
    · exact a
    · exact b
  exact off_axis (at_positive h) hv i j e

theorem cut_line {p : ℕ} {r : ℝ} (h : pairAt p r) {v w : Vec}
    (hv : rowPT (1+r • bad p) *ᵥ v=0) (hn : v≠0)
    (hw : rowPT (1+r • bad p) *ᵥ w=0) : ∃ c : ℂ, w=c • v := by
  have hx : v (0,0)≠0 := fun hz => hn (cut_zero h hv hz)
  refine ⟨w (0,0)/v (0,0),sub_eq_zero.mp (cut_zero h ?_ ?_)⟩
  · rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hv,hw,smul_zero,sub_zero]
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hx,sub_self]

theorem kernel_line_direct {p : ℕ} {r : ℝ} (h : pairAt p r) : KernelLine p r := by
  intro P hp v hu hv w hw
  obtain ⟨U,V,hU,hV,he⟩ := to_cut h hp ⟨v,hu,hv⟩
  let C := (Uᴴ)ᵀ
  let L := C ⊗ₖ V
  have ha := kron_ortho (ortho_of_cols hU) (ortho_of_cols hV)
  have hb : ortho L := kron_ortho (conj_ortho (ortho_of_cols hU)) (ortho_of_cols hV)
  have cc : carrier C V=U ⊗ₖ V := by
    have hx : (Cᴴ)ᵀ=U := by
      ext i j
      simp [C]
    rw [carrier,hx]
  have hx : Lᴴ*rowPT (1+r • P)*L = rowPT (1+r • bad p) := by
    unfold L
    rw [← pt_pull,cc,move_ray _ _ ha,he]
  have back (x : Vec) : L *ᵥ Lᴴ *ᵥ x=x := by rw [Matrix.mulVec_mulVec,hb.2,one_mulVec]
  have move {x : Vec} (e : rowPT (1+r • P) *ᵥ x=0) :
      rowPT (1+r • bad p) *ᵥ Lᴴ *ᵥ x=0 := by
    rw [← hx,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,back,e,Matrix.mulVec_zero]
  have nz : Lᴴ *ᵥ v≠0 := by
    intro hz
    have z := (back v).symm
    rw [hz,Matrix.mulVec_zero] at z
    simp [z] at hu
  obtain ⟨c,hc⟩ := cut_line h (move hv) nz (move hw)
  refine ⟨c,?_⟩
  rw [← back w,hc,Matrix.mulVec_smul,back]
end
end Wave
#print axioms Wave.kernel_line_direct
