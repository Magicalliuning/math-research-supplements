import LocalRay
import Saturation
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Witness Wave.Edge Wave.Equality
noncomputable section

/-- The projection belongs to the local unitary orbit of the displayed
    complement of a masked symmetric subspace. -/
def CanonicalCut (p : ℕ) (P : Op) := ∃ U V : Mat,
  Uᴴ*U=1 ∧ Vᴴ*V=1 ∧ (U ⊗ₖ V)ᴴ*P*(U ⊗ₖ V)=bad p

theorem at_score {p : ℕ} {r : ℝ} {P : Op} {s : Shape}
    (h : rowPT (1+r • P) *ᵥ diagv s=0) :
    Hit p r (1-P) s := by
  have he : rowPT (1+r • P) = (1+r) • (1:Op) - r • rowPT (1-P) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [rowPT,of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
      Matrix.one_apply,Prod.mk.injEq]
    simp only [eq_comm (a:=c) (b:=a),smul_sub,add_smul,one_smul]
    abel
  have ha : (star (diagv s) ⬝ᵥ rowPT (1+r • P) *ᵥ diagv s).re = 0 := by
    rw [h,dotProduct_zero,Complex.zero_re]
  rw [he,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,Matrix.smul_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,Complex.sub_re,Complex.real_smul,
      Complex.real_smul,Complex.mul_re,Complex.mul_re,diag_mass,diag_formula] at ha
  exact (sub_eq_zero.mp (by simpa using ha :
      (1+r)*((s 0)^2+(s 1)^2+(s 2)^2)-r*score (1-P) s=0)).symm

theorem move_ray (r : ℝ) (P : Op) {A : Op} (ha : ortho A) :
    Aᴴ*(1+r • P)*A = 1+r • (Aᴴ*P*A) := by
  rw [Matrix.mul_add,mul_one,Matrix.add_mul,ha.1,Matrix.mul_smul,Matrix.smul_mul]

theorem to_cut {p : ℕ} {P : Op} {r : ℝ} (h : pairAt p r) (hp : IsProjection p P)
    (hv : SingularAt P r) : CanonicalCut p P := by
  obtain ⟨v,hu,hk⟩ := hv
  obtain ⟨U,V,s,hU,hV,hn,ho,ht,he⟩ := full_schmidt v
  rw [hu,Complex.one_re] at ht
  let A := carrier U V
  let B := Aᴴ*P*A
  have ha : ortho A := carrier_ortho hU hV
  have hs : ShapeOK s := ⟨hn,ho,ht.symm⟩
  have hx : rowPT (1+r • B) *ᵥ diagv s=0 := by
    rw [show 1+r • B=Aᴴ*(1+r • P)*A from (move_ray r P ha).symm]
    unfold A
    rw [pt_pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← he,hk,Matrix.mulVec_zero]
  have hh : p ≤ 9 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hb : Proj (9-p) (1-B) := by
    have hq := proj_action (face_proj hh hp) ha
    rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,ha.1] at hq
    exact hq
  have hg := saturated h hb hs (at_score hx)
  refine ⟨(Uᴴ)ᵀ,V,(conj_ortho hU).1,hV.1,?_⟩
  change B = bad p
  rw [bad,← hg,sub_sub_cancel]

theorem cut_singular {p : ℕ} {P : Op} {r : ℝ} (h : pairAt p r)
    (hc : CanonicalCut p P) : SingularAt P r := by
  obtain ⟨U,V,hU,hV,he⟩ := hc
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
  refine ⟨L *ᵥ detector p r,?_,?_⟩
  · have hu := quad_move L 1 (detector p r)
    rwa [one_mulVec,mul_one,hb.1,one_mulVec,detector_unit h] at hu
  · have hu := explicit_kernel h
    rw [← hx,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hu
    have ht := congrArg (fun w : Vec => L *ᵥ w) hu
    rwa [Matrix.mulVec_mulVec,hb.2,one_mulVec,Matrix.mulVec_zero] at ht

theorem ppt_classification {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P) :
    SingularAt P r ↔ CanonicalCut p P := ⟨to_cut h hp,cut_singular h⟩

end
end Wave
#print Wave.CanonicalCut
#print axioms Wave.ppt_classification
