import LocalClass
import Phase
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker
namespace Wave.Short
open Witness Edge
noncomputable section

/-- A decomposition into n positive multiples of pure product operators.
    The vectors need not be unit vectors. -/
def Pieces (n : ℕ) (A : Op) : Prop :=
  ∃ (x y : Fin n → Col) (w : Fin n → ℝ), (∀ i, 0 < w i) ∧
    A = ∑ i, w i • (ket (x i) ⊗ₖ ket (y i))

theorem Pieces.separable {n : ℕ} {A : Op} (H : Pieces n A) : Sep A := by
  obtain ⟨x,y,w,hw,rfl⟩ := H
  apply Cube.sep_sum
  exact fun i _ => Sep.scale (hw i).le (Sep.product (ket_pos _) (ket_pos _))

theorem Pieces.add {n m : ℕ} {A B : Op} (hA : Pieces n A) (hB : Pieces m B) :
    Pieces (n+m) (A+B) := by
  obtain ⟨x,y,w,hw,rfl⟩ := hA
  obtain ⟨z,t,v,hv,rfl⟩ := hB
  refine ⟨Fin.addCases x z,Fin.addCases y t,Fin.addCases w v,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · simpa using hw
    · simpa using hv
  · rw [Fin.sum_univ_add]
    simp

theorem Pieces.scale {n : ℕ} {A : Op} (H : Pieces n A) {a : ℝ} (ha : 0 < a) :
    Pieces n (a • A) := by
  obtain ⟨x,y,w,hw,rfl⟩ := H
  refine ⟨x,y,fun i => a*w i,fun i => mul_pos ha (hw i),?_⟩
  simp [Finset.smul_sum,smul_smul]

theorem Pieces.rank_bound {n : ℕ} {A : Op} (H : Pieces n A) : A.rank ≤ n := by
  obtain ⟨x,y,w,hw,he⟩ := H
  let v := fun i => tensorCol (x i) (y i)
  let R : Matrix Idx (Fin n) ℂ := of fun a i => (w i : ℂ) * v i a
  let S : Matrix (Fin n) Idx ℂ := of fun i b => star (v i b)
  have h : A=R*S := by
    rw [he]
    simp only [← kprod]
    ext a b
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,ket,
      vecMulVec_apply,Pi.star_apply,Complex.real_smul,R,S,v,of_apply,mul_assoc]
  rw [h]
  simpa using (rank_mul_le_left R S).trans (rank_le_card_width R)

theorem Pieces.push {n : ℕ} {A : Op} (H : Pieces n A) (U V : Mat) :
    Pieces n ((U ⊗ₖ V)*A*(U ⊗ₖ V)ᴴ) := by
  obtain ⟨x,y,w,hw,rfl⟩ := H
  refine ⟨fun i => U *ᵥ x i,fun i => V *ᵥ y i,w,hw,?_⟩
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [ket,mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem nine {P : Op} {p : ℕ} (hp : IsProjection p P) {r : ℝ} (hr : 0≤r)
    {n : ℕ} (h : Pieces n (1+r • P)) : 9 ≤ n := by
  have hpos : (1+r • P).PosDef := PosDef.one.add_posSemidef ((project_pos hp.1 hp.2.1).smul hr)
  obtain ⟨V,hV⟩ := hpos.isUnit.exists_right_inv
  have hi := (rank_mul_le_left _ V).trans h.rank_bound
  rw [hV,rank_one,Fintype.card_prod,Fintype.card_fin] at hi
  exact hi

theorem shift {P : Op} {p n : ℕ} {r : ℝ} (hc : CanonicalCut p P)
    (h : Pieces n (1+r • bad p)) : Pieces n (1+r • P) := by
  obtain ⟨U,V,hu,hv,hb⟩ := hc
  have hh := kron_ortho (ortho_of_cols hu) (ortho_of_cols hv)
  have H := h.push U V
  rwa [← hb,← move_ray r P hh,← Matrix.mul_assoc,← Matrix.mul_assoc,hh.2,
    one_mul,Matrix.mul_assoc,hh.2,mul_one] at H

end
end Wave.Short
#print axioms Wave.Short.Pieces.rank_bound
#print axioms Wave.Short.nine
#print axioms Wave.Short.shift
