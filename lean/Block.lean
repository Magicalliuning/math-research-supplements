import WTrace
import BaseZ2
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev J := Fin 2
abbrev V3 := I3 → ℂ
abbrev Bl := J → J → Mat
abbrev M6 := Matrix (J × I3) (J × I3) ℂ
abbrev V6 := J × I3 → ℂ

def q (x : V3) (A : Mat) (y : V3) := (star x ⬝ᵥ A *ᵥ y).re
def valB (A : Bl) (x y : V3) :=
  q x (A 0 0) x + q x (A 0 1) y + q y (A 1 0) x + q y (A 1 1) y
def hat (A : Bl) : Bl := fun i j => if i=j then A 0 0 + A 1 1 else 0
def dual (A : Bl) : Bl := fun i j => (A j i)ᴴ
def packB (A : Bl) : M6 := Matrix.of fun i j => A i.1 j.1 i.2 j.2
def symB (A : Bl) : Prop := dual A = A
def okB (A : Bl) : Prop := ∀ x y, 0 ≤ valB A x y

theorem q_add (x y : V3) (A B : Mat) : q x (A+B) y = q x A y + q x B y := by
  simp [q,add_mulVec,dotProduct_add]
theorem q_sub (x y : V3) (A B : Mat) : q x (A-B) y = q x A y - q x B y := by
  simp [q,sub_mulVec,dotProduct_sub]
theorem q_smul (x y : V3) (A : Mat) (r : ℝ) : q x (r • A) y = r * q x A y := by
  simp [q,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.mul_re]
theorem q_zero (x y : V3) : q x 0 y = 0 := by simp [q]
theorem q_dual (x y : V3) (A : Mat) : q x Aᴴ y = q y A x := by
  have hz : star x ⬝ᵥ Aᴴ *ᵥ y = star (star y ⬝ᵥ A *ᵥ x) := by
    simp only [dotProduct,Matrix.mulVec,conjTranspose_apply,Pi.star_apply,
      Finset.mul_sum,star_sum,star_mul,star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp [q,hz]
theorem q_prod (x y : V3) (A B : Mat) :
    q x (Aᴴ * B) y = (star (A *ᵥ x) ⬝ᵥ B *ᵥ y).re := by
  have he : star x ᵥ* Aᴴ = star (A *ᵥ x) := by
    ext i : 1
    simp only [Matrix.vecMul,Matrix.mulVec,Pi.star_apply,conjTranspose_apply,dotProduct,
      star_sum,star_mul]
  rw [q,← mulVec_mulVec,Matrix.dotProduct_mulVec,he]

theorem val_add (A B : Bl) (x y : V3) :
    valB (A+B) x y = valB A x y + valB B x y := by
  simp only [valB,Pi.add_apply,q_add]
  ring
theorem val_sub (A B : Bl) (x y : V3) :
    valB (A-B) x y = valB A x y - valB B x y := by
  simp only [valB,Pi.sub_apply,q_sub]
  ring
theorem val_smul (A : Bl) (x y : V3) (r : ℝ) :
    valB (r • A) x y = r * valB A x y := by
  simp only [valB,Pi.smul_apply,q_smul]
  ring
theorem val_dual (A : Bl) (x y : V3) : valB (dual A) x y = valB A x y := by
  simp only [valB,dual,q_dual]
  ring
theorem val_hat (A : Bl) (x y : V3) :
    valB (hat A) x y = q x (A 0 0) x + q x (A 1 1) x + q y (A 0 0) y + q y (A 1 1) y := by
  simp [valB,hat,q_add,q_zero]
  ring

theorem dual_invol (A : Bl) : dual (dual A) = A := by
  funext i j
  simp [dual]
theorem dual_add (A B : Bl) : dual (A+B) = dual A + dual B := by
  funext i j
  simp [dual]
theorem dual_sub (A B : Bl) : dual (A-B) = dual A - dual B := by
  funext i j
  simp [dual]
theorem dual_smul (A : Bl) (r : ℝ) : dual (r • A) = r • dual A := by
  funext i j
  simp [dual]
theorem dual_hat (A : Bl) : dual (hat A) = hat (dual A) := by
  funext i j
  by_cases h : i=j <;> simp [dual,hat,h,eq_comm]
theorem hat_add (A B : Bl) : hat (A+B) = hat A + hat B := by
  funext i j
  by_cases h : i=j <;> simp [hat,h]
  abel
theorem hat_sub (A B : Bl) : hat (A-B) = hat A - hat B := by
  funext i j
  by_cases h : i=j <;> simp [hat,h]
  abel
theorem hat_smul (A : Bl) (r : ℝ) : hat (r • A) = r • hat A := by
  funext i j
  by_cases h : i=j <;> simp [hat,h,smul_add]
theorem hat_hat (A : Bl) : hat (hat A) = hat A + hat A := by
  funext i j
  by_cases h : i=j <;> simp [hat,h]

theorem packed (A : Bl) (ha : symB A) : (packB A).IsHermitian := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (congrFun (congrFun ha i) j) a) b

theorem pack_val (A : Bl) (x : V6) :
    (star x ⬝ᵥ packB A *ᵥ x).re = valB A (slice x 0) (slice x 1) := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    packB,of_apply, slice,valB,q,mul_add,Finset.sum_add_distrib,Complex.add_re]
  ring

def ptB (A : Bl) : Bl := fun i j => A j i
theorem pt_val (A : Bl) (x y : V3) :
    valB (ptB A) x y = valB (hat A - A) y (-x) := by
  rw [val_sub, val_hat]
  simp [ptB,valB,q, Matrix.mulVec_neg]
  ring

theorem sep_block (A : Bl) (ha : symB A) (hp : okB A) (ht : okB (hat A - A)) :
    Sep (packB A) := by
  apply ppt_of_two_three
  have hh := packed A ha
  refine ⟨positive_on_units hh ?_, positive_on_units (pt_hermitian hh) ?_⟩
  · intro x _
    rw [trace_form,pack_val]
    exact hp _ _
  · intro x _
    rw [trace_form, show rowPT (packB A) = packB (ptB A) from rfl,pack_val,pt_val]
    exact ht _ _
end
end Wave.Cube
#print axioms Wave.Cube.sep_block

