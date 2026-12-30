import WForms
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev Four := Fin 4 → ℂ

def mono (a b : ℂ) := (a*star b) • (1:Mat)
def gram (a b c d : ℂ) := mono a b + mono c d
def gg (h : Four) : Bl := fun i j =>
  if i=0 then
    if j=0 then gram (h 0) (h 0) (h 1) (h 1) + gram (h 1) (h 1) (h 2) (h 2)
    else gram (h 0) (h 1) (h 1) (h 2) + gram (h 1) (h 2) (h 2) (h 3)
  else if j=0 then gram (h 1) (h 0) (h 2) (h 1) + gram (h 2) (h 1) (h 3) (h 2)
    else gram (h 1) (h 1) (h 2) (h 2) + gram (h 2) (h 2) (h 3) (h 3)
def bridge (a b : ℂ) (Z : Pair) := a • (Z 0)ᴴ + b • (Z 1)ᴴ
def hh (h : Four) (Z : Pair) : Bl := fun i j =>
  if i=0 then
    if j=0 then bridge (h 1) (h 2) Z else -bridge (h 0) (h 1) Z
  else if j=0 then bridge (h 2) (h 3) Z else -bridge (h 1) (h 2) Z

theorem mono_star (a b : ℂ) : (mono a b)ᴴ = mono b a := by
  simp only [mono,conjTranspose_smul,conjTranspose_one,star_mul,star_star]
theorem sigG (h : Four) : dual (gg h) = gg h := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [dual,gg,gram,mono_star]
theorem zero_h (h : Four) (Z : Pair) : hat (hh h Z) = 0 := by
  funext i j
  simp [hat,hh]
theorem q_mono (x y : V3) (a b : ℂ) :
    q x (mono a b) y = vv (star a • x) (star b • y) := by
  simp only [q,mono,smul_mulVec,one_mulVec,dotProduct_smul,vv,star_smul,star_star,
    smul_dotProduct,smul_eq_mul]
  congr 1
  ring

theorem q_monot (x y : V3) (a b : ℂ) :
    q x (mono a b) y = vv (b • x) (a • y) := by
  simp only [q,mono,smul_mulVec,one_mulVec,dotProduct_smul,vv,star_smul,
    smul_dotProduct,smul_eq_mul]
  congr 1
  ring

def plusG (a b : ℂ) (x y : V3) := star a • x + star b • y
def minusG (a b : ℂ) (x y : V3) := b • x - a • y
def ss (X : V3) := vv X X
def three (X Y Z : V3) := ss X + 2 * ss Y + ss Z
theorem ss_pos (X : V3) : 0 ≤ ss X := vv_pos X
theorem three_pos (X Y Z : V3) : 0 ≤ three X Y Z := by
  unfold three
  linarith only [ss_pos X,ss_pos Y,ss_pos Z]

theorem gram_form (h : Four) (x y : V3) :
    valB (gg h) x y = three (plusG (h 0) (h 1) x y)
      (plusG (h 1) (h 2) x y) (plusG (h 2) (h 3) x y) := by
  simp only [valB,gg,gram,show (1:J) ≠ 0 by decide,if_false,if_true,q_add,q_mono,three,
    ss,plusG,vv_add,vv_add']
  ring

theorem gram_complement (h : Four) (x y : V3) :
    valB (hat (gg h)) x y - valB (gg h) x y = three (minusG (h 0) (h 1) x y)
      (minusG (h 1) (h 2) x y) (minusG (h 2) (h 3) x y) := by
  rw [val_hat]
  simp only [valB,gg,gram,show (1:J) ≠ 0 by decide,if_false,if_true,q_add,q_monot,three,
    ss,minusG,vv_sub,vv_sub']
  ring

theorem q_off1 (x y : V3) (A : Mat) (a : ℂ) :
    q x (a • Aᴴ) y = vv (star a • x) (Aᴴ *ᵥ y) := by
  simp only [q,vv,smul_mulVec,dotProduct_smul,star_smul,star_star,smul_dotProduct]
theorem q_off2 (x y : V3) (A : Mat) (a : ℂ) :
    q x (a • Aᴴ) y = vv (A *ᵥ x) (a • y) := by
  have e : star x ᵥ* Aᴴ = star (A *ᵥ x) := by
    ext i : 1
    simp only [Matrix.vecMul,Matrix.mulVec,Pi.star_apply,conjTranspose_apply,dotProduct,star_sum,star_mul]
  rw [q,smul_mulVec,dotProduct_smul,dotProduct_mulVec,e,vv,dotProduct_smul]
theorem q_neg (x y : V3) (A : Mat) : q x (-A) y = -q x A y := by
  simp [q,Matrix.neg_mulVec,dotProduct_neg]
theorem vv_neg (x y : V3) : vv x (-y) = -vv x y := by
  simp [vv,dotProduct_neg]
theorem vv_neg' (x y : V3) : vv (-x) y = -vv x y := by
  simp [vv,neg_dotProduct]

def lk (Z : Pair) (x y : V3) := (Z 0)ᴴ *ᵥ x - (Z 1)ᴴ *ᵥ y
def rk (Z : Pair) (x y : V3) := Z 1 *ᵥ x + Z 0 *ᵥ y
def mix3 (x y z u v w : V3) := vv x u + vv y v + vv z w
def comp (x y z : V3) := ss x + ss y / 2 + ss z

theorem comp_pos (x y z : V3) : 0 ≤ comp x y z := by
  unfold comp
  linarith only [ss_pos x,ss_pos y,ss_pos z]

theorem cross_left (h : Four) (Z : Pair) (x y : V3) :
    valB (hh h Z) x y =
    mix3 (plusG (h 0) (h 1) x y) (plusG (h 1) (h 2) x y) (plusG (h 2) (h 3) x y)
      (-((Z 0)ᴴ *ᵥ y)) (lk Z x y) ((Z 1)ᴴ *ᵥ x) := by
  simp only [valB,hh,show (1:J) ≠ 0 by decide,if_false,if_true,bridge,q_neg,q_add,q_off1,
    mix3,plusG,lk,vv_neg,vv_add,vv_sub']
  ring
theorem cross_right (h : Four) (Z : Pair) (x y : V3) :
    valB (hh h Z) x y =
    mix3 (minusG (h 0) (h 1) x y) (minusG (h 1) (h 2) x y) (minusG (h 2) (h 3) x y)
      (Z 0 *ᵥ x) (rk Z x y) (Z 1 *ᵥ y) := by
  unfold mix3
  rw [vv_comm (minusG (h 0) _ _ _), vv_comm (minusG (h 1) _ _ _),vv_comm (minusG (h 2) _ _ _)]
  simp only [valB,hh,show (1:J) ≠ 0 by decide,if_false,if_true,bridge,q_neg,q_add,q_off2,
    minusG,rk,vv_add,vv_sub']
  ring

theorem comp_left (Z : Pair) (x y : V3) :
    valB (hat (leanL Z)) x y - valB (leanL Z) x y / 2 =
    comp (-((Z 0)ᴴ *ᵥ y)) (lk Z x y) ((Z 1)ᴴ *ᵥ x) := by
  rw [val_hat]
  simp only [valB,leanL,q_LL,comp,ss,lk,vv_neg,vv_neg',vv_sub,vv_sub']
  ring
theorem comp_right (Z : Pair) (x y : V3) :
    (valB (hat (leanR Z)) x y + valB (leanR Z) x y) / 2 =
    comp (Z 0 *ᵥ x) (rk Z x y) (Z 1 *ᵥ y) := by
  rw [val_hat]
  simp only [valB,leanR,q_RR,comp,ss,rk,vv_add,vv_add']
  ring
end
end Wave.Cube
#print axioms Wave.Cube.cross_left
#print axioms Wave.Cube.cross_right

