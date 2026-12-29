import Block
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev Pair := J → Mat
def leanL (Z : Pair) : Bl := fun i j => Z i * (Z j)ᴴ
def leanR (Z : Pair) : Bl := fun i j => (Z j)ᴴ * Z i
def normOp (A B : Mat) : Mat := (A * Bᴴ).trace • (1 : Mat)
def leanN (Z : Pair) : Bl := fun i j => normOp (Z i) (Z j)
def pureW (A : Mat) (x : V3) : Arr := fun a b c => A a b * x c
def pureV (A : Mat) (x : V3) : Arr := pureW Aᵀ (star x)
def localW (Z : Pair) (x y : V3) := pureW (Z 0) y - pureW (Z 1) x
def localV (Z : Pair) (x y : V3) := pureV (Z 0) x + pureV (Z 1) y
def vv (x y : V3) := (star x ⬝ᵥ y).re

theorem sigL (Z : Pair) : dual (leanL Z) = leanL Z := by
  funext i j
  simp [dual,leanL]
theorem sigR (Z : Pair) : dual (leanR Z) = leanR Z := by
  funext i j
  simp [dual,leanR]
theorem sigN (Z : Pair) : dual (leanN Z) = leanN Z := by
  funext i j
  simp only [dual,leanN,normOp,conjTranspose_smul,conjTranspose_one,
      ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
theorem vv_comm (x y : V3) : vv x y = vv y x := by
  simp only [vv,dotProduct,Pi.star_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => ip_sym _ _
theorem vv_pos (x : V3) : 0 ≤ vv x x := mass_nonneg x
theorem vv_add (x y z : V3) : vv (x+y) z = vv x z + vv y z := by
  simp [vv,add_dotProduct]
theorem vv_add' (x y z : V3) : vv x (y+z) = vv x y + vv x z := by
  simp [vv,dotProduct_add]
theorem vv_sub (x y z : V3) : vv (x-y) z = vv x z - vv y z := by
  simp [vv,sub_dotProduct]
theorem vv_sub' (x y z : V3) : vv x (y-z) = vv x y - vv x z := by
  simp [vv,dotProduct_sub]
theorem vv_conj (x y : V3) : vv (star x) (star y) = vv y x := by
  simp only [vv,star_star,dotProduct_comm x]
theorem q_LL (x y : V3) (A B : Mat) : q x (A * Bᴴ) y = vv (Aᴴ *ᵥ x) (Bᴴ *ᵥ y) := by
  rw [vv,← q_prod,conjTranspose_conjTranspose]
theorem q_RR (x y : V3) (A B : Mat) : q x (Aᴴ * B) y = vv (A *ᵥ x) (B *ᵥ y) :=
  q_prod _ _ _ _

theorem quad_pureW (A B : Mat) (x y : V3) :
    quad (pureW A x) (pureW B y) = q x (normOp B A) y := by
  rw [q,normOp,Matrix.smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  simp only [Matrix.trace,diag_apply,mul_apply,Finset.sum_mul]
  simp only [quad,ip,pureW,dotProduct,conjTranspose_apply,
    Pi.star_apply,star_mul,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ring

theorem q_transpose (x y : V3) (A : Mat) :
    q (star x) A (star y) = q y Aᵀ x := by
  simp only [q,star_star,Matrix.mulVec,dotProduct,transpose_apply,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_pureV (A B : Mat) (x y : V3) :
    quad (pureV A x) (pureV B y) = q y (normOp B A) x := by
  rw [pureV,pureV,quad_pureW,q_transpose]
  suffices (normOp Bᵀ Aᵀ)ᵀ = normOp B A by rw [this]
  rw [normOp,normOp,transpose_smul,transpose_one,show Aᵀᴴ=(Aᴴ)ᵀ from rfl,
    ← Matrix.transpose_mul,trace_transpose,trace_mul_comm Aᴴ]

theorem swap_pureW (A B : Mat) (x y : V3) :
    quad (pureW A x) (rev (pureW B y)) = q x (B * Aᴴ) y := by
  rw [q_LL,vv]
  simp only [quad,ip,rev,pureW,dotProduct,Matrix.mulVec,conjTranspose_apply,star_sum,star_mul,
    star_star,Pi.star_apply,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

theorem swap_pureV (A B : Mat) (x y : V3) :
    quad (pureV A x) (rev (pureV B y)) = q y (Aᴴ * B) x := by
  rw [pureV,pureV,swap_pureW,q_transpose,transpose_mul,transpose_transpose]
  rfl

theorem vanishW {Z : Pair} (hz : ∀ i, (Z i).trace = 0) (x y : V3) :
    ∀ c, ∑ a, localW Z x y a a c = 0 := by
  intro c
  simp only [localW,pureW,Pi.sub_apply,Finset.sum_sub_distrib,← Finset.sum_mul]
  change (Z 0).trace * _ - (Z 1).trace * _ = 0
  rw [hz,hz,zero_mul,zero_mul,sub_zero]

theorem vanishV {Z : Pair} (hz : ∀ i, (Z i).trace = 0) (x y : V3) :
    ∀ c, ∑ a, localV Z x y a a c = 0 := by
  intro c
  simp only [localV,pureV,pureW,Pi.add_apply,Finset.sum_add_distrib,← Finset.sum_mul,transpose_apply]
  change (Z 0).trace * _ + (Z 1).trace * _ = 0
  rw [hz,hz,zero_mul,zero_mul,add_zero]

theorem energyW (Z : Pair) (x y : V3) :
    energy (localW Z x y) = valB (hat (leanN Z)) x y - valB (leanN Z) x y := by
  rw [localW,show ∀ A : Arr, energy A = quad A A from fun _ => rfl,
    pair_sub,pair_sub',pair_sub',quad_pureW,quad_pureW,quad_pureW,quad_pureW,val_hat]
  simp only [valB,leanN]
  ring
theorem energyV (Z : Pair) (x y : V3) :
    energy (localV Z x y) = valB (leanN Z) x y := by
  rw [localV,show ∀ A : Arr, energy A = quad A A from fun _ => rfl,
    pair_add,pair_add',pair_add',quad_pureV,quad_pureV,quad_pureV,quad_pureV]
  simp only [valB,leanN]
  ring
theorem rev_add (A B : Arr) : rev (A+B) = rev A + rev B := rfl
theorem rev_sub (A B : Arr) : rev (A-B) = rev A - rev B := rfl
theorem exchangeW (Z : Pair) (x y : V3) :
    exchange (localW Z x y) = valB (hat (leanL Z)) x y - valB (leanL Z) x y := by
  rw [localW,show ∀ A : Arr, exchange A = quad A (rev A) from fun _ => rfl,
    rev_sub,pair_sub,pair_sub',pair_sub',swap_pureW,swap_pureW,swap_pureW,swap_pureW,val_hat]
  simp only [valB,leanL]
  ring
theorem exchangeV (Z : Pair) (x y : V3) :
    exchange (localV Z x y) = valB (leanR Z) x y := by
  rw [localV,show ∀ A : Arr, exchange A = quad A (rev A) from fun _ => rfl,
    rev_add,pair_add,pair_add',pair_add',swap_pureV,swap_pureV,swap_pureV,swap_pureV]
  simp only [valB,leanR]
  ring

theorem tr_eq (V : Arr) : traceNorm V = vv (cv V) (cv V) := by
  simp only [traceNorm,vv,dotProduct,ip,Complex.re_sum,Pi.star_apply]

theorem cv_W (Z : Pair) (x y : V3) :
    cv (localW Z x y) = Z 0 *ᵥ y - Z 1 *ᵥ x := by
  funext a
  simp only [cv,localW,pureW,Pi.sub_apply,Matrix.mulVec,dotProduct,Finset.sum_sub_distrib]
theorem cv_V (Z : Pair) (x y : V3) :
    cv (localV Z x y) = star ((Z 0)ᴴ *ᵥ x + (Z 1)ᴴ *ᵥ y) := by
  funext a
  simp only [cv,localV,pureV,pureW,Pi.add_apply,Matrix.mulVec,dotProduct,Pi.star_apply,
     transpose_apply,conjTranspose_apply,star_add,star_sum,star_mul',star_star,Finset.sum_add_distrib]
theorem traceW (Z : Pair) (x y : V3) :
    traceNorm (localW Z x y) = valB (hat (leanR Z)) x y - valB (leanR Z) x y := by
  rw [tr_eq,cv_W,val_hat]
  simp only [valB,leanR,q_RR,vv_sub,vv_sub']
  ring
theorem traceV (Z : Pair) (x y : V3) :
    traceNorm (localV Z x y) = valB (leanL Z) x y := by
  rw [tr_eq,cv_V,vv_conj]
  simp only [valB,leanL,q_LL,vv_add,vv_add']
  ring

theorem first_bound {Z : Pair} (hz : ∀ i, (Z i).trace = 0) (x y : V3) :
    121 * (valB (hat (leanR Z)) x y - valB (leanR Z) x y) ≤
      8 * (36 * (valB (hat (leanN Z)) x y - valB (leanN Z) x y) -
           13 * (valB (hat (leanL Z)) x y - valB (leanL Z) x y)) := by
  rw [← traceW,← energyW,← exchangeW]
  exact trace_combined (vanishW hz x y)
theorem second_bound {Z : Pair} (hz : ∀ i, (Z i).trace = 0) (x y : V3) :
    valB (leanL Z) x y ≤ 2 * (valB (leanN Z) x y - valB (leanR Z) x y) := by
  rw [← traceV,← energyV,← exchangeV]
  exact trace_minus (vanishV hz x y)
end
end Wave.Cube
#print axioms Wave.Cube.first_bound
#print axioms Wave.Cube.second_bound
