import Seed
import Mathlib.RingTheory.RootsOfUnity.Complex
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section

abbrev Ch := Slot → ℕ
abbrev RowCh := I3 → ℕ
def phaseCut (f : Ch) (d : RowCh) (F : Table) : Table :=
  fun i j p q => if f p + d i = f q + d j then F i j p q else 0

def twist (X : Coord) (f : Ch) (w : ℂ) : Coord := fun p => w^(f p) • X p
def moveD (d : RowCh) (w : ℂ) := diagonal (fun i => w^(d i))
theorem twist_valid {X : Coord} (hx : ValidX X) (f : Ch) (w : ℂ) :
    ValidX (twist X f w) := by
  constructor
  · intro p hp
    obtain ⟨z,e⟩ := hx.1 p hp
    exact ⟨_,by rw [twist,e,smul_smul]⟩
  · intro p hp
    rw [twist,trace_smul,hx.2 p hp,smul_zero]

theorem run_twist (A B : Mat) (a b : ℂ) (c : Coef) :
    run (a • A) (b • B) c = (a * star b) • run A B c := by
  simp only [run,normOp,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,← Int.cast_smul_eq_zsmul ℂ,smul_smul,smul_add]
  module

theorem diag_move (d : RowCh) (w : ℂ) (A : Op) (i j a b : I3) :
    rowMap (moveD d w) A (i,a) (j,b) = w^(d i) * A (i,a) (j,b) * star (w^(d j)) := by
  rw [rowMap_entry]
  simp [moveD,diagonal_apply,ite_mul,mul_ite,apply_ite star]

theorem root_sum {w : ℂ} (hw : IsPrimitiveRoot w 5) {r s : ℕ} (hr : r < 5) (hs : s < 5) :
    (∑ k ∈ Finset.range 5, ((w^k)^r * star ((w^k)^s))) =
    if r=s then (5:ℂ) else 0 := by
  have z : w ≠ 0 := hw.ne_zero (by decide)
  have p : star (w^s) = (w^s)⁻¹ := by
    rw [Complex.star_def,← Complex.inv_eq_conj (by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow])]
  have h (k : ℕ) :
      (w^k)^r * star ((w^k)^s) = (w^r * (w^s)⁻¹)^k := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm k r,Nat.mul_comm k s,pow_mul,pow_mul,star_pow,p,mul_pow]
  simp only [h]
  by_cases he : r=s
  · subst s
    simp [mul_inv_cancel₀ (pow_ne_zero r z)]
  rw [if_neg he]
  have hn : w^r * (w^s)⁻¹ ≠ 1 :=
    fun e => he (hw.pow_inj hr hs ((mul_inv_eq_one₀ (pow_ne_zero _ z)).mp e))
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,zero_mul,mul_pow,inv_pow,← pow_mul,← pow_mul,
    Nat.mul_comm r,Nat.mul_comm s,pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,
    inv_one,one_mul,sub_self]

theorem action_phase (X : Coord) (f : Ch) (d : RowCh) (F : Table) (w : ℂ)
    (i j a b : I3) :
    rowMap (moveD d w) (make (twist X f w) F) (i,a) (j,b) =
      ∑ p, ∑ q, (w^(f p+d i)*star (w^(f q+d j))) * run (X p) (X q) (F i j p q) a b := by
  rw [diag_move]
  simp only [make,ev,of_apply,Matrix.sum_apply,twist,run_twist,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [pow_add,pow_add,star_mul]
  ring

theorem phase_eq (X : Coord) (f : Ch) (d : RowCh) (F : Table)
    (hb : ∀ p i, f p + d i < 5) {w : ℂ} (hw : IsPrimitiveRoot w 5) :
    (∑ k ∈ Finset.range 5, rowMap (moveD d (w^k)) (make (twist X f (w^k)) F)) =
      (5:ℝ) • make X (phaseCut f d F) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.sum_apply,action_phase]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,make,of_apply,
    ev,phaseCut,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_mul,root_sum hw (hb p i) (hb q j)]
  split <;> simp [run_zero]

def Unif (F : Table) := ∀ X : Coord, ValidX X → Sep (make X F)
theorem cut_sep {F : Table} (hf : Unif F) (f : Ch) (d : RowCh)
    (hb : ∀ p i, f p + d i < 5) : Unif (phaseCut f d F) := by
  intro X hx
  apply inverse_scale (show (0:ℝ)<5 by norm_num)
  rw [← phase_eq X f d F hb (Complex.isPrimitiveRoot_exp 5 (by decide))]
  apply sep_sum
  intro k _
  exact sep_map _ (hf _ (twist_valid hx _ _))

end
end Wave.Cube
#print axioms Wave.Cube.cut_sep

