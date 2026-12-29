import Pieces
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker
namespace Wave.Short
open Witness
noncomputable section

theorem root_sum {w : ℂ} (hw : IsPrimitiveRoot w 3) {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    (∑ k ∈ Finset.range 3, ((w^k)^r * star ((w^k)^s))) =
    if r=s then (3:ℂ) else 0 := by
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

def stepIdx (i p : I3) : ℕ := if p=i then 0 else 1
def tag (i : I3) (p : Idx) : ℕ := stepIdx i p.1 + stepIdx i p.2
def line (i j : I3) (u : ℝ) (p : I3) : ℝ := if p=i then 1 else if p=j then u else 0
def amp (i j : I3) (h q : ℝ) (p : Idx) := line i j (-h) p.1 * line i j q p.2
def jet (i j : I3) (u : ℝ) (z : ℂ) : Col := fun p => z^(stepIdx i p)*(line i j u p : ℂ)
def three (i j : I3) (a h q : ℝ) : Op := of fun p t =>
    if tag i p=tag i t then ((a * amp i j h q p * amp i j h q t:ℝ):ℂ) else 0

theorem tag_lt (i : I3) (p : Idx) : tag i p < 3 := by
  unfold tag stepIdx
  split_ifs <;> decide

theorem jet_formula (i j : I3) (h q : ℝ) (p : Idx) (z : ℂ) :
    tensorCol (jet i j (-h) z) (jet i j q z) p = z ^ (tag i p) * (amp i j h q p : ℂ) := by
  simp only [tensorCol,jet,tag,pow_add,amp,Complex.ofReal_mul]
  ring

theorem average_three (i j : I3) (a h q : ℝ) {w : ℂ} (hw : IsPrimitiveRoot w 3) :
    (∑ k ∈ Finset.range 3, (a/3) •
      (ket (jet i j (-h) (w^k)) ⊗ₖ ket (jet i j q (w^k)))) = three i j a h q := by
  ext p t
  simp only [Matrix.sum_apply,Matrix.smul_apply,← kprod]
  simp only [ket,vecMulVec_apply,Pi.star_apply,jet_formula,Complex.real_smul,star_mul,
    Complex.conj_ofReal,Complex.star_def,three,of_apply]
  have aux (k : ℕ) :
      ((a/3:ℝ):ℂ) * ((w^k)^tag i p * (amp i j h q p : ℂ) *
        ((amp i j h q t:ℂ) * star ((w^k)^tag i t))) =
      ((a/3:ℝ):ℂ) * (amp i j h q p : ℂ) * (amp i j h q t : ℂ) *
        ((w^k)^tag i p * star ((w^k)^tag i t)) := by ring
  simp_rw [← Complex.star_def,aux]
  rw [← Finset.mul_sum,root_sum hw (tag_lt i p) (tag_lt i t)]
  split <;> push_cast <;> ring

theorem pieces_three (i j : I3) (a h q : ℝ) (ha : 0<a) : Pieces 3 (three i j a h q) := by
  let w := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / 3)
  have hw : IsPrimitiveRoot w 3 := by
    simpa only [w,Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by decide)
  refine ⟨fun k => jet i j (-h) (w^k.val),fun k => jet i j q (w^k.val),fun _ => a/3,
    fun _ => by positivity,?_⟩
  rw [← average_three i j a h q hw]
  exact (Fin.sum_univ_eq_sum_range (fun k => (a/3) •
     (ket (jet i j (-h) (w^k)) ⊗ₖ ket (jet i j q (w^k)))) 3).symm

def cell (i j : I3) (c : ℝ) : Op := single (i,j) (i,j) (c:ℂ)
theorem one_cell (i j : I3) {c : ℝ} (hc : 0<c) : Pieces 1 (cell i j c) := by
  refine ⟨fun _ => Pi.single i 1,fun _ => Pi.single j 1,fun _ => c,fun _ => hc,?_⟩
  ext ⟨u,v⟩ ⟨s,t⟩
  simp [cell,single_apply,Pi.single_apply,ket,vecMulVec,apply_ite star,
    Complex.real_smul,mul_ite]
  split_ifs <;> simp_all <;> grind

end
end Wave.Short
#print axioms Wave.Short.pieces_three
#print axioms Wave.Short.one_cell
