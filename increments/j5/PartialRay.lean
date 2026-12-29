import Schmidt
/-! Explicit signed frame for the partial transpose of a pure projector.
Only the two spectral orderings between q² and p r are needed. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Real ComplexConjugate
namespace Qutrit.Schmidt
open Qutrit.Wick

def basisKet (a b : Tri → LocalVec) (i j : Tri) : Ket := productVec (star (a i)) (b j)

theorem basis_ip {a b : Tri → LocalVec} (ha : iso a) (hb : iso b) (i j k l : Tri) :
    overlap (basisKet a b i j) (basisKet a b k l) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have he : overlap (basisKet a b i j) (basisKet a b k l) =
      ip (a k) (a i) * ip (b j) (b l) := by
    simp only [basisKet,overlap,ip,productVec,dotProduct,Fintype.sum_prod_type,
      Finset.sum_mul,Finset.mul_sum,Pi.star_apply,star_mul,star_star]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [he,ha,hb]
  simp only [eq_comm (a:=k) (b:=i)]

def half : ℝ := (√2)⁻¹

theorem half_sq : half^2 = 1/2 := by
  rw [half,inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),one_div]

def plusKet (a b : Tri → LocalVec) (i j : Tri) : Ket :=
  half • (basisKet a b i j + basisKet a b j i)

def minusKet (a b : Tri → LocalVec) (i j : Tri) : Ket :=
  half • (basisKet a b i j - basisKet a b j i)

def columns (a b : Tri → LocalVec) : Fin 9 → Ket :=
  ![minusKet a b 0 1, minusKet a b 0 2, minusKet a b 1 2, basisKet a b 2 2,
    plusKet a b 1 2, plusKet a b 0 2, basisKet a b 1 1, plusKet a b 0 1, basisKet a b 0 0]

def eigFrame (a b : Tri → LocalVec) : Frame := Matrix.of fun i k => columns a b k i

theorem eig_col (a b : Tri → LocalVec) (i : Fin 9) :
    (eigFrame a b).col i = columns a b i := rfl

set_option maxHeartbeats 2500000 in
theorem eig_iso {a b : Tri → LocalVec} (ha : iso a) (hb : iso b) : Unitary (eigFrame a b) := by
  have h : (eigFrame a b)ᴴ * eigFrame a b = 1 := by
    ext i j
    rw [← overlap_matrix, eig_col,eig_col,one_apply]
    have he (v w : Ket) (r : ℝ) : overlap (r • v) w = r • overlap v w := by
      simp [overlap,star_smul,smul_dotProduct]
    have hf (v w : Ket) (r : ℝ) : overlap v (r • w) = r • overlap v w := by
      simp [overlap,dotProduct_smul]
    have ea (v w z : Ket) : overlap (v+w) z = overlap v z + overlap w z := by
      simp [overlap,add_dotProduct]
    have eb (v w z : Ket) : overlap v (w+z) = overlap v w+overlap v z := by
      simp [overlap,dotProduct_add]
    have ec (v w z : Ket) : overlap (v-w) z = overlap v z - overlap w z := by
      simp [overlap,sub_dotProduct]
    have ed (v w z : Ket) : overlap v (w-z) = overlap v w-overlap v z := by
      simp [overlap,dotProduct_sub]
    have hhalf : (half : ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,half_sq]; norm_num
    fin_cases i <;> fin_cases j <;>
      norm_num [columns,minusKet,plusKet,he,hf,ea,eb,ec,ed,basis_ip ha hb,Complex.real_smul,Fin.ext_iff] <;>
      try (ring_nf; rw [hhalf]; norm_num)
  refine ⟨h,?_⟩
  exact Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by decide)) |>.mp h

def eigValues (s : Tri → ℝ) : Spec :=
  ![-s 0*s 1,-s 0*s 2,-s 1*s 2,s 2^2,s 1*s 2,s 0*s 2,s 1^2,s 0*s 1,s 0^2]

theorem sum_edge (x y : Ket) :
    outer (half • (x+y)) - outer (half • (x-y)) = U117.dy x y + U117.dy y x := by
  change U117.mark (half • (x+y)) - U117.mark (half • (x-y)) = _
  rw [U117.mark_scale,U117.mark_scale,half_sq]
  ext i j
  simp [U117.mark,U117.dy,vecMulVec_apply,Complex.real_smul]
  ring

theorem flip_dy (x y z w : LocalVec) :
    revA (U117.dy (productVec x y) (productVec z w)) =
      U117.dy (productVec (star z) y) (productVec (star x) w) := by
  ext i j
  simp [revA, U117.dy,productVec,vecMulVec_apply]
  ring

theorem pt_add (A B : Op) : revA (A+B) = revA A + revA B := rfl
theorem pt_scale (A : Op) (s : ℝ) : revA (s • A) = s • revA A := rfl

theorem flip_term (a b : Tri → LocalVec) (s : Tri → ℝ) (i j : Tri) :
    revA (U117.dy (s i • productVec (a i) (b i)) (s j • productVec (a j) (b j))) =
      (s i*s j) • U117.dy (basisKet a b j i) (basisKet a b i j) := by
  rw [U117.dy_scale,pt_scale,flip_dy]
  rfl

theorem pt_spectral {x : Ket} {a b : Tri → LocalVec} {s : Tri → ℝ}
    (h : x = ∑ i, s i • productVec (a i) (b i)) :
    revA (outer x) = orbit (eigFrame a b) (eigValues s) := by
  have he (f : Tri → Ket) :
      revA (outer (∑ i, f i)) = ∑ i, ∑ j, revA (U117.dy (f i) (f j)) := by
    ext i j
    simp [revA,outer,U117.dy,vecMulVec_apply,Matrix.sum_apply,Finset.sum_apply,
      Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [h,he,expansion]
  simp_rw [flip_term,eig_col]
  have hpair (i j : Tri) :
      outer (plusKet a b i j) - outer (minusKet a b i j) =
      U117.dy (basisKet a b i j) (basisKet a b j i) +
        U117.dy (basisKet a b j i) (basisKet a b i j) := sum_edge _ _
  have hp (i j : Tri) :
      outer (plusKet a b i j) = outer (minusKet a b i j) +
        (U117.dy (basisKet a b i j) (basisKet a b j i) +
        U117.dy (basisKet a b j i) (basisKet a b i j)) := by
    rw [← hpair]; abel
  have hself (i : Tri) : U117.dy (basisKet a b i i) (basisKet a b i i) = outer (basisKet a b i i) := rfl
  simp [Fin.sum_univ_succ,columns,eigValues,hp,hself]
  module

#print axioms eig_iso
#print axioms pt_spectral
end Qutrit.Schmidt
