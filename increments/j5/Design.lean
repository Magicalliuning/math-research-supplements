import Qutrit

/-! A fourth moment identity on C³ from twelve vectors supported on pairs.
Only sums and products in C are used. The complex conjugations in the
contractions are essential for arbitrary, possibly nonreal eigenbases. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit

abbrev Tri := Fin 3
abbrev Ket := Ix → ℂ

def delta (i j : Tri) : ℂ := if i = j then 1 else 0
def sample : Fin 12 → LocalVec :=
  ![![1,1,0], ![1,-1,0], ![1,Complex.I,0], ![1,-Complex.I,0],
    ![1,0,1], ![1,0,-1], ![1,0,Complex.I], ![1,0,-Complex.I],
    ![0,1,1], ![0,1,-1], ![0,1,Complex.I], ![0,1,-Complex.I]]

def coeff (a u : LocalVec) : ℂ := ∑ i, conj (a i) * u i

set_option maxHeartbeats 1500000 in
theorem fourth (u v : LocalVec) (i k : Tri) :
    (∑ n, sample n i * conj (sample n k) *
      (coeff (sample n) u * conj (coeff (sample n) v))) =
    4 * (delta i k * (∑ s, u s * conj (v s)) + u i * conj (v k)) := by
  fin_cases i <;> fin_cases k <;>
    simp [sample, coeff, delta, Fin.sum_univ_succ, Complex.conj_I] <;>
    apply Complex.ext <;> simp <;> ring

def wedge (z : LocalVec) : Tri → LocalVec :=
  ![![conj (z 1), -conj (z 0), 0],
    ![conj (z 2), 0, -conj (z 0)],
    ![0, conj (z 2), -conj (z 1)]]

theorem wedge_sum (z : LocalVec) (j l : Tri) :
    (∑ r, wedge z r j * conj (wedge z r l)) =
    delta j l * (∑ b, z b * conj (z b)) - z j * conj (z l) := by
  fin_cases j <;> fin_cases l <;> simp [wedge, delta, Fin.sum_univ_succ] <;> ring

def colV (v : Ket) (j : Tri) : LocalVec := fun i => v (i,j)
def compress (v : Ket) (n : Fin 12) : LocalVec := fun j => coeff (sample n) (colV v j)
def pack (v : Ket) : Op :=
  ∑ n, ∑ r, outer (productVec (sample n) (wedge (compress v n) r))

theorem Sep.sum {α : Type} [Fintype α] (f : α → Op) (h : ∀ i, Sep (f i)) :
    Sep (∑ i, f i) := by
  classical
  suffices ∀ s : Finset α, Sep (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Sep.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact Sep.add (h a) ih

theorem sep_pack (v : Ket) : Sep (pack v) :=
  Sep.sum _ fun _ => Sep.sum _ fun _ => Sep.product _ _

def mass (v : Ket) : ℂ := ∑ b : Tri, ∑ a : Tri, v (a,b) * conj (v (a,b))
def rows (v : Ket) (i k : Tri) : ℂ := ∑ b : Tri, v (i,b) * conj (v (k,b))
def flipV (v : Ket) : Ket := fun i => v i.swap

theorem pack_entry (v : Ket) (i j k l : Tri) :
    pack v (i,j) (k,l) =
    4 * (delta i k * delta j l * mass v + delta j l * rows v i k -
      delta i k * rows (flipV v) j l - v (i,j) * conj (v (k,l))) := by
  let c (n : Fin 12) := sample n i * conj (sample n k)
  let w (n : Fin 12) (r : Tri) := wedge (compress v n) r
  have base (n : Fin 12) (r : Tri) :
      outer (productVec (sample n) (w n r)) (i,j) (k,l) =
      c n * (w n r j * conj (w n r l)) := by
    simp [c, outer, Matrix.vecMulVec_apply, productVec]; ring
  have mom (a b : Tri) :
      (∑ n, c n * (compress v n a * conj (compress v n b))) =
      4 * (delta i k * rows (flipV v) a b + v (i,a) * conj (v (k,b))) :=
    fourth (colV v a) (colV v b) i k
  have he (n : Fin 12) :
      (∑ r, outer (productVec (sample n) (w n r)) (i,j) (k,l)) =
        delta j l * (∑ b, c n * (compress v n b * conj (compress v n b))) -
        c n * (compress v n j * conj (compress v n l)) := by
    simp_rw [base, ← Finset.mul_sum]
    unfold w
    rw [wedge_sum]; ring
  unfold pack
  simp only [Matrix.sum_apply]
  change (∑ n, ∑ r, outer (productVec (sample n) (w n r)) (i,j) (k,l)) = _
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm, mom]
  simp_rw [mom, ← Finset.mul_sum, Finset.sum_add_distrib]
  unfold rows flipV mass
  simp only [Prod.swap_prod_mk, ← Finset.mul_sum]
  ring

#print axioms fourth
#print axioms pack_entry
end Qutrit

namespace Qutrit
open scoped ComplexConjugate
open Matrix
def swapOp (M : Op) : Op := M.submatrix Prod.swap Prod.swap

theorem Sep.flip {M : Op} (hm : Sep M) : Sep (swapOp M) := by
  induction hm with
  | zero => exact Sep.zero
  | product a b =>
    have he : swapOp (outer (productVec a b)) = outer (productVec b a) := by
      ext i j
      simp [swapOp, outer, Matrix.vecMulVec_apply, productVec, mul_comm]
    rw [he]
    exact Sep.product _ _
  | add _ _ ih ik => exact Sep.add ih ik
  | scale hr _ ih => exact Sep.scale hr ih

theorem mass_flip (v : Ket) : mass (flipV v) = mass v := by
  unfold mass flipV
  exact Finset.sum_comm

theorem pack_pair (v : Ket) :
    pack v + swapOp (pack (flipV v)) = (8 : ℝ) • ((mass v) • (1 : Op) - outer v) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h1 : (1 : Op) (i,j) (k,l) = delta i k * delta j l := by
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [one_apply, delta, hi, hj]
  simp only [Matrix.add_apply, swapOp, Matrix.submatrix_apply, Prod.swap_prod_mk,
    pack_entry, mass_flip, Matrix.smul_apply, Matrix.sub_apply, h1, outer,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.real_smul, smul_eq_mul]
  have hf : flipV (flipV v) = v := rfl
  rw [hf]
  simp only [flipV, Prod.swap_prod_mk, Complex.ofReal_ofNat]
  ring

/-- Sum of 72 explicit product contributions, with scalar 1/8. -/
theorem pure_complement (v : Ket) : Sep (mass v • (1 : Op) - outer v) := by
  have hh := Sep.add (sep_pack v) (sep_pack (flipV v)).flip
  rw [pack_pair] at hh
  have hs := Sep.scale (show 0 ≤ (8 : ℝ)⁻¹ by norm_num) hh
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_smul] using hs

#print axioms pure_complement
end Qutrit
