import Mathlib.Tactic.Module
import Slices

/-! Finite phase averaging for three arbitrary pairs of local vectors.
The identity keeps the diagonal coherent sum and removes all off-diagonal
cross terms. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit

def ζ : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

def turn (i : Fin 4) (x y z : Ket) : Ket := x + ζ i • y + conj (ζ i) • z

theorem four_turns (x y z : Ket) :
    (∑ i, outer (turn i x y z)) = (4 : ℝ) • (outer x + outer y + outer z) := by
  ext a b
  simp [outer, vecMulVec_apply, turn, ζ, Matrix.sum_apply, Fin.sum_univ_succ,
    Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

def diagKet (a b : Tri → LocalVec) : Ket :=
  productVec (a 0) (b 0) + productVec (a 1) (b 1) + productVec (a 2) (b 2)

def offPair (a b : Tri → LocalVec) (i j : Tri) : Op :=
  if i = j then 0 else outer (productVec (a i) (b j))

theorem phase_pair (a b : Tri → LocalVec) :
    Sep (outer (diagKet a b) + ∑ i, ∑ j, offPair a b i j) := by
  let D := diagKet a b
  let P (i j : Tri) := productVec (a i) (b j)
  let u (i : Fin 4) := turn i D (P 1 0) (P 0 1)
  let v (i : Fin 4) := turn i (P 2 0) 0 (P 2 1)
  let w (i : Fin 4) := turn i (P 0 2) (P 1 2) 0
  let A (i j : Fin 4) := a 0 + ζ i • a 1 + ζ j • a 2
  let B (i j : Fin 4) := b 0 + conj (ζ i) • b 1 + conj (ζ j) • b 2
  have unit (i : Fin 4) : ζ i * conj (ζ i) = 1 := by
    fin_cases i <;> simp [ζ]
  have he (i j : Fin 4) : turn j (u i) (v i) (w i) = productVec (A i j) (B i j) := by
    funext k
    simp only [A, B, u, v, w, P, D, turn, diagKet, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, productVec]
    linear_combination -(a 1 k.1 * b 1 k.2) * unit i - (a 2 k.1 * b 2 k.2) * unit j
  have hp : Sep (∑ i, ∑ j, outer (turn j (u i) (v i) (w i))) := by
    simp_rw [he]
    exact Sep.sum _ fun _ => Sep.sum _ fun _ => Sep.product _ _
  have hs : (∑ i, ∑ j, outer (turn j (u i) (v i) (w i))) =
      (16 : ℝ) • (outer (diagKet a b) + ∑ i, ∑ j, offPair a b i j) := by
    simp_rw [four_turns, ← Finset.smul_sum, Finset.sum_add_distrib]
    unfold u v w
    rw [four_turns, four_turns, four_turns]
    have h0 : outer 0 = 0 := by simp [outer]
    simp [offPair, Fin.sum_univ_succ, D, P, h0]
    module
  rw [hs] at hp
  have hh := Sep.scale (show 0 ≤ (16 : ℝ)⁻¹ by norm_num) hp
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (16 : ℝ) ≠ 0), one_smul] using hh

#print axioms phase_pair
end Qutrit
