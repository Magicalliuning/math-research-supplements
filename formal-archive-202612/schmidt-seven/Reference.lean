import Pair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Exact factorization of the normalized fourth moment of a basis encoding. -/
open scoped BigOperators ComplexConjugate
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
noncomputable section
namespace S7
variable {I : Type} {m n : ℕ}

abbrev Edge (I : Type) := I × I
abbrev Quad (I : Type) := (Edge I × Edge I) × (Edge I × Edge I)

def basis (z : I → Bits n) : Col n I := fun y i => if y = z i then 1 else 0

def bitEntry (u : I → Bool) (j : Fin 4) (e : Edge I) : ℂ :=
  let b := xor (u e.1) (pauliFlips j)
  if b = u e.2 then pauliPhase j b else 0

def bitMoment (u : I → Bool) (k : Quad I) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ j : Fin 4, corr (corr (bitEntry u j)) k

theorem block_basis (z : I → Bits n) (p : Word n) (e : Edge I) :
    block (basis z) p e = ∏ j, bitEntry (fun i => z i j) (p j) e := by
  unfold block
  rw [Finset.sum_eq_single (z e.1)]
  · simp only [piece, basis, if_true, map_one, one_mul, mul_ite, mul_one, mul_zero]
    simp only [bitEntry, Fintype.prod_ite_zero]
    unfold ph
    by_cases h : src p (z e.1) = z e.2
    · rw [if_pos h]
      split
      · rfl
      · rename_i hh
        exact (hh (fun i => congrFun h i)).elim
    · rw [if_neg h]
      split
      · rename_i hh
        exact (h (funext hh)).elim
      · rfl
  · intro y _ h
    simp [piece, basis, h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem feature_basis (z : I → Bits n) (k : Quad I) :
    feature (basis z) k = ∏ j : Fin n, bitMoment (fun i => z i j) k := by
  unfold feature moment avg scale bitMoment
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_sum, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  congr 1
  apply Fintype.sum_congr
  intro p
  simp only [corr, block_basis, map_prod, map_mul, Finset.prod_mul_distrib]

theorem bitMoment_zero (k : Quad I) : bitMoment (fun _ : I => false) k = 1 := by
  unfold bitMoment
  rw [Fin.sum_univ_four]
  norm_num [corr, bitEntry, pauliFlips, pauliPhase]

theorem highBit (hn : 3 ≤ n) (i : Fin 7) : i.val.testBit n = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le (show i.val < 2 ^ 3 by omega) (Nat.pow_le_pow_right (by decide) hn)

theorem bin_inj (hn : 3 ≤ n) : Function.Injective (binBasis n) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases h : r < n
  · exact congrFun hij ⟨r, h⟩
  · have hr : 3 ≤ r := le_trans hn (le_of_not_gt h)
    rw [highBit hr, highBit hr]

theorem feature_ref_succ (hn : 3 ≤ n) :
    feature (basis (binBasis (n+1))) = feature (basis (binBasis n)) := by
  funext k
  rw [feature_basis, feature_basis, Fin.prod_univ_castSucc]
  have hz : (fun i => binBasis (n+1) i (Fin.last n)) = fun _ => false :=
    funext (highBit hn)
  rw [hz, bitMoment_zero, mul_one]
  rfl

theorem feature_ref (hn : 3 ≤ n) :
    feature (basis (binBasis n)) = feature (basis (binBasis 3)) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (feature_ref_succ hj).trans ih

theorem psiCB_eq (m n : ℕ) (w : Fin 7 → ℝ) :
    psiCB m n w = state w (basis (binBasis m)) (basis (binBasis n)) := by
  funext xy
  rcases xy with ⟨x, y⟩
  simp only [psiCB, state, coef, basis]
  apply Fintype.sum_congr
  intro j
  by_cases hx : x = binBasis m j <;> by_cases hy : y = binBasis n j <;> simp [hx, hy]

/-- No local unitary appears here. The computational reference has exactly the
same fourth moment on every pair of registers of size at least three. -/
theorem reference (hm : 3 ≤ m) (hn : 3 ≤ n) (w : Fin 7 → ℝ) :
    stabilizerPurity (psiCB m n w) = stabilizerPurity (psiCB 3 3 w) := by
  rw [psiCB_eq, psiCB_eq, purity_re, purity_re, feature_ref hm, feature_ref hn]

end S7
#print axioms S7.reference
