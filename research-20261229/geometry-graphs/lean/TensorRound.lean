import ColumnRound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators

/-! A tensor-product rounding lemma. The objective may be different for each row.
No simultaneous choice for different objectives is needed. -/

namespace LatticeMix

open Finset

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Point (d : ℕ) := Fin d → ℝ

def embed {d} (z : Site d) : Point d := fun j => z j

def CellLinear {d : ℕ} (C : Point d → ℝ) : Prop :=
  ∀ (x : Point d) (j : Fin d), C x =
    (1 - Int.fract (x j)) * C (Function.update x j (⌊x j⌋ : ℝ)) +
    Int.fract (x j) * C (Function.update x j ((⌊x j⌋+1 : ℤ) : ℝ))

theorem round_matrix {d n : ℕ} (x : Fin n → Point d) (C : Fin n → Point d → ℝ)
    (hs : ∀ j, ∑ i, x i j = 0) (hC : ∀ i, CellLinear (C i)) :
    ∃ z : Fin n → Site d, (∀ j, ∑ i, z i j = 0) ∧
      (∀ i j, |x i j - z i j| < 1) ∧ ∑ i, C i (embed (z i)) ≤ ∑ i, C i (x i) := by
  have aux (s : Finset (Fin d)) : ∃ y : Fin n → Point d,
      (∀ j, ∑ i, y i j = 0) ∧
      (∀ i j, |x i j - y i j| < 1) ∧
      (∀ i j, j ∉ s → y i j = x i j) ∧
      (∀ i j, j ∈ s → ∃ m : ℤ, y i j = (m : ℝ)) ∧
      ∑ i, C i (y i) ≤ ∑ i, C i (x i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hs,by simp,by simp,by simp,le_rfl⟩
    | @insert j s hj ih =>
      obtain ⟨y,h₁,h₂,h₃,h₄,h₅⟩ := ih
      let D (i : Fin n) (m : ℤ) := C i (Function.update (y i) j (m : ℝ))
      obtain ⟨u,hu,ha,hb⟩ := round_column (fun i => y i j) D (h₁ j)
      refine ⟨fun i => Function.update (y i) j (u i : ℝ),?_,?_,?_,?_,?_⟩
      · intro k
        by_cases he : k = j
        · subst k
          simp only [Function.update_self]
          exact_mod_cast hu
        simpa only [Function.update_of_ne he] using h₁ k
      · intro i k
        by_cases he : k = j
        · subst k
          simp only [Function.update_self,← h₃ i j hj]
          exact ha i
        simpa only [Function.update_of_ne he] using h₂ i k
      · intro i k hn
        rw [mem_insert,not_or] at hn
        simp only [Function.update_of_ne hn.1]
        exact h₃ i k hn.2
      · intro i k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨u i,Function.update_self ..⟩
        simp only [Function.update_of_ne (show k ≠ j from fun he => hj (he ▸ hk))]
        exact h₄ i k hk
      · refine hb.trans (le_trans ?_ h₅)
        exact le_of_eq (sum_congr rfl fun i _ => (hC i (y i) j).symm)
  obtain ⟨y,h₁,h₂,_,h₄,h₅⟩ := aux univ
  choose z hz using (fun i j => h₄ i j (mem_univ j))
  have he : y = fun i => embed (z i) := funext fun i => funext (hz i)
  subst y
  refine ⟨z,?_,h₂,h₅⟩
  intro j
  have ht : ∑ i, (z i j : ℝ) = 0 := h₁ j
  exact_mod_cast ht

/-- A single-row maximum principle obtained by attaching an opposite dummy row. -/
theorem local_upper {d : ℕ} {C : Point d → ℝ} (hC : CellLinear C) (x : Point d) :
    ∃ z : Site d, (∀ j, |x j - z j| < 1) ∧ C x ≤ C (embed z) := by
  let y : Fin 2 → Point d := fun i => if i = 0 then x else -x
  let F (i : Fin 2) (u : Point d) := if i = 0 then -C u else (0 : ℝ)
  have hs (j : Fin d) : ∑ i, y i j = 0 := by simp [Fin.sum_univ_two,y]
  have hf (i) : CellLinear (F i) := by
    intro u j
    by_cases hi : i = 0
    · simp only [F,if_pos hi]
      linarith [hC u j]
    simp [F,hi]
  obtain ⟨z,_,ha,hb⟩ := round_matrix y F hs hf
  refine ⟨z 0,?_,?_⟩
  · simpa [y] using ha 0
  · simpa [F,y,Fin.sum_univ_two] using hb

noncomputable def hat (a : ℤ) (u : ℝ) := max (1 - |u - a|) 0

theorem kronecker (a b : ℤ) : hat a (b : ℝ) = if b = a then 1 else 0 := by
  unfold hat
  split_ifs with he
  · simp [he]
  have h : (1 : ℝ) ≤ |(b : ℝ) - a| := by
    rcases lt_or_gt_of_ne he with h|h
    · have hl : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
      linarith [neg_le_abs ((b : ℝ) - a)]
    have hl : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith [le_abs_self ((b : ℝ) - a)]
  exact max_eq_right (by linarith)

theorem hat_step (a : ℤ) (u : ℝ) :
    hat a u = (1 - Int.fract u) * hat a (⌊u⌋ : ℝ) +
        Int.fract u * hat a ((⌊u⌋+1 : ℤ) : ℝ) := by
  rw [kronecker,kronecker]
  have hl := Int.floor_le u
  have hr := Int.lt_floor_add_one u
  unfold hat
  by_cases h : ⌊u⌋ = a
  · subst a
    rw [if_pos rfl,if_neg (by omega), abs_of_nonneg (by linarith),
      max_eq_left (by linarith)]
    unfold Int.fract
    ring
  by_cases he : ⌊u⌋ + 1 = a
  · subst a
    rw [if_neg h,if_pos rfl,Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    unfold Int.fract
    ring
  rw [if_neg h,if_neg he,mul_zero,mul_zero,add_zero,max_eq_right]
  rcases lt_or_gt_of_ne h with h'|h'
  · have hh : (⌊u⌋ : ℝ) + 2 ≤ a := by exact_mod_cast (show ⌊u⌋ + 2 ≤ a by omega)
    linarith [neg_le_abs (u - (a : ℝ))]
  have hh : (a : ℝ) + 1 ≤ ⌊u⌋ := by exact_mod_cast (show a + 1 ≤ ⌊u⌋ by omega)
  linarith [le_abs_self (u - (a : ℝ))]

noncomputable def basis {d} (z : Site d) (x : Point d) : ℝ := ∏ j, hat (z j) (x j)

theorem basis_linear {d} (z : Site d) : CellLinear (basis z) := by
  intro x j
  let P := ∏ k ∈ univ.erase j, hat (z k) (x k)
  have he (t : ℝ) : basis z (Function.update x j t) = hat (z j) t * P := by
    unfold basis
    rw [← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  have h : basis z x = hat (z j) (x j) * P :=
    (mul_prod_erase univ (fun k => hat (z k) (x k)) (mem_univ j)).symm
  rw [h,he,he,hat_step (z j) (x j)]
  ring

noncomputable def tensor {d} (S : Finset (Site d)) (a : Site d → ℤ) (x : Point d) : ℝ :=
  ∑ z ∈ S, (a z : ℝ) * basis z x

theorem tensor_linear {d} (S : Finset (Site d)) (a : Site d → ℤ) :
    CellLinear (tensor S a) := by
  intro x j
  unfold tensor
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [basis_linear z x j]
  ring

theorem tensor_node {d} (S : Finset (Site d)) (a : Site d → ℤ) {w : Site d} (hw : w ∈ S) :
    tensor S a (embed w) = (a w : ℝ) := by
  unfold tensor
  rw [sum_eq_single_of_mem w hw]
  · simp [basis,embed,kronecker]
  intro z _ hn
  have h : ∃ j, w j ≠ z j := by
    by_contra! he
    exact hn (funext he).symm
  obtain ⟨j,hj⟩ := h
  unfold basis
  rw [prod_eq_zero (mem_univ j) (by simp [embed,kronecker,hj]),mul_zero]

#print axioms round_matrix
#print axioms tensor_linear
#print axioms tensor_node

end LatticeMix
