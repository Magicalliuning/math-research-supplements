import Mathlib

/-! Positive avoidance probabilities for graph-constrained rounding. -/

namespace Erdos66Exclusion
open Finset

variable {V : Type*} [DecidableEq V]

private theorem multiply_steps (Z : Finset V → ℝ) (w : V → ℝ) (T B D : Finset V)
    (hw : ∀ x, w x < 1) (disj : Disjoint B D) (sub : B ∪ D ⊆ T)
    (step : ∀ U ⊆ T, ∀ x ∈ T, x ∉ U → (1-w x)*Z U ≤ Z (insert x U)) :
    (∏ x ∈ D, (1-w x)) * Z B ≤ Z (B ∪ D) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have smaller : B ∪ D ⊆ T := (union_subset_union_right (subset_insert x D)).trans sub
    have apart : Disjoint B D := disj.mono_right (subset_insert x D)
    have xb : x ∉ B := fun h => disjoint_left.mp disj h (mem_insert_self _ _)
    have next := step (B ∪ D) smaller x (sub (mem_union_right B (mem_insert_self x D)))
      (fun h => (mem_union.mp h).elim xb hx)
    rw [prod_insert hx, mul_assoc, union_insert]
    exact (mul_le_mul_of_nonneg_left (ih apart smaller) (sub_nonneg.mpr (hw x).le)).trans next

/-- The exclusion-polynomial recursion and the local probability budgets
give a strictly positive avoidance weight and the one-vertex ratio bound
on every finite induced window. -/
theorem avoidance (Z : Finset V → ℝ) (p w : V → ℝ) (G : V → Finset V)
    (one : Z ∅ = 1) (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, w x < 1)
    (rec : ∀ W x, x ∉ W → Z (insert x W) = Z W - p x * Z (W \ G x))
    (budget : ∀ W x, x ∉ W → p x ≤ w x * ∏ y ∈ W ∩ G x, (1-w y)) :
    ∀ T : Finset V, 0 < Z T ∧ ∀ x ∈ T, (1-w x) * Z (T.erase x) ≤ Z T := by
  classical
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have ratio (x : V) (hx : x ∈ T) : (1-w x)*Z (T.erase x) ≤ Z T := by
      let W := T.erase x
      have Wlt : W ⊂ T := erase_ssubset hx
      have out : x ∉ W := notMem_erase _ _
      have pos := (ih W Wlt).1
      let D := W ∩ G x
      let B := W \ G x
      have splitW : B ∪ D = W := by ext y; simp [B,D]; tauto
      have sep : Disjoint B D := by
        exact disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hy).2 (mem_inter.mp hz).2
      have steps (U : Finset V) (hU : U ⊆ W) (v : V) (hv : v ∈ W) (hn : v ∉ U) :
          (1-w v)*Z U ≤ Z (insert v U) := by
        have sub := (insert_subset hv hU).trans_ssubset Wlt
        simpa [hn] using (ih (insert v U) sub).2 v (mem_insert_self _ _)
      have chain := multiply_steps Z w W B D hw sep (by rw [splitW]) steps
      rw [splitW] at chain
      have bpos := (ih B ((sdiff_subset : B ⊆ W).trans_ssubset Wlt)).1
      have wn : 0 ≤ w x := by
        have h := budget ∅ x (notMem_empty x)
        simpa using (hp x).trans h
      have h := mul_le_mul_of_nonneg_right (budget W x out) bpos.le
      change p x * Z B ≤ (w x * ∏ y ∈ D, (1-w y)) * Z B at h
      rw [mul_assoc] at h
      have bound := h.trans (mul_le_mul_of_nonneg_left chain wn)
      have restore : insert x W = T := insert_erase hx
      have eq := rec W x out
      rw [restore] at eq
      change Z T = Z W - p x * Z B at eq
      change (1-w x) * Z W ≤ Z T
      linarith
    refine ⟨?_,ratio⟩
    rcases T.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h,one]; norm_num
    · exact (mul_pos (sub_pos.mpr (hw x)) (ih (T.erase x) (erase_ssubset hx)).1).trans_le (ratio x hx)

/-- Every genuine avoidance law obeying this recursion has at most the
independent empty-set probability, including at a zero of the polynomial. -/
theorem empty_product (Z : Finset V → ℝ) (p : V → ℝ) (G : V → Set V)
    [∀ x, DecidablePred (· ∉ G x)]
    (one : Z ∅ = 1) (anti : Antitone Z) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (rec : ∀ W x, x ∉ W → Z (insert x W) =
      Z W - p x * Z (W.filter fun v => v ∉ G x)) :
    ∀ W, Z W ≤ ∏ x ∈ W, (1-p x) := by
  classical
  intro W
  induction W using Finset.induction_on with
  | empty => simp [one]
  | @insert x W hx ih =>
    rw [rec W x hx,prod_insert hx]
    have cmp := anti (filter_subset (fun v => v ∉ G x) W)
    have h := mul_le_mul_of_nonneg_left cmp (hp x).1
    exact (show Z W - p x * Z (W.filter fun v => v ∉ G x) ≤ (1-p x)*Z W by linarith).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp x).2))

omit [DecidableEq V] in
/-- If selecting a vertex forces a finite set to be empty, the sum of
that set's intensities is bounded by minus the log of the vertex intensity. -/
theorem neighbor_mass (F : Finset V) (p : V → ℝ) {q : ℝ} (pos : 0 < q)
    (prob : ∀ v ∈ F, p v ≤ 1) (event : q ≤ ∏ v ∈ F, (1-p v)) :
    (∑ v ∈ F, p v) ≤ -Real.log q := by
  have cmp : (∏ v ∈ F, (1-p v)) ≤ ∏ v ∈ F, Real.exp (-p v) := by
    exact prod_le_prod (fun v hv => sub_nonneg.mpr (prob v hv))
      (fun v _ => by linarith [Real.add_one_le_exp (-p v)])
  rw [← Real.exp_sum, sum_neg_distrib] at cmp
  have logbound := Real.log_le_log pos (event.trans cmp)
  rw [Real.log_exp] at logbound
  linarith

end Erdos66Exclusion

#print axioms Erdos66Exclusion.avoidance
#print axioms Erdos66Exclusion.empty_product
#print axioms Erdos66Exclusion.neighbor_mass
