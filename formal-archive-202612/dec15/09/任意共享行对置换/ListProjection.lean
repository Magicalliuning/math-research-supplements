import Mathlib.Tactic

namespace Erdos564ListProjection
open Finset
open scoped Classical

/-- Multiplicity version of the coordinate-line estimate.
    W carries word counts, L carries minima on lines. The assumption is
    the unweighted line bound at every positive level. -/
theorem weighted_lines {α β : Type} (W : Finset α) (L : Finset β)
    (weight : α → ℕ) (cost : β → ℕ) (d : ℕ)
    (layers : ∀ u : ℕ, (L.filter fun l => u < cost l).card ≤
      d * (W.filter fun w => u < weight w).card) :
    ∑ l ∈ L, cost l ≤ d * ∑ w ∈ W, weight w := by
  have step {γ : Type} (S : Finset γ) (f : γ → ℕ) (u : ℕ) :
      ∑ i ∈ S, min (f i) (u+1) =
        (∑ i ∈ S, min (f i) u) + (S.filter fun i => u < f i).card := by
    calc
      _ = ∑ i ∈ S, (min (f i) u + if u < f i then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  have trunc (u : ℕ) : ∑ l ∈ L, min (cost l) u ≤
      d * ∑ w ∈ W, min (weight w) u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [step L cost u, step W weight u, Nat.mul_add]
      exact Nat.add_le_add ih (layers u)
  have he : ∑ l ∈ L, cost l = ∑ l ∈ L, min (cost l) (L.sup cost) := by
    exact sum_congr rfl fun l hl => (min_eq_left (le_sup hl)).symm
  rw [he]
  exact (trunc _).trans (Nat.mul_le_mul_left d
    (sum_le_sum fun w _ => min_le_left _ _))

/-- On each two-dimensional slice, after compression there are at least
    as many full transverse lines as before. -/
theorem compress_slice {α β : Type*} (I : Finset α) (U : Finset β)
    (S : α → Finset β) (b : ℕ) (hb : ∀ i ∈ I, (S i).card ≤ b)
    (hi : I.Nonempty) :
    (U.filter fun x => ∀ i ∈ I, x ∈ S i).card ≤
      ((range b).filter fun j => ∀ i ∈ I, j < (S i).card).card := by
  let J := U.filter fun x => ∀ i ∈ I, x ∈ S i
  have h (i : α) (hI : i ∈ I) : J.card ≤ (S i).card :=
    card_le_card fun x hx => (mem_filter.mp hx).2 i hI
  obtain ⟨i, hI⟩ := hi
  calc
    _ = (range J.card).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le hj'
        ((h i hI).trans (hb i hI))), fun a ha => lt_of_lt_of_le hj' (h a ha)⟩

/-- All cross edges use the same symbol. The sum is largest when their
    target multiplicities are concentrated at just one symbol. -/
theorem symbol_budget {α : Type*} (S : Finset α) (m : α → ℕ) :
    (∑ i ∈ S, (2:ℕ) ^ m i) + 1 ≤ 2 ^ (∑ i ∈ S, m i) + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, pow_add]
    have hp (u v : ℕ) : (2:ℕ)^u + 2^v ≤ 2^u * 2^v + 1 := by
      have hx : 1 ≤ (2:ℕ)^u := Nat.one_le_two_pow
      have hy : 1 ≤ (2:ℕ)^v := Nat.one_le_two_pow
      nlinarith
    have hh := hp (m i) (∑ j ∈ S, m j)
    omega

theorem margins :
    (11/12:ℚ)^2 < 15/16 ∧ (2:ℚ)/32/6 < 1/72 ∧
    (3:ℚ)*(1-2/32) > 5/2 ∧ (2:ℚ)/320 < 1/32 ∧
    (1:ℚ)/50 < 23/1000 ∧ (27:ℚ)/1000 < 1/32 := by
  norm_num

theorem copied_labels (ε : ℝ) (h : 0 ≤ ε) (m u P : ℕ)
    (colors : ℝ) (hc : 0 < colors) (hu : colors ^ m ≤ 2 ^ u) :
    ((ε/4)^(2*P))^u ≤ ((ε/2)^u / colors^m)^(P*2) := by
  have ha : (ε/4)^u ≤ (ε/2)^u / colors^m := by
    apply (le_div_iff₀ (by positivity : 0 < colors^m)).2
    calc
      _ ≤ (ε/4)^u * 2^u := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [← mul_pow]; ring_nf
  rw [← pow_mul, show 2*P*u = u*(P*2) by ring, pow_mul]
  exact pow_le_pow_left₀ (by positivity) ha _

#print axioms weighted_lines
#print axioms compress_slice
#print axioms symbol_budget
#print axioms margins
#print axioms copied_labels
end Erdos564ListProjection
