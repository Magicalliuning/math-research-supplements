import Mathlib.Tactic

namespace Erdos564GridRecursion

open Finset

/-- When each pair permits at least one direction, a uniform upper bound on
outdegrees bounds the number of cells. -/
theorem directed_count {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (admissible : ι → ι → Prop) [DecidableRel admissible] (t : ℕ)
    (orient : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → admissible i j ∨ admissible j i)
    (degree : ∀ i ∈ s, (s.filter (admissible i)).card ≤ t) :
    s.card ≤ 2*t+1 := by
  let w (i j : ι) : ℕ := if admissible i j then 1 else 0
  have bound : (∑ i ∈ s, ∑ j ∈ s, w i j) ≤ s.card * t := by
    calc
      _ ≤ ∑ _i ∈ s, t := by
        apply sum_le_sum
        intro i hi
        simpa only [w, card_filter] using degree i hi
      _ = _ := by simp
  have point (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (if i = j then 0 else 1 : ℕ) ≤ w i j + w j i := by
    by_cases eq : i = j
    · simp [eq]
    · rcases orient i hi j hj eq with h | h <;> simp [w, eq, h]
  have total : s.card * (s.card - 1) ≤
      (∑ i ∈ s, ∑ j ∈ s, (w i j + w j i)) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else 1 : ℕ) := by
        symm
        calc
          _ = ∑ _i ∈ s, (s.card - 1) := by
            apply sum_congr rfl
            intro i hi
            rw [← sum_erase_add _ _ hi]
            calc
              _ = ∑ _j ∈ s.erase i, 1 := by
                simp only [if_true, add_zero]
                apply sum_congr rfl
                intro j hj
                simp [(ne_of_mem_erase hj).symm]
              _ = _ := by simp [card_erase_of_mem hi]
          _ = _ := by simp
      _ ≤ _ := sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
  simp_rw [sum_add_distrib] at total
  have rev : (∑ i ∈ s, ∑ j ∈ s, w j i) = ∑ i ∈ s, ∑ j ∈ s, w i j := sum_comm
  rw [rev] at total
  by_contra! h
  have npos : 0 < s.card := by omega
  have bigger : s.card * (2*t) < s.card * (s.card-1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) npos
  have twice : s.card*(2*t) = s.card*t + s.card*t := by ring
  omega

/-- Two subtrees each exceeding half a parent's capacity cannot be joined
in the corresponding colour. -/
theorem no_merge (a x y : ℕ) (hx : a < 2*x) (hy : a < 2*y) : ¬ x+y ≤ a := by
  omega

theorem cheap_square (t : ℕ) : (2*t+1)^2 ≤ 9^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (2*(t+1)+1)^2 ≤ 9*(2*t+1)^2 := by nlinarith [Nat.zero_le t]
      _ ≤ 9*9^t := Nat.mul_le_mul_left 9 ih
      _ = 9^(t+1) := by rw [pow_succ, Nat.mul_comm]

/-- Descent on the sum of the two capacities. The size threshold is an
arbitrary monotone function, so rounding choices stay outside the lemma. -/
theorem stable_restriction {ι : Type*} (f : ℕ → ℕ) (mono : Monotone f)
    (weight : Finset ι → ℕ) (rounds : ℕ) (root : Finset ι)
    (budget : weight root ≤ rounds) :
    ∃ s ⊆ root, ∃ j ≤ rounds, f^[j] root.card ≤ s.card ∧
      ∀ t ⊆ s, f s.card ≤ t.card → weight s ≤ weight t := by
  classical
  induction rounds generalizing root with
  | zero =>
    exact ⟨root, Subset.rfl, 0, le_rfl, le_rfl, fun _ _ _ => by omega⟩
  | succ rounds ih =>
    by_cases stable : ∀ t ⊆ root, f root.card ≤ t.card → weight root ≤ weight t
    · exact ⟨root, Subset.rfl, 0, Nat.zero_le _, le_rfl, stable⟩
    push Not at stable
    obtain ⟨t, sub, large, drop⟩ := stable
    obtain ⟨s, st, j, hj, sizes, holds⟩ := ih t (by omega)
    refine ⟨s, st.trans sub, j+1, by omega, ?_, holds⟩
    rw [Function.iterate_succ_apply]
    exact ((mono.iterate j) large).trans sizes

/-- A vertex outside a largest avoiding set must introduce a forbidden edge
whose remaining vertices lie in that set. -/
theorem maximal_hit {ι : Type*} [DecidableEq ι] (edges : Finset (Finset ι))
    (w s : Finset ι) (z : ι) (sw : s ⊆ w) (zw : z ∈ w) (zs : z ∉ s)
    (free : ∀ e ∈ edges, ¬ e ⊆ s)
    (largest : ∀ t ⊆ w, (∀ e ∈ edges, ¬ e ⊆ t) → t.card ≤ s.card) :
    ∃ e ∈ edges, z ∈ e ∧ e.erase z ⊆ s := by
  classical
  have bad : ¬ ∀ e ∈ edges, ¬ e ⊆ insert z s := by
    intro hf
    have cap := largest (insert z s) (insert_subset zw sw) hf
    rw [card_insert_of_notMem zs] at cap
    omega
  push Not at bad
  obtain ⟨e, he, subset⟩ := bad
  refine ⟨e, he, ?_, ?_⟩
  · by_contra hz
    apply free e he
    intro x hx
    exact (mem_insert.mp (subset hx)).resolve_left (by rintro rfl; exact hz hx)
  · intro x hx
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    exact (mem_insert.mp (subset mem)).resolve_left ne

theorem capacity_loss (p q m : ℝ) {big small : ℝ}
    (optimum : small - m*q ≤ big - m*p) : m*(p-q) ≤ big-small := by linarith

/-- Upper bound on representatives landing in a small record class.
The classes may be chosen after all the other representatives are fixed. -/
theorem small_fibres {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (labels : Finset κ) (record : ι → κ) (t : ℕ)
    (maps : ∀ x ∈ s, record x ∈ labels) :
    let fibre := fun l => s.filter (fun x => record x = l)
    (s.filter (fun x => (fibre (record x)).card < t)).card ≤ labels.card*t := by
  dsimp only
  let piece (l : κ) := s.filter (fun x => record x = l)
  let keep (l : κ) := if (piece l).card < t then piece l else ∅
  calc
    _ ≤ (labels.biUnion keep).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx, ht⟩ := mem_filter.mp hx
      apply mem_biUnion.mpr
      refine ⟨record x, maps x hx, ?_⟩
      have light : (piece (record x)).card < t := ht
      rw [show keep (record x) = piece (record x) from if_pos light]
      exact mem_filter.mpr ⟨hx, rfl⟩
    _ ≤ ∑ l ∈ labels, (keep l).card := card_biUnion_le
    _ ≤ ∑ _l ∈ labels, t := by
      apply sum_le_sum
      intro l _
      by_cases h : (piece l).card < t
      · simpa only [keep, if_pos h] using h.le
      · simp [keep, h]
    _ = _ := by simp

theorem replace_gain (h d size out : ℕ)
    (fibre : h ≤ size + d) (many : d < out) : h < size + out := by omega

/-- A class of relative size at least 1/B costs at least one unit of capacity
at each step. No depth or balance assumption is needed. -/
theorem branching_bound {ι : Type*} (root : Finset ι) (weight : Finset ι → ℕ)
    (B : ℕ) (pos : 1 ≤ B)
    (step : ∀ s ⊆ root, 1 < s.card →
      ∃ t ⊆ s, s.card ≤ B*t.card ∧ weight t < weight s) :
    root.card ≤ B^(weight root) := by
  suffices h : ∀ n (s : Finset ι), s ⊆ root → weight s = n → s.card ≤ B^n by
    exact h _ root Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s sub eq
    by_cases small : s.card ≤ 1
    · exact small.trans (Nat.one_le_pow _ _ pos)
    obtain ⟨t, ts, size, drop⟩ := step s sub (by omega)
    calc
      s.card ≤ B*t.card := size
      _ ≤ B*B^(weight t) := Nat.mul_le_mul_left _ (ih _ (by omega) t (ts.trans sub) rfl)
      _ = B^(weight t + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ B^n := Nat.pow_le_pow_right pos (by omega)

/-- Almost equal numbers of clique extensions at all faces turn weighted
coverage of the cliques into a bound on the number of edited faces. -/
theorem weighted_edits {ι : Type*} (all edits : Finset ι) (w : ι → ℝ)
    {low high density : ℝ} (nonneg : 0 ≤ density)
    (lower : ∀ i ∈ all, low ≤ w i) (upper : ∀ i ∈ edits, w i ≤ high)
    (cover : density*(∑ i ∈ all, w i) ≤ ∑ i ∈ edits, w i) :
    density*(all.card*low) ≤ edits.card*high := by
  calc
    _ ≤ density*(∑ i ∈ all, w i) := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      simpa using sum_le_sum lower
    _ ≤ _ := cover
    _ ≤ edits.card*high := by simpa using sum_le_sum upper

/-- The number of additional triple coordinates supported on v vertices
after one specified face is fixed, multiplied by six. -/
theorem triple_factor (v : ℤ) :
    v*(v-1)*(v-2)-6 = (v-3)*(v^2+2) := by ring

#print axioms directed_count
#print axioms no_merge
#print axioms cheap_square
#print axioms stable_restriction
#print axioms maximal_hit
#print axioms capacity_loss
#print axioms small_fibres
#print axioms replace_gain
#print axioms branching_bound
#print axioms weighted_edits
#print axioms triple_factor

end Erdos564GridRecursion
