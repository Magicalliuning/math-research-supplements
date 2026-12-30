import Mathlib.Tactic

/- Local proof obligations for first disagreement and the last vertex. -/
namespace PivotWords

theorem minority (u v : Bool) (h : u ≠ v) : v = !u := by
  cases u <;> cases v <;> simp_all

theorem flip_preserves (a b c d : Bool) :
    ((a ^^ c ^^ d) = (b ^^ c ^^ d)) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The order bit indicates that the singleton is later than both other vertices. -/
theorem first_test (outer other inner parity later : Bool)
    (ho : outer = other) (hi : outer ≠ inner) :
    let answer := parity ^^ (if later then inner else outer)
    let read := fun a => (parity ^^ a ^^ later) && !(parity ^^ inner ^^ later)
    answer = read outer ∧ answer = read other := by
  subst other
  rw [minority outer inner hi]
  cases outer <;> cases parity <;> cases later <;> decide

theorem departing (a b v p : Bool) (h : v ≠ a) (hb : a = b) :
    ((a ^^ p) && !(v ^^ p)) = (b ^^ p) := by
  subst b
  cases a <;> cases v <;> cases p <;> simp_all

theorem chain_budget {s r d : ℕ} (hd : 1 ≤ d) (hr : r ≤ s) :
    r + 2*d*(2*r-1) ≤ 5*d*s := by
  have h1 := Nat.mul_le_mul_left (2*d) (show 2*r-1 ≤ 2*s by omega)
  have h2 := Nat.mul_le_mul_right s hd
  nlinarith

theorem group_budget {s d t P B m y z n : ℕ} (hst : s ≤ t)
    (h₁ : m-1 ≤ B*y) (h₂ : y ≤ P*z)
    (h₃ : z ≤ (1+5*d*s)*n) :
    m-1 ≤ B*P*(1+5*d*t)*n := by
  have h := Nat.mul_le_mul_left (5*d) hst
  have h₄ := Nat.mul_le_mul_right n (Nat.add_le_add_left h 1)
  calc
    m-1 ≤ B*y := h₁
    _ ≤ B*(P*z) := Nat.mul_le_mul_left B h₂
    _ ≤ B*(P*((1+5*d*t)*n)) := Nat.mul_le_mul_left B (Nat.mul_le_mul_left P (h₃.trans h₄))
    _ = _ := by ring

theorem reservoir_step {m n K L : ℕ} (hk : 0 < K) (hm : 1+K*L ≤ m)
    (h : m-1 ≤ K*n) : L ≤ n := by
  by_contra! ht
  have hlt := Nat.mul_lt_mul_of_pos_left ht hk
  omega

/-- Count by signature and the two subsequence ranks, using all classes together. -/
theorem rank_count {n P a b : ℕ}
    (p : Fin n → Fin P) (inc : Fin n → Fin a) (dec : Fin n → Fin b)
    (step : ∀ i j, i < j → p i = p j → inc i < inc j ∨ dec i < dec j) :
    n ≤ P*a*b := by
  let f : Fin n → (Fin P × Fin a) × Fin b := fun i => ((p i, inc i), dec i)
  have hf : Function.Injective f := by
    intro i j h
    have e : (p i = p j ∧ inc i = inc j) ∧ dec i = dec j := by
      simpa only [f, Prod.mk.injEq] using h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rcases step i j hlt e.1.1 with hi | hd
      · exact False.elim ((ne_of_lt hi) e.1.2)
      · exact False.elim ((ne_of_lt hd) e.2)
    · exact heq
    · rcases step j i hgt e.1.1.symm with hi | hd
      · exact False.elim ((ne_of_lt hi) e.1.2.symm)
      · exact False.elim ((ne_of_lt hd) e.2.symm)
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem last_read (prior later : Bool) (base : ℕ) (h : prior = later)
    (f : ℕ → Bool) (stable : ∀ j, base < j → f j = prior) :
    ∀ j, base < j → f j = later := fun j hj => (stable j hj).trans h

theorem tree_pivot {m x y : ℕ} (h : m = x+y) :
    m-1 ≤ 2*max x y := by omega

theorem conflict_count {m M e : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : (2*M/m)*m - (2*M/m)^4*e ≤ M) :
    m^4/(16*M^3) ≤ e := by
  field_simp at h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem block_decision (b : Bool) :
    (if b then (true,true) else (false,false)) ≠ (false,true) := by
  cases b <;> decide

theorem decreasing_first {i j k : ℕ} (h : i < j) (h' : j < k) :
    min i j < min j k ∧ min i k < min j k := by omega

theorem two_doubled (a b : ℕ) (h : a ≠ b) :
    decide (a < b) ≠ decide (b < a) := by
  rcases lt_or_gt_of_ne h with hab | hba
  · simp [hab, not_lt.mpr hab.le]
  · simp [hba, not_lt.mpr hba.le]

theorem capacity_step (J k : ℕ) :
    (J*(k-2)+1) + (k-2) = (J+1)*(k-2)+1 := by
  rw [Nat.add_mul]
  omega

theorem target_loss {j n : ℕ} (hn : 2 ≤ n) :
    j*((2+(n-2)/j)-2)+2 ≤ n := by
  have h := Nat.mul_div_le (n-2) j
  rw [Nat.add_sub_cancel_left]
  omega

end PivotWords

#print axioms PivotWords.minority
#print axioms PivotWords.flip_preserves
#print axioms PivotWords.first_test
#print axioms PivotWords.departing
#print axioms PivotWords.chain_budget
#print axioms PivotWords.group_budget
#print axioms PivotWords.reservoir_step
#print axioms PivotWords.rank_count
#print axioms PivotWords.last_read
#print axioms PivotWords.tree_pivot
#print axioms PivotWords.conflict_count
#print axioms PivotWords.block_decision
#print axioms PivotWords.decreasing_first
#print axioms PivotWords.two_doubled
#print axioms PivotWords.capacity_step
#print axioms PivotWords.target_loss
