import Mathlib.Tactic
namespace Erdos564Completion

/-- If two nonempty sets of holes do not admit distinct representatives,
they are the same singleton. -/
theorem same_hole {V : Type*} {A B : Set V} (ha : A.Nonempty) (hb : B.Nonempty)
    (blocked : ∀ x ∈ A, ∀ y ∈ B, x = y) :
    ∃ e, A = {e} ∧ B = {e} := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hxy := blocked x hx y hy
  refine ⟨x, ?_, ?_⟩
  · ext z
    change z ∈ A ↔ z = x
    exact ⟨fun hz => (blocked z hz y hy).trans hxy.symm, by rintro rfl; exact hx⟩
  · ext z
    change z ∈ B ↔ z = x
    exact ⟨fun hz => (blocked x hx z hz).symm, fun h => (h.trans hxy).symm ▸ hy⟩

theorem two_sources (R D red blue T : ℕ) (budget : red+blue ≤ 2*R)
    (gap : 3*T < D) (first : R + D ≤ red + 2*T) (second : R ≤ blue + T) :
    False := by omega

/-- Count disjoint charges outside the largest intersection. -/
theorem small_union (R D red blue L H u holes : ℕ)
    (big : 24 * L < D) (u_pos : 1 ≤ u)
    (budget : red + blue ≤ 2*R)
    (first : 6*R + (H-u)*(5*D) ≤ 6*red + 6*L)
    (second : R ≤ blue + L + holes)
    (cap : 3*holes ≤ H*D) : H < 2*u := by
  by_contra! bad
  have h₁ : H*D ≤ 2*((H-u)*D) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right D (by omega)
  have h₂ : D ≤ H*D := Nat.le_mul_of_pos_left D (by omega)
  rw [← mul_assoc, mul_comm (H-u) 5, mul_assoc] at first
  omega

theorem few_holes (H u r L : ℕ) (h : H ≤ 2*u) (b : u^r ≤ r^r * L) :
    H^r ≤ (2*r)^r * L := by
  calc
    _ ≤ (2*u)^r := Nat.pow_le_pow_left h r
    _ = 2^r * u^r := mul_pow _ _ _
    _ ≤ 2^r * (r^r * L) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Charge every touched vertex to its source via a disjoint set of red faces. -/
theorem charge {V E : Type*} [DecidableEq E] (T : Finset V) (X A : Finset E)
    (C : V → Finset E) (hA : A ⊆ X)
    (hC : ∀ v ∈ T, C v ⊆ X) (dis : ∀ v ∈ T, Disjoint A (C v))
    (apart : Set.PairwiseDisjoint (T : Set V) C)
    (d : ℕ) (low : ∀ v ∈ T, d ≤ (C v).card) :
    A.card + T.card*d ≤ X.card := by
  classical
  have h : Disjoint A (T.biUnion C) := by
    rw [Finset.disjoint_biUnion_right]
    exact dis
  have inc : A ∪ T.biUnion C ⊆ X :=
    Finset.union_subset hA (Finset.biUnion_subset.mpr hC)
  have bound := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint h, Finset.card_biUnion apart] at bound
  have q := Finset.sum_le_sum low
  simp only [Finset.sum_const, smul_eq_mul] at q
  exact le_trans (Nat.add_le_add_left q _) bound

theorem untouched (m t red : ℕ) (cost : red ≤ 2*t) (limit : 2*t ≤ m-3)
    (large : 5 ≤ m) : 2 ≤ m-1-red := by omega

/-- The labels of a candidate with two external vertices must all equal b.
Two internal vertices with that label preclude the candidate. -/
theorem two_both {U : Type*} (ℓ : U → Bool) (cross : U → U → Bool)
    (b : Bool) (x y : U) (hx : ℓ x = b) (hy : ℓ y = b)
    (rule : ℓ x = ℓ y → cross x y = !ℓ x) (mono : cross x y = b) : False := by
  have h := rule (hx.trans hy.symm)
  rw [mono, hx] at h
  cases b <;> contradiction

theorem mixed (inside outside m : ℕ) (h : inside + outside = m)
    (pos : 1 ≤ outside) (cross : inside < 2 ∨ outside < 2)
    (spare : outside < m-1) (chosen : outside = 1 → inside < m-1) : False := by omega

#print axioms same_hole
#print axioms two_sources
#print axioms small_union
#print axioms few_holes
#print axioms charge
#print axioms untouched
#print axioms two_both
#print axioms mixed
theorem double_count (n k : ℕ) :
    n.choose (k+2) * ((k+2)*(k+1)) = n*(n-1)*(n-2).choose k := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← mul_assoc, ← Nat.add_one_mul_choose_eq n (k+1), mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq n k]
      change (n+1+1) * ((n+1) * n.choose k) = (n+1+1)*(n+1)*n.choose k
      ring

theorem endpoint (a r m : ℕ) (hr : 2 ≤ r) (hm : a < m) :
    m * a.choose r ≤ (a-1) * m.choose r := by
  obtain ⟨r', rfl⟩ : ∃ q, r = q+2 := ⟨r-2, by omega⟩
  have h := Nat.choose_le_choose r' (show a-2 ≤ m-2 by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r'+2)*(r'+1) by positivity)
  rw [mul_assoc m, mul_assoc (a-1), double_count, double_count]
  have t := Nat.mul_le_mul (show a ≤ m-1 by omega) h
  convert Nat.mul_le_mul_left (m*(a-1)) t using 1 <;> ring

theorem local_ratio (a δ r d : ℕ) (ha : a ≤ r) (hd : δ ≤ d) :
    (a+δ+1).choose (r+1) * (d+1) ≤ (r+d+1).choose (r+1) * (δ+1) := by
  have step (n : ℕ) : (r+n+1).choose (r+1) * (r+1) = (r+n+1).choose r * (n+1) := by
    rw [Nat.choose_succ_right_eq, show r+n+1-r = n+1 by omega]
  have h := Nat.choose_le_choose (r+1) (show a+δ+1 ≤ r+δ+1 by omega)
  refine le_trans (Nat.mul_le_mul_right (d+1) h) ?_
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
  rw [mul_right_comm _ (d+1), mul_right_comm _ (δ+1), step, step, mul_right_comm _ (δ+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.choose_le_choose r (by omega)))

#print axioms double_count
#print axioms endpoint
#print axioms local_ratio
end Erdos564Completion
