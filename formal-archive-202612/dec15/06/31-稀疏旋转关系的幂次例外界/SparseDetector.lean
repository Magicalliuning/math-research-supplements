import Mathlib

/-! Local checks for coordinate isolation, positive-index Vandermonde
and the reduction of a quadratic form. No density theorem is assumed. -/
namespace A402459.SparseDetector
open Finset

theorem isolate {I J K : Type} (f : I → J → K)
    (hf : Function.Injective f) (s : Finset I) (hs : s.Nonempty) :
    ∃ x ∈ s, ∃ t : Finset J, 2 ^ t.card ≤ s.card ∧
      ∀ y ∈ s, (∀ j ∈ t, f y j = f x j) → y = x := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hc : 1 < s.card
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
      obtain ⟨j, hj⟩ : ∃ j, f b j ≠ f a j := by
        by_contra! h
        exact hab (hf (funext h).symm)
      let P := fun i => f i j = f a j
      have hp : (s.filter P).Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
      have hq : (s.filter (fun i => ¬P i)).Nonempty := ⟨b, mem_filter.mpr ⟨hb, hj⟩⟩
      have hsum := card_filter_add_card_filter_not (s := s) P
      have sub (u : Finset I) (hu : u.Nonempty) (hl : 2*u.card ≤ s.card)
          (hi : u ⊆ s) (hh : ∀ x ∈ u, ∀ y ∈ s, f y j = f x j → y ∈ u) :
          ∃ x ∈ s, ∃ t : Finset J, 2 ^ t.card ≤ n ∧
            ∀ y ∈ s, (∀ k ∈ t, f y k = f x k) → y = x := by
        obtain ⟨x, hx, t, ht, he⟩ := ih u.card (by omega) u hu rfl
        refine ⟨x, hi hx, insert j t, ?_, ?_⟩
        · calc
            _ ≤ 2^(t.card+1) := Nat.pow_le_pow_right (by decide) (card_insert_le j t)
            _ ≤ n := by rw [pow_succ]; omega
        · intro y hy hyt
          exact he y (hh x hx y hy (hyt j (mem_insert_self _ _)))
            (fun k hk => hyt k (mem_insert_of_mem hk))
      by_cases ht : 2*(s.filter P).card ≤ s.card
      · apply sub _ hp ht (filter_subset _ _)
        intro x hx y hy hxy
        exact mem_filter.mpr ⟨hy, hxy.trans (mem_filter.mp hx).2⟩
      · apply sub _ hq (by omega) (filter_subset _ _)
        intro x hx y hy hxy
        exact mem_filter.mpr ⟨hy, fun h => (mem_filter.mp hx).2 (hxy.symm.trans h)⟩
    · obtain ⟨a, ha⟩ := hs
      have hpos := card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
      refine ⟨a, ha, ∅, by simp; omega, ?_⟩
      intro y hy _
      by_contra hne
      exact hc (one_lt_card.mpr ⟨y, hy, a, ha, hne⟩)

theorem support_doubles {I J K : Type} [Fintype J]
    (f : I → J → K) (hf : Function.Injective f) (s : Finset I) (hs : s.Nonempty)
    (hc : ∀ x ∈ s, ∀ j : J, ∃ y ∈ s, y ≠ x ∧ ∀ i, i ≠ j → f y i = f x i) :
    2 ^ Fintype.card J ≤ s.card := by
  classical
  obtain ⟨x, hx, t, ht, he⟩ := isolate f hf s hs
  have hall : t = univ := by
    apply eq_univ_of_forall
    intro j
    by_contra hn
    obtain ⟨y, hy, hne, ho⟩ := hc x hx j
    apply hne
    apply he y hy
    intro i hi
    exact ho i (by rintro rfl; contradiction)
  simpa [hall] using ht

theorem budget (a g m b : ℕ) (hs : 2^a * g ≤ m) (hb : 2^b ≤ g) :
    2^(a+b) ≤ m := by
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ hb).trans hs

theorem positive_vandermonde {R : Type} [Field R] {n : ℕ} (f c : Fin n → R)
    (hf : Function.Injective f) (hn : ∀ i, f i ≠ 0)
    (hc : c ≠ 0) :
    ∃ j : Fin n, (∑ i, c i * f i ^ (j.val+1)) ≠ 0 := by
  by_contra! he
  have h : (fun i => c i * f i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    simpa only [pow_succ', ← mul_assoc] using he j
  apply hc
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_right (hn i)

theorem protected_singleton {I J R : Type} [DecidableEq J] [AddCommMonoid R]
    (s : Finset I) (p : I → J) (b : I → R) (x : I) (hx : x ∈ s)
    (hb : b x ≠ 0)
    (hi : ∀ y ∈ s, b y ≠ 0 → p y = p x → y = x) :
    ∑ y ∈ s.filter (fun y => p y = p x), b y ≠ 0 := by
  have hmem : x ∈ s.filter (fun y => p y = p x) := mem_filter.mpr ⟨hx, rfl⟩
  rw [sum_eq_single_of_mem x hmem]
  · exact hb
  · intro y hy hne
    by_contra hn
    exact hne (hi y (mem_filter.mp hy).1 hn (mem_filter.mp hy).2)

theorem unit_sign {R : Type} [Field R] (x y : R) (h : y^2 = x^2) :
    y = x ∨ y = -x := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem quadratic_at_unit {R : Type} [Field R] (x y a b c : R)
    (hx : x ≠ 0) (he : y^2 = x^2)
    (hp : a+b+c ≠ 0) (hm : a-b+c ≠ 0) :
    a*x^2 + b*x*y + c*y^2 ≠ 0 := by
  rcases unit_sign x y he with h | h
  · rw [h, show a*x^2 + b*x*x + c*x^2 = (a+b+c)*x^2 by ring]
    exact mul_ne_zero hp (pow_ne_zero _ hx)
  · rw [h, show a*x^2 + b*x*(-x) + c*(-x)^2 = (a-b+c)*x^2 by ring]
    exact mul_ne_zero hm (pow_ne_zero _ hx)

theorem scale_step (p h : ℝ) (hp : 100*h ≤ p) :
    100*(h+p) ≤ 101*p := by linarith

#print axioms isolate
#print axioms support_doubles
#print axioms budget
#print axioms positive_vandermonde
#print axioms protected_singleton
#print axioms unit_sign
#print axioms quadratic_at_unit
#print axioms scale_step
end A402459.SparseDetector
