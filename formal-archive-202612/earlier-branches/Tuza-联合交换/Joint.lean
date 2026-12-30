import Mathlib.Tactic

namespace Joint
open Finset

/- A local packing has t spoke-crossings, a ordinary members, b pages. -/
theorem capacity (k a b t : ℕ) (h₁ : a + b ≤ k)
    (h₂ : a + 2*t ≤ k) (h₃ : b ≤ 1) : a + b + t ≤ k := by omega

theorem core_saturated (p r old inside : ℕ) (u : old ≤ p)
    (v : inside ≤ r) (e : old + inside = p + r) :
    inside = r ∧ old = p := by omega

theorem local_shapes (k a b : ℕ) (e : a+b=k) (h : b≤1) :
    (a=k ∧ b=0) ∨ (a+1=k ∧ b=1) := by omega

theorem only_base {V : Type*} (e b s t u v : V)
    (hit₁ : e=b ∨ e=s ∨ e=t) (hit₂ : e=b ∨ e=u ∨ e=v)
    (su : s≠u) (sv : s≠v) (tu : t≠u) (tv : t≠v) : e=b := by
  rcases hit₁ with hb | hs | ht
  · exact hb
  · rcases hit₂ with hb | hu | hv
    · exact hb
    · exact (su (hs.symm.trans hu)).elim
    · exact (sv (hs.symm.trans hv)).elim
  · rcases hit₂ with hb | hu | hv
    · exact hb
    · exact (tu (ht.symm.trans hu)).elim
    · exact (tv (ht.symm.trans hv)).elim

theorem activate {I : Type*} (T : Finset I) (p cost : I → ℕ)
    (h : ∀ i ∈ T, p i + 1 ≤ cost i) :
    (∑ i ∈ T, p i) + T.card ≤ ∑ i ∈ T, cost i := by
  simpa [sum_add_distrib] using sum_le_sum h

/- Count one chosen purchase per disjoint packed triangle, and a second
   purchase for each selected witness. The selected spoke is used as the
   first purchase, so the extra page can still use its own base. -/
theorem witness_charge {V I J : Type*} [DecidableEq V]
    (C : Finset V) (P : Finset I) (W : Finset J)
    (f : I → V) (g : J → V)
    (hP : Set.InjOn f ↑P) (hW : Set.InjOn g ↑W)
    (p : ∀ i ∈ P, f i ∈ C) (w : ∀ j ∈ W, g j ∈ C)
    (free : ∀ i ∈ P, ∀ j ∈ W, f i ≠ g j) :
    P.card + W.card ≤ C.card := by
  have sep : Disjoint (P.image f) (W.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, eq⟩ := mem_image.mp hy
    exact free i hi j hj eq.symm
  have sub : P.image f ∪ W.image g ⊆ C := by
    intro x hx
    rcases mem_union.mp hx with hp | hw
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact p i hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
      exact w j hj
  have h := card_le_card sub
  rwa [card_union_of_disjoint sep, card_image_of_injOn hP, card_image_of_injOn hW] at h

theorem clash_free {I V : Type*} {f g : I → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ i j, f i ≠ g j) (side : I → Bool) :
    Function.Injective (fun i => if side i then f i else g i) := by
  intro i j e
  change (if side i then f i else g i) = (if side j then f j else g j) at e
  split_ifs at e
  · exact hf e
  · exact False.elim (sep i j e)
  · exact False.elim (sep j i e.symm)
  · exact hg e

structure State (V : Type*) where
  old : Finset V
  core : Finset V

namespace State
variable {V : Type*} [DecidableEq V]

def price (x : State V) := x.old.card + x.core.card

/- The valid states have a unique minimum on the old side, and omitting
   even one of the initially paid core edges raises its price by m. -/
structure Profile (x y : State V) (m : ℕ) : Prop where
  lb : x.old.card ≤ y.old.card
  uniq : y.old.card = x.old.card → y.old = x.old
  jump : ¬ x.core ⊆ y.core → x.old.card + m ≤ y.old.card

def Step (a b : State V) (j : ℕ) : Prop :=
  (b.old \ a.old).card ≤ j ∨ (a.core \ b.core).card ≤ j

theorem difference (A B : Finset V) : A.card ≤ B.card + (A \ B).card := by
  have h : A ⊆ B ∪ (A \ B) := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hb⟩)
  exact (card_le_card h).trans (card_union_le _ _)

omit [DecidableEq V] in
theorem unique_start {x y : State V} {m : ℕ} (h : Profile x y m)
    (s : x.core ⊆ y.core) (c : y.price ≤ x.price) : y=x := by
  have h₁ := h.lb
  have h₂ := card_le_card s
  unfold price at c
  have a := h.uniq (by omega)
  have b := eq_of_subset_of_card_le s (by omega)
  cases y
  cases x
  simp_all

theorem radius {x y : State V} {m : ℕ} (h : Profile x y m)
    (ne : y ≠ x) (c : y.price ≤ x.price) :
    m ≤ (y.old \ x.old).card ∧ m + (x.price - y.price) ≤ (x.core \ y.core).card := by
  have j := h.jump (fun s => ne (unique_start h s c))
  have a := difference y.old x.old
  have b := difference x.core y.core
  unfold price at *
  omega

theorem boundary {x a b : State V} {m j : ℕ} (pre : x.core ⊆ a.core)
    (post : ¬ x.core ⊆ b.core) (hb : Profile x b m) (step : Step a b j) :
    x.price + m ≤ max a.price b.price + j := by
  have up := hb.jump post
  have mono := card_le_card pre
  have d := difference b.old a.old
  have e := difference a.core b.core
  unfold price
  rcases step with h | h <;> omega

/- Input is the actual sequence of covers, with either side unrestricted
   at each step. The first departure yields a witness pair. -/
theorem path {x : State V} (f : ℕ → State V) (N m j : ℕ)
    (initial : f 0 = x) (valid : ∀ i ≤ N, Profile x (f i) m)
    (steps : ∀ i < N, Step (f i) (f (i+1)) j)
    (last : ¬ x.core ⊆ (f N).core) :
    ∃ i < N, x.price + m ≤ max (f i).price (f (i+1)).price + j := by
  induction N with
  | zero => simp [initial] at last
  | succ n ih =>
    by_cases pre : x.core ⊆ (f n).core
    · exact ⟨n, by omega, boundary pre last (valid _ le_rfl) (steps n (by omega))⟩
    · obtain ⟨i,hi,p⟩ := ih (fun k hk => valid k (by omega))
        (fun k hk => steps k (by omega)) pre
      exact ⟨i,by omega,p⟩

omit [DecidableEq V] in
theorem cheaper {x y : State V} {m : ℕ} (h : Profile x y m)
    (lt : y.price < x.price) : ¬ x.core ⊆ y.core := by
  intro s
  exact (ne_of_lt lt) (congrArg price (unique_start h s lt.le))

/- In a changing split, the core is still paid on the initial side
   before the first removal. The graph argument supplies either a count
   of prepaid witnesses or a bound on the core deletions. -/
theorem paid_before {x a b : State V} {m j l : ℕ}
    (pre : x.core ⊆ a.core) (post : ¬ x.core ⊆ b.core) (hb : Profile x b m)
    (split : x.old.card + m ≤ a.old.card + j + 2*l ∨ (a.core \ b.core).card ≤ j) :
    x.price + m ≤ max a.price b.price + j + 2*l := by
  have up := hb.jump post
  have mono := card_le_card pre
  have d := difference a.core b.core
  unfold price
  rcases split with h | h <;> omega

theorem changing_path {x : State V} (f : ℕ → State V) (N m j l : ℕ)
    (initial : f 0 = x) (valid : ∀ i ≤ N, Profile x (f i) m)
    (steps : ∀ i < N, x.core ⊆ (f i).core → ¬ x.core ⊆ (f (i+1)).core →
      x.old.card + m ≤ (f i).old.card + j + 2*l ∨ ((f i).core \ (f (i+1)).core).card ≤ j)
    (last : ¬ x.core ⊆ (f N).core) :
    ∃ i < N, x.price + m ≤ max (f i).price (f (i+1)).price + j + 2*l := by
  induction N with
  | zero => simp [initial] at last
  | succ n ih =>
    by_cases pre : x.core ⊆ (f n).core
    · exact ⟨n, by omega, paid_before pre last (valid _ le_rfl) (steps n (by omega) pre last)⟩
    · obtain ⟨i,hi,p⟩ := ih (fun k hk => valid k (by omega))
        (fun k hk => steps k (by omega)) pre
      exact ⟨i,by omega,p⟩

end State

theorem affected {I : Type*} [DecidableEq I] (rows copies : Finset I) (l : ℕ)
    (r : rows.card ≤ l) (c : copies.card ≤ l) : (rows ∪ copies).card ≤ 2*l := by
  have h := card_union_le rows copies
  omega

theorem quartet (q t u : ℕ)
    (pair : t=4*q+1 ∧ u=4*q ∨ t=4*q+2 ∧ u=4*q+3) :
    t≠u ∧ 4*q+1 ≤ 2*t-u ∧ 2*t-u ≤ 4*q+2 ∧ u+(2*t-u)=t+t := by omega

theorem preload (a j l : ℕ) :
    4*a - 2*min l (2*a) - j = 4*a - (j + 2*l) := by omega

theorem sample_cost {I : Type*} (Ω : Finset I) (load : I → ℕ)
    (n s m v d : ℕ) (nonempty : 0 < Ω.card)
    (pointwise : ∀ o ∈ Ω, 2*n+s ≤ v+load o)
    (frequency : m*(∑ o ∈ Ω, load o) + Ω.card*n^2 ≤ Ω.card*d + Ω.card*(m*n)) :
    n^2 + m*(n+s) ≤ d + m*v := by
  have p := sum_le_sum pointwise
  have q : Ω.card*(2*n+s) ≤ Ω.card*v+(∑ o ∈ Ω, load o) := by
    simpa [sum_add_distrib] using p
  have k := Nat.mul_le_mul_left m q
  apply Nat.le_of_mul_le_mul_left _ nonempty
  nlinarith only [k, frequency]

theorem frequencies (n s m l : ℕ) (a : m ≤ s) (b : m ≤ l) :
    m * max s l * n ≤ n*s*l := by
  rcases le_total s l with h|h
  · rw [max_eq_right h]
    calc
      m*l*n ≤ s*l*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right l a)
      _ = n*s*l := by ring
  · rw [max_eq_left h]
    calc
      m*s*n ≤ l*s*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right s b)
      _ = n*s*l := by ring

theorem two_families (d n m s : ℕ) (gap : 2*m ≤ s^2)
    (two : n^2+s^2 ≤ d) : n^2+2*m ≤ d := by omega

theorem parameters (a : ℕ) :
    (28*a+1)^2 = 4*a*(4*(35*a+3)+2*(28*a+1))+1 := by ring

theorem dimensions (a : ℕ) (pos : 0 < a) :
    4*a < 28*a+1 ∧ 28*a+1 + 4*a ≤ 35*a+3 ∧ 2*(4*a) ≤ (28*a+1)^2 := by
  constructor
  · omega
  constructor
  · omega
  nlinarith

theorem start_price (p r s : ℕ) (e : s^2 = p+1) :
    p+2*r+s^2 = 2*(p+r)+1 := by omega

theorem row_change (m j z : ℕ) (hj : j ≤ m) (hz : m < z) :
    (m-j)+j=m ∧ m+1 ≤ z ∧ m < z := by omega

theorem later_rows (z m j : ℕ) (wide : 2*m ≤ z) :
    2*m ≤ z+(m-j) := by omega

#print axioms capacity
#print axioms core_saturated
#print axioms local_shapes
#print axioms only_base
#print axioms activate
#print axioms witness_charge
#print axioms clash_free
#print axioms State.difference
#print axioms State.unique_start
#print axioms State.radius
#print axioms State.boundary
#print axioms State.path
#print axioms State.cheaper
#print axioms State.paid_before
#print axioms State.changing_path
#print axioms affected
#print axioms quartet
#print axioms preload
#print axioms sample_cost
#print axioms frequencies
#print axioms two_families
#print axioms parameters
#print axioms dimensions
#print axioms start_price
#print axioms row_change
#print axioms later_rows

end Joint
