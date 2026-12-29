import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fintype.Basic

/-! Phase alignment of repeated letters by common neighbours. -/

namespace Words6

abbrev Track := ℤ → ℤ

def sh (x : Track) (a : ℤ) : Track := fun i => x (i + a)

def Inter (x y : Track) : Prop := ∀ i, x (i-1) < y i ∧ y i < x i

def Alt (x y : Track) : Prop := ∃ a, Inter (sh x a) y

def Sync (x y : Track) : Prop := ∀ i, x (i-1) < y i ∧ y (i-1) < x i

variable {x y z : Track} {a b c : ℤ}

@[simp] theorem sh_zero (x : Track) : sh x 0 = x := by ext i; simp [sh]

theorem sh_sh (x : Track) (a b : ℤ) : sh (sh x a) b = sh x (b+a) := by
  ext i
  simp [sh, add_assoc]

theorem Inter.move (h : Inter x y) (a : ℤ) : Inter (sh x a) (sh y a) := by
  intro i
  simpa only [sh, show i-1+a = i+a-1 by omega] using h (i+a)

theorem Sync.move (h : Sync x y) (a : ℤ) : Sync (sh x a) (sh y a) := by
  intro i
  simpa only [sh, show i-1+a = i+a-1 by omega] using h (i+a)

theorem Inter.sync (h : Inter x z) (g : Inter y z) : Sync x y :=
  fun i => ⟨lt_trans (h i).1 (g i).2, lt_trans (g i).1 (h i).2⟩

theorem Alt.unshift (h : Alt (sh x a) (sh y b)) : Alt x y := by
  obtain ⟨d,hd⟩ := h
  refine ⟨-b+(d+a), ?_⟩
  simpa only [sh_sh, neg_add_cancel, sh_zero] using hd.move (-b)

theorem no_self (h : StrictMono x) : ¬ Alt x x := by
  rintro ⟨d,hd⟩
  have h₀ := hd 0
  simp only [sh] at h₀
  have h₁ := h.lt_iff_lt.mp h₀.1
  have h₂ := h.lt_iff_lt.mp h₀.2
  omega

theorem Sync.unique (m : StrictMono y) (n : ¬ Alt y x)
    (h : Sync x (sh y a)) (g : Sync x (sh y b)) : a = b := by
  have aux : ∀ u v, Sync x (sh y u) → Sync x (sh y v) → u < v → False := by
    intro u v hu hv huv
    apply n
    refine ⟨v, fun i => ⟨(hv i).2, ?_⟩⟩
    have H := (hu (i+1)).1
    rw [show i+1-1=i by omega] at H
    exact lt_of_lt_of_le H (m.monotone (show i+1+u ≤ i+v by omega))
  exact le_antisymm (le_of_not_gt (aux b a g h)) (le_of_not_gt (aux a b h g))

variable {L R : Type}

/-- Every triple, allowing repetitions, has a common right neighbour. -/
def Triple (E : L → R → Prop) : Prop :=
  ∀ x y z, ∃ r, E x r ∧ E y r ∧ E z r

/-- In these indices, each left layer precedes the next one in its entirety.
A right occurrence is between layers when restricted to its neighbours. -/
structure Layers (E : L → R → Prop) (X : L → Track) (Y : R → Track) : Prop where
  blocks : ∀ i j, Sync (X i) (X j)
  edges : ∀ i r, E i r ↔ Inter (X i) (Y r)

theorem align {E : L → R → Prop} {X : L → Track} {Y : R → Track}
    (base : L) (cover : Triple E)
    (mono : ∀ i, StrictMono (X i))
    (indep : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (rep : ∀ i r, E i r ↔ Alt (X i) (Y r)) :
    ∃ s : L → ℤ, ∃ t : R → ℤ,
      Layers E (fun i => sh (X i) (s i)) (fun r => sh (Y r) (t r)) := by
  classical
  have charts : ∀ i, ∃ a, Sync (X base) (sh (X i) a) := by
    intro i
    obtain ⟨r,h,g,_⟩ := cover base i i
    obtain ⟨a,ha⟩ := (rep base r).mp h
    obtain ⟨b,hb⟩ := (rep i r).mp g
    exact ⟨-a+b, by simpa only [sh_sh,neg_add_cancel,sh_zero] using (ha.sync hb).move (-a)⟩
  choose s hs using charts
  have unique : ∀ i a, Sync (X base) (sh (X i) a) → a = s i := by
    intro i a h
    refine h.unique (mono i) ?_ (hs i)
    by_cases e : i = base
    · subst i; exact no_self (mono base)
    exact indep i base e
  have blocks : ∀ i j, Sync (sh (X i) (s i)) (sh (X j) (s j)) := by
    intro i j
    obtain ⟨r,h,g,f⟩ := cover base i j
    obtain ⟨a,ha⟩ := (rep base r).mp h
    obtain ⟨b,hb⟩ := (rep i r).mp g
    obtain ⟨c,hc⟩ := (rep j r).mp f
    have p := (ha.sync hb).move (-a)
    have q := (ha.sync hc).move (-a)
    simp only [sh_sh,neg_add_cancel,sh_zero] at p q
    rw [← unique i _ p, ← unique j _ q]
    simpa only [sh_sh] using (hb.sync hc).move (-a)
  have rights : ∀ r, ∃ t, ∀ i, E i r → Inter (sh (X i) (s i)) (sh (Y r) t) := by
    intro r
    by_cases h : ∃ j, E j r
    · obtain ⟨j,hj⟩ := h
      obtain ⟨b,hb⟩ := (rep j r).mp hj
      refine ⟨s j-b, ?_⟩
      intro i hi
      obtain ⟨a,ha⟩ := (rep i r).mp hi
      have g := (hb.sync ha).move (s j-b)
      simp only [sh_sh,sub_add_cancel] at g
      have n : ¬ Alt (X i) (sh (X j) (s j)) := by
        intro hn
        have H : Alt (X i) (X j) := Alt.unshift (a := 0) (by simpa using hn)
        by_cases e : i = j
        · subst i; exact no_self (mono j) H
        exact indep i j e H
      rw [← g.unique (mono i) n (blocks j i)]
      simpa only [sh_sh] using ha.move (s j-b)
    · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose t ht using rights
  refine ⟨s,t,blocks, fun i r => ⟨ht r i, ?_⟩⟩
  intro h
  apply (rep i r).mpr
  exact Alt.unshift (a := s i) (b := t r) ⟨0,by simpa using h⟩

def Forward (X : L → Track) (Y : R → Track) (r : R) (k : ℤ) (i : L) :=
  X i k < Y r k

def Backward (X : L → Track) (Y : R → Track) (r : R) (k : ℤ) (i : L) :=
  Y r k < X i (k-1)

variable {E : L → R → Prop} {X : L → Track} {Y : R → Track}

theorem Layers.cross (H : Layers E X Y) (dis : ∀ i r k l, X i k ≠ Y r l) (i : L) (r : R) :
    ¬ E i r ↔ ∃ k, Forward X Y r k i ∨ Backward X Y r k i := by
  rw [H.edges, Inter]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := not_forall.mp h
    refine ⟨k, ?_⟩
    unfold Forward Backward
    have := dis i r k k
    have := dis i r (k-1) k
    omega
  · rintro ⟨k,h⟩ g
    unfold Forward Backward at h
    have := g k
    omega

theorem Layers.oneSide (H : Layers E X Y) (r : R) (k : ℤ) (i j : L)
    (p : Forward X Y r k i) (q : Backward X Y r k j) : False :=
  (lt_asymm ((H.blocks j i) k).1 (lt_trans p q))

open scoped Classical

noncomputable def crossed [Fintype L] (X : L → Track) (Y : R → Track) (r : R) (k : ℤ) : Finset L :=
  Finset.univ.filter fun i => Forward X Y r k i ∨ Backward X Y r k i

noncomputable def missing [Fintype L] (E : L → R → Prop) (r : R) : Finset L :=
  Finset.univ.filter fun i => ¬ E i r

theorem Layers.width [Fintype L] (H : Layers E X Y)
    (dis : ∀ i r k l, X i k ≠ Y r l) (r : R) (n : ℕ) (small : (missing E r).card ≤ n)
    (k : ℤ) : (crossed X Y r k).card ≤ n := by
  apply le_trans _ small
  apply Finset.card_le_card
  intro i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cross dis i r).mpr
    ⟨k,(Finset.mem_filter.mp h).2⟩⟩

theorem Layers.strictConflict (H : Layers E X Y) (r s : R)
    (common : ∃ i, E i r ∧ E i s)
    (lt : ∀ k, Y r k < Y s k) : Alt (Y r) (Y s) := by
  obtain ⟨i,hr,hs⟩ := common
  refine ⟨1, fun k => ?_⟩
  simp only [sh,sub_add_cancel]
  have hl := ((H.edges i s).mp hs k).2
  have hu := ((H.edges i r).mp hr (k+1)).1
  rw [show k+1-1=k by omega] at hu
  exact ⟨lt k,lt_trans hl hu⟩

#print axioms Words6.align
#print axioms Words6.Layers.cross
#print axioms Words6.Layers.oneSide
#print axioms Words6.Layers.width
#print axioms Words6.Layers.strictConflict
end Words6
