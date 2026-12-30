import Five
import West1x36
import West1x30
import West1x40
import West1x48
import West1x24
import West9x36
import West9x30
import West9x40
import West9x48
import West9x24
import Out1x79x80x71
import Out9x79x80x71

namespace DelacorteRadialBound.Nine
open Finset

def trio (q : Layout) :=
  (q 29=(7,8) ∧ q 39=(8,7) ∧ q 47=(8,8)) ∨
  (q 29=(7,8) ∧ q 39=(8,8) ∧ q 47=(8,7)) ∨
  (q 29=(8,7) ∧ q 39=(7,8) ∧ q 47=(8,8))

def nearWest (q : Layout) := q 79=(0,1) ∨ q 79=(1,0)

def wRule (q : Layout) := q 35=(8,0) ∧ (q 23=(2,0) ∨ q 23=(6,0)) ∧ trio q

private theorem distinct3 {a b c : Cell 9} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : a=(7,8) ∨ a=(8,7))
    (y : b=(7,8) ∨ b=(8,7) ∨ b=(8,8))
    (z : c=(7,8) ∨ c=(8,7) ∨ c=(8,8))
    (out : a=(8,7) → b=(8,8) → c=(7,8) → False) :
    (a=(7,8) ∧ b=(8,7) ∧ c=(8,8)) ∨
    (a=(7,8) ∧ b=(8,8) ∧ c=(8,7)) ∨
    (a=(8,7) ∧ b=(7,8) ∧ c=(8,8)) := by
  rcases x with rfl|rfl <;> rcases y with rfl|rfl|rfl <;>
    rcases z with rfl|rfl|rfl <;> first
    | exact (ab rfl).elim
    | exact (ac rfl).elim
    | exact (bc rfl).elim
    | exact (out rfl rfl rfl).elim
    | decide

theorem west (q : Layout) (a : q 59=(0,0)) (b : q 71=(0,8))
    (p : nearWest q) (high : 298864 ≤ siteScore q) : wRule q := by
  have h36 : q 35=(8,0) := by
    by_contra! miss
    have mask : ([72] : List ℕ).contains (9*(q 35).1.val+(q 35).2.val) = false :=
      (by decide +kernel : ∀ s : Cell 9, s ≠ (8,0) →
        ([72] : List ℕ).contains (9*s.1.val+s.2.val) = false) _ miss
    rcases p with p|p
    · exact high.not_gt (lt_of_le_of_lt (Pack.West1x36.cap q a b p mask) (by decide))
    exact high.not_gt (lt_of_le_of_lt (Pack.West9x36.cap q a b p mask) (by decide))
  have h30 : q 29=(7,8) ∨ q 29=(8,7) := by
    by_contra! miss
    have mask : ([71, 79] : List ℕ).contains (9*(q 29).1.val+(q 29).2.val) = false :=
      (by decide +kernel : ∀ s : Cell 9, s ≠ (7,8) → s ≠ (8,7) →
        ([71, 79] : List ℕ).contains (9*s.1.val+s.2.val) = false) _ miss.1 miss.2
    rcases p with p|p
    · exact high.not_gt (lt_of_le_of_lt (Pack.West1x30.cap q a b p h36 mask) (by decide))
    exact high.not_gt (lt_of_le_of_lt (Pack.West9x30.cap q a b p h36 mask) (by decide))
  have h40 : q 39=(7,8) ∨ q 39=(8,7) ∨ q 39=(8,8) := by
    by_contra! miss
    have mask : ([71, 79, 80] : List ℕ).contains (9*(q 39).1.val+(q 39).2.val) = false :=
      (by decide +kernel : ∀ s : Cell 9, s ≠ (7,8) → s ≠ (8,7) → s ≠ (8,8) →
        ([71, 79, 80] : List ℕ).contains (9*s.1.val+s.2.val) = false) _ miss.1 miss.2.1 miss.2.2
    rcases p with p|p
    · exact high.not_gt (lt_of_le_of_lt (Pack.West1x40.cap q a b p h36 mask) (by decide))
    exact high.not_gt (lt_of_le_of_lt (Pack.West9x40.cap q a b p h36 mask) (by decide))
  have h48 : q 47=(7,8) ∨ q 47=(8,7) ∨ q 47=(8,8) := by
    by_contra! miss
    have mask : ([71, 79, 80] : List ℕ).contains (9*(q 47).1.val+(q 47).2.val) = false :=
      (by decide +kernel : ∀ s : Cell 9, s ≠ (7,8) → s ≠ (8,7) → s ≠ (8,8) →
        ([71, 79, 80] : List ℕ).contains (9*s.1.val+s.2.val) = false) _ miss.1 miss.2.1 miss.2.2
    rcases p with p|p
    · exact high.not_gt (lt_of_le_of_lt (Pack.West1x48.cap q a b p h36 mask) (by decide))
    exact high.not_gt (lt_of_le_of_lt (Pack.West9x48.cap q a b p h36 mask) (by decide))
  have h24 : q 23=(2,0) ∨ q 23=(6,0) := by
    by_contra! miss
    have mask : ([18, 54] : List ℕ).contains (9*(q 23).1.val+(q 23).2.val) = false :=
      (by decide +kernel : ∀ s : Cell 9, s ≠ (2,0) → s ≠ (6,0) →
        ([18, 54] : List ℕ).contains (9*s.1.val+s.2.val) = false) _ miss.1 miss.2
    rcases p with p|p
    · exact high.not_gt (lt_of_le_of_lt (Pack.West1x24.cap q a b p h36 mask) (by decide))
    exact high.not_gt (lt_of_le_of_lt (Pack.West9x24.cap q a b p h36 mask) (by decide))

  refine ⟨h36,h24,?_⟩
  apply distinct3 (q.injective.ne (by decide : (29 : Label 9) ≠ 39))
    (q.injective.ne (by decide : (29 : Label 9) ≠ 47))
    (q.injective.ne (by decide : (39 : Label 9) ≠ 47)) h30 h40 h48
  intro x y z
  rcases p with p|p
  · exact high.not_gt (lt_of_le_of_lt (Pack.Out1x79x80x71.cap q a b p h36 x y z) (by decide))
  exact high.not_gt (lt_of_le_of_lt (Pack.Out9x79x80x71.cap q a b p h36 x y z) (by decide))

def smallFamily (q : Layout) :=
  q 59=(0,0) ∧ ((q 71=(0,8) ∧ nearWest q ∧ wRule q) ∨
    (q 71=(0,8) ∧ (q 79=(8,0) ∨ q 79=(8,8))) ∨
    (q 71=(8,8) ∧ q 79=(0,8)))

theorem smaller :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, smallFamily q → siteScore q ≤ 298864 := by
  rw [five]
  constructor
  · rintro h q ⟨a,⟨b,(p|p),_⟩|⟨b,(p|p)⟩|z⟩
    · exact h q ⟨a,.inl ⟨b,by rw [p]; decide⟩⟩
    · exact h q ⟨a,.inl ⟨b,by rw [p]; decide⟩⟩
    · exact h q ⟨a,.inl ⟨b,by rw [p]; decide⟩⟩
    · exact h q ⟨a,.inl ⟨b,by rw [p]; decide⟩⟩
    exact h q ⟨a,.inr z⟩
  rintro h q ⟨a,⟨b,x⟩|z⟩
  · simp only [western,mem_insert,mem_singleton] at x
    by_contra! big
    rcases x with p|p|p
    · exact big.not_ge (h q ⟨a,.inl ⟨b,.inl p,west q a b (.inl p) big.le⟩⟩)
    · exact big.not_ge (h q ⟨a,.inl ⟨b,.inr p,west q a b (.inr p) big.le⟩⟩)
    exact big.not_ge (h q ⟨a,.inr (.inl ⟨b,p⟩)⟩)
  exact h q ⟨a,.inr (.inr z)⟩

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.west
#check DelacorteRadialBound.Nine.smaller
#print axioms DelacorteRadialBound.Nine.west
#print axioms DelacorteRadialBound.Nine.smaller
