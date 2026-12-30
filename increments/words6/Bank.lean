import Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bitwise

namespace Words6
abbrev Mask := Fin 64
def incidence (i : Fin 6) (m : Mask) := m.val.testBit i.val = true

/-- A mask family admits one three-uniform word simultaneously. -/
def Real (S : Mask → Prop) : Prop :=
  Rep (fun i (r : Subtype S) => incidence i r.val) 3

structure Entry where
  m : Mask
  x : Col

def triple (a b c : ℕ) : Col
  | 0 => a
  | 1 => b
  | _ => c

structure Template where
  X : Fin 6 → Col
  right : List Entry

def supp (w : Template) : Mask → Prop := fun s => ∃ r ∈ w.right, r.m = s

def valid3 (x : Col) : Bool :=
  decide (x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < 256)

def diff3 (x y : Col) : Bool :=
  decide (x 0 ≠ y 0 ∧ x 0 ≠ y 1 ∧ x 0 ≠ y 2 ∧
          x 1 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 1 ≠ y 2 ∧
          x 2 ≠ y 0 ∧ x 2 ≠ y 1 ∧ x 2 ≠ y 2)

def first3 (x y : Col) : Bool :=
  decide (x 0 < y 0 ∧ y 0 < x 1 ∧ x 1 < y 1 ∧ y 1 < x 2 ∧ x 2 < y 2)

def alt3 (x y : Col) := first3 x y || first3 y x
def pairOK (x y : Col) (e : Bool) := diff3 x y && (alt3 x y == e)

theorem valid3_ok {x : Col} (a : valid3 x) : Runs 3 256 x := by
  simp only [valid3,decide_eq_true_eq] at a
  intro i
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h <;> rw [h] <;> simp only [Nat.reduceAdd] <;> omega

theorem diff3_ok {x y : Col} (a : diff3 x y) : Apart 3 x y := by
  simp only [diff3,decide_eq_true_eq] at a
  intro i j
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h <;>
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with g|g|g <;>
      rw [h,g] <;> omega

theorem first3_ok {x y : Col} : first3 x y ↔ Starts 3 x y := by
  simp only [first3,decide_eq_true_eq]
  constructor
  · intro a i
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h <;> rw [h] <;> simp only [Nat.reduceAdd] <;> omega
  · intro h
    exact ⟨(h 0).1,(h 0).2 (by decide),(h 1).1,(h 1).2 (by decide),(h 2).1⟩

theorem pair_ok {x y : Col} {e : Bool} (h : pairOK x y e) :
    Apart 3 x y ∧ (e = true ↔ Alternates 3 x y) := by
  simp only [pairOK,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨diff3_ok h.1,?_⟩
  rw [← h.2]
  simp only [alt3,Bool.or_eq_true,first3_ok,Alternates]

def rightOK : List Entry → Bool
  | [] => true
  | a::xs => valid3 a.x && xs.all (fun b => pairOK a.x b.x false) && rightOK xs

theorem right_ok {xs : List Entry} (h : rightOK xs) :
    (∀ a ∈ xs, Runs 3 256 a.x) ∧
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → Apart 3 a.x b.x ∧ ¬ Alternates 3 a.x b.x := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [rightOK,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨h1,h2⟩ := ih h.2
    have p : ∀ a ∈ xs, Apart 3 r.x a.x ∧ ¬ Alternates 3 r.x a.x := by
      intro a ha
      simpa using pair_ok (h.1.2 a ha)
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha2
      · exact valid3_ok h.1.1
      exact h1 _ ha2
    · intro a ha b hb ne
      rcases List.mem_cons.mp ha with rfl|ha2
      · exact p b ((List.mem_cons.mp hb).resolve_left ne.symm)
      rcases List.mem_cons.mp hb with rfl|hb
      · obtain ⟨u,v⟩ := p _ ha2
        exact ⟨fun i j => (u j i).symm,fun k => v (Or.symm k)⟩
      exact h2 _ ha2 _ hb ne

def six : List (Fin 6) := [0,1,2,3,4,5]

def templateOK (w : Template) : Bool :=
  rightOK w.right && six.all fun i =>
    valid3 (w.X i) && (six.all fun j => (i == j) || pairOK (w.X i) (w.X j) false) &&
    w.right.all fun r => pairOK (w.X i) r.x (r.m.val.testBit i.val)

theorem template_ok (w : Template) (h : templateOK w) : Real (supp w) := by
  simp only [templateOK,Bool.and_eq_true,List.all_eq_true] at h
  have hall : ∀ i : Fin 6, i ∈ six := by unfold six; decide +kernel
  choose g hg he using fun r : Subtype (supp w) => (show ∃ s ∈ w.right, s.m = r.val from r.property)
  obtain ⟨hr,hd⟩ := right_ok h.1
  refine ⟨256,w.X,fun r => (g r).x,⟨fun i => valid3_ok (h.2 _ (hall i)).1.1,?_⟩,
    ⟨fun r => hr _ (hg r),?_⟩,?_⟩
  · intro i j ne
    have q := (h.2 i (hall i)).1.2 j (hall j)
    simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or] at q
    simpa using pair_ok q
  · intro r s n
    apply hd _ (hg r) _ (hg s)
    exact fun e => n (Subtype.ext ((he r).symm.trans ((congrArg Entry.m e).trans (he s))))
  · intro i r
    have p := pair_ok ((h.2 i (hall i)).2 _ (hg r))
    rw [he r] at p
    exact p

#print axioms template_ok
end Words6
