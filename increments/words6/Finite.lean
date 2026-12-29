import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic

/-! An ordinary uniform word is stored by the increasing positions of each
letter. Positions may be sparse. Reading all occurrences in increasing order
gives the word. Only the first k entries of each column are used. -/

namespace Words6
abbrev Col := ℕ → ℕ

def Runs (k B : ℕ) (x : Col) :=
  ∀ i : Fin k, x i.val < B ∧ (i.val+1 < k → x i.val < x (i.val+1))

def Apart (k : ℕ) (x y : Col) :=
  ∀ i j : Fin k, x i.val ≠ y j.val

def Starts (k : ℕ) (x y : Col) :=
  ∀ i : Fin k, x i.val < y i.val ∧ (i.val+1 < k → y i.val < x (i.val+1))

def Alternates (k : ℕ) (x y : Col) := Starts k x y ∨ Starts k y x

def Independent {V : Type} (k B : ℕ) (X : V → Col) :=
  (∀ v, Runs k B (X v)) ∧
  ∀ u v, u ≠ v → Apart k (X u) (X v) ∧ ¬ Alternates k (X u) (X v)

variable {L R : Type}
def Word (E : L → R → Prop) (k B : ℕ) (X : L → Col) (Y : R → Col) :=
  Independent k B X ∧ Independent k B Y ∧
  ∀ i r, Apart k (X i) (Y r) ∧ (E i r ↔ Alternates k (X i) (Y r))

def Rep (E : L → R → Prop) (k : ℕ) := ∃ B X Y, Word E k B X Y

def Number (E : L → R → Prop) (k : ℕ) :=
  0 < k ∧ Rep E k ∧ ∀ j, 0 < j → j < k → ¬ Rep E j

def prepend (B : ℕ) (x : Col) : Col
  | 0 => x 0
  | i+1 => B + x i

variable {k B : ℕ} {x y : Col}

theorem Runs.more (h : Runs k B x) (p : 0 < k) :
    Runs (k+1) (B+B) (prepend B x) := by
  rintro ⟨_|i,hi⟩
  · have h0 : x 0 < B := (h ⟨0,p⟩).1
    simp only [prepend]
    omega
  · have hu : x i < B ∧ (i+1 < k → x i < x (i+1)) := h ⟨i,by omega⟩
    simp only [prepend]
    omega

theorem Apart.more (h : Apart k x y) (p : 0 < k) (a : Runs k B x) (b : Runs k B y) :
    Apart (k+1) (prepend B x) (prepend B y) := by
  have hx : x 0 < B := (a ⟨0,p⟩).1
  have hy : y 0 < B := (b ⟨0,p⟩).1
  rintro ⟨_|i,hi⟩ ⟨_|j,hj⟩
  · exact h ⟨0,p⟩ ⟨0,p⟩
  · simp only [prepend]; omega
  · simp only [prepend]; omega
  · have hn : x i ≠ y j := h ⟨i,by omega⟩ ⟨j,by omega⟩
    simp only [prepend]
    omega

theorem more_starts (p : 0 < k) (b : Runs k B y) :
    Starts (k+1) (prepend B x) (prepend B y) ↔ Starts k x y := by
  constructor
  · intro h i
    have H := h ⟨i.val+1,by omega⟩
    simp only [prepend] at H
    omega
  · intro h
    rintro ⟨_|i,hi⟩
    · have h0 : x 0 < y 0 := (h ⟨0,p⟩).1
      have hy : y 0 < B := (b ⟨0,p⟩).1
      simp only [prepend]
      omega
    · have H : x i < y i ∧ (i+1 < k → y i < x (i+1)) := h ⟨i,by omega⟩
      simp only [prepend]
      omega

theorem more_alt (p : 0 < k) (a : Runs k B x) (b : Runs k B y) :
    Alternates (k+1) (prepend B x) (prepend B y) ↔ Alternates k x y :=
  or_congr (more_starts p b) (more_starts p a)

theorem Independent.more {X : L → Col} (h : Independent k B X) (p : 0 < k) :
    Independent (k+1) (B+B) (fun i => prepend B (X i)) := by
  refine ⟨fun i => (h.1 i).more p, fun i j ne => ?_⟩
  obtain ⟨a,b⟩ := h.2 i j ne
  exact ⟨a.more p (h.1 i) (h.1 j), fun l => b ((more_alt p (h.1 i) (h.1 j)).mp l)⟩

theorem Rep.more {E : L → R → Prop} (h : Rep E k) (p : 0 < k) : Rep E (k+1) := by
  obtain ⟨B,X,Y,a,b,c⟩ := h
  refine ⟨B+B,_,_,a.more p,b.more p,fun i r => ?_⟩
  exact ⟨(c i r).1.more p (a.1 i) (b.1 r),
    (c i r).2.trans (more_alt p (a.1 i) (b.1 r)).symm⟩

theorem Rep.three {E : L → R → Prop} (h : Rep E k) (p : 0 < k) (q : k ≤ 3) : Rep E 3 := by
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact (h.more p).more (by decide)
  · exact h.more p
  exact h

#print axioms Rep.three
end Words6
