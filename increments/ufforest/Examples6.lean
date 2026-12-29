import WordMachine

/-!
# Tests on actual labelled simple graphs
Liuning Peng, developed with OpenAI Codex (GPT-6).

The first two inputs differ by swapping 2 and 3. The next two are
different underlying graphs. Vertex 6 is isolated until the extension.
The checker uses the kernel reduction rule only.
-/

namespace ForestWords
open SimpleGraph
abbrev Cells := ℕ × ℕ × ℕ × ℕ

noncomputable def cells {V : Type} [Fintype V] (l : List (Edge V)) (e f : Edge V) : Cells :=
  let z := fun w => (live (edgeSet w) (edgeSet l)).ncard
  (z [],z [e],z [f],z [e,f])

def gap (p : Cells) : ℤ :=
  (p.2.1 : ℤ)*p.2.2.1 - (p.1 : ℤ)*p.2.2.2

def machine {n : ℕ} (l : List (Edge (Fin n))) (e f : Edge (Fin n)) : Cells :=
  let z := fun w => compute Fin.val w l
  (z [],z [e],z [f],z [e,f])

theorem fromMachine {n : ℕ} (l : List (Edge (Fin n))) (e f : Edge (Fin n))
    (cl : clean ([e,f] ++ l)) : cells l e f = machine l e f := by
  have ok1 : clean (e::l) := by
    refine ⟨fun x hx => cl.1 x ?_,?_⟩
    · simp at hx ⊢; tauto
    · have k := cl.2
      simp only [List.cons_append,List.nil_append,List.map_cons,List.nodup_cons,List.mem_cons] at k ⊢
      tauto
  have ok2 : clean (f::l) := ⟨fun x hx => cl.1 x (List.mem_cons_of_mem _ hx),
    (List.nodup_cons.mp cl.2).2⟩
  have ok0 : clean l := ⟨fun x hx => ok2.1 x (List.mem_cons_of_mem _ hx),
    (List.nodup_cons.mp ok2.2).2⟩
  unfold cells machine
  dsimp only
  rw [count_computed l [] ok0,count_computed l [e] ok1,count_computed l [f] ok2,
    count_computed l [e,f] cl]

namespace Six

abbrev Link := Edge (Fin 7)
def e : Link := (0,1)
def f : Link := (2,3)
def path : List Link := [(0,6),(6,2)]
def base : List Link :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4)]
def swapped : List Link :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(3,5)]
def left : List Link := [(0,2),(0,3),(0,5),(1,2),(1,3),(2,4),(4,5)]
def right : List Link := [(0,2),(0,3),(0,5),(1,2),(1,5),(2,4),(3,4)]
noncomputable def read (l : List Link) := cells l e f

set_option maxHeartbeats 6000000 in
theorem initial : read base = (722,292,326,126) ∧ read swapped = (722,292,326,126) := by
  unfold read
  rw [fromMachine base e f (by decide +kernel),fromMachine swapped e f (by decide +kernel)]
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem extended : read (path ++ base) = (2410,948,1060,398) ∧
    read (path ++ swapped) = (2434,958,1060,398) := by
  unfold read
  rw [fromMachine (path ++ base) e f (by decide +kernel),fromMachine (path ++ swapped) e f (by decide +kernel)]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem second : read left = (112,66,66,36) ∧ read right = (112,66,66,36) ∧
    read (path ++ left) = (385,219,219,115) ∧ read (path ++ right) = (385,219,219,117) := by
  unfold read
  rw [fromMachine left e f (by decide +kernel),fromMachine right e f (by decide +kernel),
    fromMachine (path ++ left) e f (by decide +kernel),fromMachine (path ++ right) e f (by decide +kernel)]
  decide +kernel

theorem different :
    read base = read swapped ∧ gap (read base) = 4220 ∧
    gap (read (path ++ base)) = 45700 ∧ gap (read (path ++ swapped)) = 46748 := by
  rw [initial.1,initial.2,extended.1,extended.2]
  decide

/-- Even the old four cells and the new total and two single-mark counts
together do not recover the new joint count. -/
theorem missingJoint :
    ¬ ∃ rule : Cells → ℕ → ℕ → ℕ → ℕ, ∀ l : List Link,
      clean ([e,f] ++ path ++ l) →
      let q := read (path ++ l)
      rule (read l) q.1 q.2.1 q.2.2.1 = q.2.2.2 := by
  rintro ⟨rule,h⟩
  have a := h left (by decide +kernel)
  have b := h right (by decide +kernel)
  rw [second.1,second.2.2.1] at a
  rw [second.2.1,second.2.2.2] at b
  exact (by decide : (115 : ℕ) ≠ 117) (a.symm.trans b)

theorem noGapRule :
    ¬ ∃ rule : Cells → ℤ, ∀ l : List Link,
      clean ([e,f] ++ path ++ l) → rule (read l) = gap (read (path ++ l)) := by
  rintro ⟨rule,h⟩
  have a := h base (by decide +kernel)
  have b := h swapped (by decide +kernel)
  rw [different.1,different.2.2.1] at a
  rw [different.2.2.2] at b
  exact (by decide : (45700 : ℤ) ≠ 46748) (a.symm.trans b)

end Six
end ForestWords
