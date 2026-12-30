import OneDefect

/-!
# A local test for summary data

The fixed-petal statement in openai/math group 379 concerns an entire
uniform family. Here both families have the same pairwise disjointness
pattern, with no point occurring three times. Hence every selection of
at least three rows is a sunflower in one iff it is in the other.
-/
namespace VCShadow.Probe
open Finset

abbrev Ground := Fin 28
abbrev Edge := Finset Ground
abbrev Rows := Fin 8 → Edge

def leftRows : Rows := ![
  {0,1,2,3}, {1,2,3,4}, {5,6,7,8}, {8,9,10,11},
  {12,13,14,15}, {16,17,18,19}, {20,21,22,23}, {24,25,26,27}]

def rightRows : Rows := ![
  {0,1,2,3}, {2,3,4,5}, {6,7,8,9}, {8,9,10,11},
  {12,13,14,15}, {16,17,18,19}, {20,21,22,23}, {24,25,26,27}]

def rows (f : Rows) := univ.image f

def paired (f : Rows) := ∀ i j : Fin 8, i ≠ j →
    ((f i ∩ f j).Nonempty ↔ ({i,j} : Finset (Fin 8)) = {0,1} ∨ {i,j} = ({2,3} : Finset (Fin 8)))

def loadAt (F : Finset Edge) (i : Ground) := (F.filter fun A => i ∈ A).card

def single (f : Rows) := ∀ i : Fin 8, ∀ j : Fin 8, ∀ k : Fin 8,
  j ≠ i → k ≠ i → (f i ∩ f j).Nonempty → (f i ∩ f k).Nonempty → j = k

def flower (f : Rows) (I : Finset (Fin 8)) : Prop :=
  ∃ K : Edge, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ∩ f j = K

def neighbors (f : Rows) := univ.filter (fun p : Fin 8 × Fin 8 =>
  p.1 < p.2 ∧ (f p.1 ∩ f p.2).card = 3)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem raw_left : ∀ i : Fin 8, (leftRows i).card = 4 := by decide +kernel
theorem raw_right : ∀ i : Fin 8, (rightRows i).card = 4 := by decide +kernel
theorem sizes : (rows leftRows).card = 8 ∧ (rows rightRows).card = 8 := by decide +kernel
theorem supports : (usedPoints (rows leftRows)).card = 28 ∧
    (usedPoints (rows rightRows)).card = 28 := by decide +kernel
theorem counts : (shadow 3 (rows leftRows)).card = 31 ∧
    (shadow 3 (rows rightRows)).card = 32 := by decide +kernel
theorem exchanges : (neighbors leftRows).card = 1 ∧
    (neighbors rightRows).card = 0 := by decide +kernel
theorem loads : (∀ i, loadAt (rows leftRows) i ≤ 2) ∧
    (∀ i, loadAt (rows rightRows) i ≤ 2) := by decide +kernel
theorem paired_left : paired leftRows := by unfold paired;decide +kernel
theorem paired_right : paired rightRows := by unfold paired;decide +kernel
theorem pair_matching : ∀ i j k : Fin 8, i ≠ j → i ≠ k →
    (({i,j} : Finset (Fin 8)) = {0,1} ∨ {i,j} = ({2,3} : Finset (Fin 8))) →
    (({i,k} : Finset (Fin 8)) = {0,1} ∨ {i,k} = ({2,3} : Finset (Fin 8))) →
    j = k := by decide +kernel

end VCShadow.Probe
#print axioms VCShadow.Probe.counts
#print axioms VCShadow.Probe.loads
