import LocalClass
import LocalFields
import Mathlib.Tactic.FinCases

/-! At a local complement the center interchanges the singleton and
closed-neighborhood tests. Its neighbors interchange the open and
closed tests. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a i : Fin n}

abbrev Rule (n : ℕ) := Fin n → Fin 3
def select (d : Fin 3) (x y : V) := if d=0 then x else if d=1 then y else x+y
def centerSwap := Equiv.swap (0:Fin 3) 2
def nearSwap := Equiv.swap (1:Fin 3) 2

noncomputable def alter (G : SimpleGraph (Fin n)) (a : Fin n) (p : Rule n) : Rule n :=
  fun i => if i=a then centerSwap (p i) else if G.Adj a i then nearSwap (p i) else p i

lemma center_select : ∀ d x y, select (centerSwap d) (x+y) y=select d x y := by
  decide +kernel
lemma near_select : ∀ d x y, select (nearSwap d) x (y+x)=select d x y := by
  decide +kernel
lemma near_nonzero : ∀ d, nearSwap d≠0 ↔ d≠0 := by decide +kernel

lemma reverse_rule (G : SimpleGraph (Fin n)) (a : Fin n) (p : Rule n) :
    alter (localAt G a) a (alter G a p)=p := by
  funext i
  simp only [alter,center]
  split_ifs <;> simp [centerSwap,nearSwap]

def passes (G : SimpleGraph (Fin n)) (p : Rule n) (z : Labels n) :=
  ∀ i, select (p i) (z i) (fieldAt G z i)≠0

def feasible (G : SimpleGraph (Fin n)) (p : Rule n) := ∃ z, passes G p z

theorem forward {p : Rule n} {z : Labels n} (h : passes G p z) (a : Fin n) :
    passes (localAt G a) (alter G a p) (mutate G a z) := by
  intro i
  rw [field_change]
  by_cases he : i=a
  · subst i
    have h0 : ¬G.Adj a a := fun e => e.ne rfl
    rw [alter,if_pos rfl,mutate,change,if_pos rfl,if_neg h0,center_select]
    exact h a
  by_cases ha : G.Adj a i
  · simp only [alter,mutate,change,if_neg he,if_pos ha,near_select]
    exact h i
  simp only [alter,mutate,change,if_neg he,if_neg ha]
  exact h i

theorem pull {p : Rule n} (h : feasible (localAt G a) (alter G a p)) : feasible G p := by
  obtain ⟨z,hz⟩ := h
  have ht := forward hz a
  rw [reverse_rule,local_twice] at ht
  exact ⟨_,ht⟩

def active (p : Rule n) := univ.filter fun i => p i≠0

lemma mem_active {p : Rule n} : i∈active p ↔ p i≠0 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma shrink {p : Rule n} (G : SimpleGraph (Fin n)) (ha : p a=2) :
    (active (alter G a p)).card < (active p).card := by
  apply card_lt_card
  have he : alter G a p a=0 := by simp [alter,ha,centerSwap]
  refine ⟨?_,fun h => (mem_filter.mp (h (mem_filter.mpr
    ⟨mem_univ a,by rw [ha];decide⟩))).2 he⟩
  intro j hj
  rw [mem_active,alter] at hj
  rw [mem_active]
  by_cases h : j=a
  · subst j;rw [ha];decide
  rw [if_neg h] at hj
  split at hj
  · exact (near_nonzero _).mp hj
  exact hj

lemma unchanged {p : Rule n} (G : SimpleGraph (Fin n)) (ha : p a=1) :
    active (alter G a p)=active p := by
  ext i
  rw [mem_active,mem_active,alter]
  by_cases h : i=a
  · subst i;rw [if_pos rfl,ha];decide
  rw [if_neg h]
  split
  · exact near_nonzero _
  rfl

lemma promote {p : Rule n} (h : G.Adj a i) (hi : p i=1) : alter G a p i=2 := by
  rw [alter,if_neg h.ne.symm,if_pos h,hi]
  decide

#print axioms forward
#print axioms pull
#print axioms shrink
#print axioms unchanged
end OMA.S_half_connected_spanning_subgraphs.Phase
