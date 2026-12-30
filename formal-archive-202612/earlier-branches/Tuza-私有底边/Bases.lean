import Mathlib.Tactic

namespace SupportedBase
open Finset

variable {V : Type*}

def tri (a b c : V) (v : V) : Prop := v=a ∨ v=b ∨ v=c

def Apart (A B : V → Prop) : Prop :=
  ∀ u v, A u → A v → B u → B v → u=v

theorem apart_of_anchor {A B : V → Prop} {w : V}
    (meet : ∀ u, A u → B u → u=w) : Apart A B := by
  intro u v au av bu bv
  exact (meet u au bu).trans (meet v av bv).symm

theorem centre_against (a b h : V) (U : V → Prop) (t : V)
    (ea : ¬ U a) (eb : ¬ U b) (eh : ¬ U h) :
    Apart (tri a b h) (fun v => U v ∨ v=t) := by
  apply apart_of_anchor (w:=t)
  unfold tri
  grind

theorem same_leaf {x p q h g : V} (pq : p≠q) (ph : p≠g) (qh : q≠h)
    (edge : ¬ Apart (tri x p h) (tri x q g)) : h=g := by
  by_contra no
  apply edge
  apply apart_of_anchor (w:=x)
  unfold tri
  grind

theorem distinct_centres {x y z a b : V} {E : V → V → Prop}
    (xa : E x a) (yb : E y b) (za : E z a)
    (clique : ∀ v, E x v → E y v → E z v → False) :
    a ≠ b := by
  rintro rfl
  exact clique a xa yb za

theorem distinct_leaves {x y p q : V} {base : V → V → Prop}
    (xp : base x p) (yq : base y q)
    (free : ∀ v, base x v → base y v → False) : p ≠ q := by
  rintro rfl
  exact free p xp yq

theorem outside_neighbourhood {x p a z : V} {E : V → V → Prop}
    (xz : E x z) (az : E a z)
    (clique : ∀ v, E x v → E p v → E a v → False) :
    ¬ E p z := fun h => clique _ xz h az

theorem opposite_crossings {x y z a b : V}
    (xy : x≠y) (xb : x≠b) (ay : a≠y) (ab : a≠b) :
    Apart (tri x z a) (tri y z b) := by
  apply apart_of_anchor (w:=z)
  unfold tri
  grind

theorem opposite_pages {x y p q h : V}
    (xy : x≠y) (xq : x≠q) (py : p≠y) (pq : p≠q) :
    Apart (tri x p h) (tri y q h) := by
  apply apart_of_anchor (w:=h)
  unfold tri
  grind

theorem crossing_page {x z a y p h : V}
    (zp : z≠p) (zh : z≠h) (zy : z≠y)
    (ap : a≠p) (ah : a≠h) (ay : a≠y) :
    Apart (tri x z a) (tri y p h) := by
  apply apart_of_anchor (w:=x)
  unfold tri
  grind

theorem outer_crossing {x z a : V} {Q : V → Prop}
    (ox : ¬ Q x) (oz : ¬ Q z) : Apart Q (tri x z a) := by
  apply apart_of_anchor (w:=a)
  unfold tri
  grind

theorem outer_page (u v t x p h : V) (E : V → Prop)
    (eu : E u) (ev : E v) (np : ¬ E p) (nh : ¬ E h)
    (xu : x≠u) (xv : x≠v) : Apart (tri u v t) (tri x p h) := by
  apply apart_of_anchor (w:=t)
  unfold tri
  grind

theorem centred_pages (a b h c d g : V) (E : V → Prop)
    (ea : E a) (eb : E b) (ng : ¬ E g)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    Apart (tri a b h) (tri c d g) := by
  apply apart_of_anchor (w:=h)
  unfold tri
  grind

section Covers
variable {I E : Type*} [DecidableEq E]

def Packing (F : Finset E → Prop) (P : Finset (Finset E)) : Prop :=
  (∀ A ∈ P, F A ∧ A.Nonempty) ∧
  ∀ A ∈ P, ∀ B ∈ P, A≠B → Disjoint A B

theorem combine {F : Finset E → Prop} {P W : Finset (Finset E)}
    (left : Packing F P) (right : Packing F W)
    (cross : ∀ A ∈ P, ∀ B ∈ W, Disjoint A B) :
    Packing F (P ∪ W) ∧ (P ∪ W).card=P.card+W.card := by
  constructor
  · constructor
    · intro A ha
      exact (mem_union.mp ha).elim (left.1 _) (right.1 _)
    intro A ha B hb ne
    rcases mem_union.mp ha with hp | hw <;> rcases mem_union.mp hb with h | k
    · exact left.2 A hp B h ne
    · exact cross A hp B k
    · exact (cross B h A hw).symm
    · exact right.2 A hw B k ne
  · apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro A hp hw
    obtain ⟨e,h⟩ := (left.1 A hp).2
    exact disjoint_left.mp (cross A hp A hw) h h

theorem no_exchange {F : Finset E → Prop} {P D W : Finset (Finset E)}
    (pack : Packing F P) (sub : D ⊆ P) (small : D.card ≤ 5)
    (ins : Packing F W)
    (cross : ∀ A ∈ P \ D, ∀ B ∈ W, Disjoint A B)
    (localOpt : ∀ U, Packing F U → (P \ U).card ≤ 5 → U.card ≤ P.card) :
    W.card ≤ D.card := by
  have rem : Packing F (P \ D) :=
    ⟨fun A ha => pack.1 A (mem_sdiff.mp ha).1,
      fun A ha B hb => pack.2 A (mem_sdiff.mp ha).1 B (mem_sdiff.mp hb).1⟩
  obtain ⟨newP,n⟩ := combine rem ins cross
  have less : P \ ((P \ D) ∪ W) ⊆ D := by
    intro A ha
    have h := mem_sdiff.mp ha
    by_contra no
    exact h.2 (mem_union_left _ (mem_sdiff.mpr ⟨h.1,no⟩))
  have opt := localOpt _ newP ((card_le_card less).trans small)
  have le := card_le_card sub
  rw [n,card_sdiff_of_subset sub] at opt
  omega

theorem short_exchange (r : ℕ) (hr : r=2 ∨ r=3) :
    r≤5 ∧ ¬(r+1≤r) := by omega

theorem opposite_exchange (s : ℕ) (hs : s≤2) :
    3+s≤5 ∧ ¬(4+s≤3+s) := by omega

def choose (need : Bool → Prop) [DecidablePred need] : Bool :=
  if need true then true else false

theorem chooses {need : Bool → Prop} [DecidablePred need]
    (consistent : ¬(need false ∧ need true)) {b : Bool} (hb : need b) :
    choose need=b := by
  cases b
  · have n : ¬ need true := fun h => consistent ⟨hb,h⟩
    simp [choose,n]
  · simp [choose,hb]

theorem supported_cover
    (P : Finset I) (base : I → E) (side : I → Bool → E)
    (need : I → Bool → Prop)
    (consistent : ∀ i ∈ P, ¬(need i false ∧ need i true))
    (family : Finset E → Prop)
    (record : ∀ Q, family Q →
      (∃ i ∈ P, base i ∈ Q) ∨
      (∃ i ∈ P, ∃ b, need i b ∧ side i b ∈ Q)) :
    ∃ f : I → Bool, ∃ C : Finset E,
      C=P.biUnion (fun i => {base i,side i (f i)}) ∧
      C.card ≤ 2*P.card ∧ ∀ Q, family Q → ∃ e ∈ Q, e ∈ C := by
  classical
  let f := fun i => choose (need i)
  refine ⟨f,_,rfl,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ P, ({base i,side i (f i)} : Finset E).card := card_biUnion_le
      _ ≤ ∑ _i ∈ P, 2 := by
        apply sum_le_sum
        intro i _
        exact (card_insert_le _ _).trans (by simp)
      _ = 2*P.card := by simp [Nat.mul_comm]
  intro Q hQ
  rcases record Q hQ with ⟨i,hi,e⟩ | ⟨i,hi,b,hb,e⟩
  · exact ⟨base i,e,mem_biUnion.mpr ⟨i,hi,by simp⟩⟩
  · have eq : f i=b := chooses (consistent i hi) hb
    exact ⟨side i b,e,mem_biUnion.mpr ⟨i,hi,by simp [eq]⟩⟩
end Covers

#print axioms apart_of_anchor
#print axioms centre_against
#print axioms same_leaf
#print axioms distinct_centres
#print axioms distinct_leaves
#print axioms outside_neighbourhood
#print axioms opposite_crossings
#print axioms opposite_pages
#print axioms crossing_page
#print axioms outer_crossing
#print axioms outer_page
#print axioms centred_pages
#print axioms combine
#print axioms no_exchange
#print axioms short_exchange
#print axioms opposite_exchange
#print axioms chooses
#print axioms supported_cover

end SupportedBase
