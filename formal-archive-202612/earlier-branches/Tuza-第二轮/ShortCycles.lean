import Mathlib.Tactic.LinearCombination

/-! Abstract finite lemmas for the pentagon and heptagon argument.
The paper supplies the map from graph configurations to these hypotheses. -/
namespace TuzaCycles

/-- Two tetrahedra at distance two along the transfer cycle cannot meet.
A point common to A and C would make a rainbow triangle, unless it coincides
with an old contact. Either coincidence violates the uniqueness of a contact. -/
theorem distance_two {V : Type*} (A B C : V → Prop)
    {x y : V} (ax : A x) (bx : B x) (by' : B y) (cy : C y) (ne : x ≠ y)
    (ab : ∀ p, A p → B p → p = x)
    (bc : ∀ p, B p → C p → p = y)
    (ban : ∀ p, p ≠ x → p ≠ y → A p → C p → A x → B x → B y → C y → False) :
    ∀ p, A p → ¬C p := by
  intro p ap cp
  apply ban p _ _ ap cp ax bx by' cy
  · intro eq
    subst p
    exact ne (bc x bx cp)
  · intro eq
    subst p
    exact ne (ab y ap by').symm

/-- Deleting edge i of the 2r+1 cycle: the extra independent vertex
is available avoiding vertex zero whenever i is odd. -/
def takeCut (i v : ℕ) : Prop :=
  (v ≤ i ∧ v % 2 = 1) ∨ (i < v ∧ v % 2 = 0)

theorem cut_independent {i v : ℕ} (h : v ≠ i) :
    ¬(takeCut i v ∧ takeCut i (v+1)) := by unfold takeCut; omega

theorem cut_avoids_zero (i : ℕ) : ¬ takeCut i 0 := by unfold takeCut; omega

theorem cut_count (r i : ℕ) (hi : i < 2*r+1) (odd : i%2=1) :
    (i+1)/2 + (r-i/2) = r+1 := by omega

/-- Congruence-free representatives for cyclic distance two. -/
def apart (n i j : ℕ) : Prop :=
  i+2 ≠ j ∧ j+2 ≠ i ∧ i+2 ≠ j+n ∧ j+2 ≠ i+n

/-- A single inside side ax (the other side is locked outside).
The fixed endpoint a is in cell 0 but not in cell n-1.
The only surviving transfer is edge 4 in a heptagon. -/
theorem outside_lock (n i : ℕ) (size : n=5 ∨ n=7) (hi : i<n)
    (even : i%2=0) (first : i ≠ 0) (last : i ≠ n-1)
    (separation : apart n i 0) : n=7 ∧ i=4 := by
  unfold apart at separation
  omega

/-- Two inside sides ax, bx. Edge i contains a, so if i=0 the apex
is the intercell contact at root zero. Then cell j meets cell n-1,
but cannot equal it (two blue sides of a page cannot lie in one root). -/
theorem no_inside_pair (n i j : ℕ) (size : n=5 ∨ n=7)
    (hi : i<n) (hj : j<n) (ei : i%2=0) (ej : j%2=0)
    (ij : i ≠ j) (iLast : i ≠ n-1) (jFirst : j ≠ 0)
    (aShared : apart n i 0) (xShared : apart n i j)
    (contact : i=0 → j ≠ n-1 ∧ apart n j (n-1)) : False := by
  unfold apart at *
  omega

-- h is the starting leaf. Relative positions 0,2,...,n-3 are leaves,
-- the odd positions are full, and n-1 has one incoming transfer.
def position (n h v : ℕ) (rev : Bool) : ℕ :=
  if rev then (h+n-v)%n else (v+n-h)%n

def leaf (n h v : ℕ) (rev : Bool) : Bool :=
  let x := position n h v rev
  (x%2 == 0) && (x != n-1)

def full (n h v : ℕ) (rev : Bool) : Bool := position n h v rev % 2 == 1

def votes (n : ℕ) (p : ℕ → Bool → Bool) : ℕ :=
  ((List.range n).map fun h => (p h false).toNat + (p h true).toNat).sum

def outsideVotes (v : ℕ) : ℕ :=
  votes 7 (fun h rev => !(full 7 h 0 rev) && leaf 7 h v rev)

theorem rotation_count :
    votes 5 (fun h rev => full 5 h 0 rev) = 4 ∧
    votes 7 (fun h rev => full 7 h 0 rev) = 6 ∧
    outsideVotes 4 = 3 ∧ outsideVotes 5 = 5 := by decide

/-- Alternating selection on even cycles and on cycles of length at least nine. -/
theorem long_budget (n : ℕ) (h : 9 ≤ n ∨ n%2 = 0) :
    4*n ≤ 9*(n/2) := by omega

theorem slots (j i l c s x y : ℤ)
    (free : 2*j+c ≤ i+l+s)
    (packing : 4*(s-5*x-7*y) ≤ 9*(c-2*x-3*y)) :
    8*j ≤ 4*i+4*l+5*c+2*x+y := by
  linear_combination 4*free + packing

/-- All prices scaled by 70. f5,f7 count one-gate ordinary sources;
d5,d7 count ordinary double-source gate incidences. varCost is the
scaled mean for sources selected as unpaired representatives. -/
theorem purchase (t p e k u l c x y f5 f7 d5 d7 varCost : ℤ)
    (f5pos : 0 ≤ f5) (d7pos : 0 ≤ d7)
    (cap5 : f5+d5 ≤ 5*x) (cap7 : f7+d7 ≤ 7*y)
    (switchCost : varCost ≤ 70*(4*x+6*y))
    (mean : 70*(t+p+3*e) ≤ 70*(3*k+u+3*c-6*x-9*y+l-2*x-3*y) +
      varCost + 35*(d5+d7) + 28*f5 + 55*f7) :
    2*(t+p+3*e)+3*x+y ≤ 2*(3*k+u+l+3*c) := by
  have h : 35*(2*(t+p+3*e)+3*x+y) ≤ 35*(2*(3*k+u+l+3*c)) := by
    linear_combination mean + switchCost + 35*cap5 + 55*cap7 + 7*f5pos + 20*d7pos
  omega

end TuzaCycles

namespace TuzaCycles

/-- For a cut transfer both slots are filled after inserting the page and
the transfer itself must keep its original orientation. Other transfers
can be directed simultaneously to all requested vertices. -/
theorem orient_after_cut {Root Edge : Type*} (left right : Edge → Root)
    (cut : Edge → Prop) (requested charged : Root → Prop)
    (old : Edge → Bool)
    (intact : ∀ r, requested r → ¬ charged r)
    (indep : ∀ e, ¬ cut e → requested (left e) → ¬ requested (right e)) :
    ∃ arrow : Edge → Bool, (∀ e, cut e → arrow e = old e) ∧
      ∀ r, requested r → ¬charged r ∧
       (∀ e, left e = r → cut e ∨ arrow e = false) ∧
       (∀ e, right e = r → cut e ∨ arrow e = true) := by
  classical
  let arrow := fun e => if cut e then old e else if requested (right e) then true else false
  refine ⟨arrow, fun e he => by simp [arrow, he], ?_⟩
  intro r hr
  refine ⟨intact r hr, ?_, ?_⟩
  · intro e he
    by_cases hc : cut e
    · exact Or.inl hc
    · have hn := indep e hc (he.symm ▸ hr)
      exact Or.inr (by simp [arrow, hc, hn])
  · intro e he
    by_cases hc : cut e
    · exact Or.inl hc
    · exact Or.inr (by simp [arrow, hc, he, hr])

-- An edge points right if its right vertex is full or its left is a leaf.
def towardRight (n h e : ℕ) (rev : Bool) : Bool :=
  full n h ((e+1)%n) rev || leaf n h e rev

def indegree (n h v : ℕ) (rev : Bool) : ℕ :=
  (towardRight n h ((v+n-1)%n) rev).toNat + (!towardRight n h v rev).toNat

def orientationAudit (n : ℕ) : Bool :=
  (List.range n).all fun h => [true,false].all fun rev =>
    (List.range n).all fun v =>
      (indegree n h v rev == if full n h v rev then 2 else if leaf n h v rev then 0 else 1)

def transferVotes (n : ℕ) : ℕ :=
  votes n (fun h rev => full n h 0 rev || full n h 1 rev)

set_option maxHeartbeats 800000 in
theorem all_rotations : orientationAudit 5 = true ∧ orientationAudit 7 = true ∧
    transferVotes 5 = 8 ∧ transferVotes 7 = 12 := by decide

end TuzaCycles
