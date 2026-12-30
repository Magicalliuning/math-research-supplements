import Mathlib.Tactic

/- Local steps in the two-batch argument. Each predicate is supplied
explicitly so that the graph and the integral flow remain written inputs. -/
namespace TuzaRepair
open Finset

/-- The unit arcs crossing a cut cover every large arc between
the selected groups, provided none of the large arcs crosses. -/
theorem cut_cover {L R : Type} (edge : L → R → Prop)
    (leftSide : L → Prop) (rightSide : R → Prop)
    (noLarge : ∀ x y, edge x y → leftSide x → rightSide y) :
    ∀ x y, edge x y → ¬ leftSide x ∨ rightSide y := by
  intro x y h
  by_cases e : leftSide x
  · exact Or.inr (noLarge x y h e)
  · exact Or.inl e

/-- Incoming members left after deleting a bipartite vertex cover
cannot reuse a resource across the two batches. -/
theorem surviving {V : Type} [DecidableEq V]
    (A B X Y : Finset (Finset V))
    (covered : ∀ x ∈ A, ∀ y ∈ B, ∀ e ∈ x, e ∈ y → x ∈ X ∨ y ∈ Y) :
    ∀ x ∈ A \ X, ∀ y ∈ B \ Y, Disjoint x y := by
  intro x hx y hy
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hb,hm⟩ := mem_sdiff.mp hy
  apply disjoint_left.mpr
  intro e he hf
  exact (covered x ha y hb e he hf).elim hn hm

/-- Different paired first members have distinct contact resources. -/
theorem distinct_contact {V I : Type} (left : I → Finset V)
    (disj : ∀ i j, i ≠ j → Disjoint (left i) (left j))
    (witness : I → V) (hit : ∀ i, witness i ∈ left i) :
    Function.Injective witness := by
  intro i j eq
  by_contra ne
  have h : witness i ∈ left j := eq.symm ▸ hit j
  exact disjoint_left.mp (disj i j ne) (hit i) h

theorem combine (p d r s x y c n : ℤ)
    (valid : n ≥ p-r-s+x+y-c) (opt : n ≤ p+d) :
    (x-r)+(y-s)-d ≤ c := by omega

theorem cut_bound (a b d i j c flowCost : ℤ)
    (cover : c ≥ i+j-d) (cost : flowCost ≥ a-i+b-j+c) :
    flowCost ≥ a+b-d := by omega

theorem requests (k q y s n : ℤ)
    (buy : 2*k-s ≤ 3*q+y+2*(n-q)) :
    k-n ≤ (q+y+s)/2 := by omega

theorem overall (a b d z s pairs : ℤ)
    (cap : pairs ≥ a+b-d) (loss : d-b ≤ (z+s)/2) :
    a-pairs ≤ (z+s)/2 := by omega

theorem strict_hit (a h z pairs pure other : ℤ)
    (eq : 2*h+z = 2*a) (respond : a-pairs ≤ (z-1)/2)
    (split : pairs = pure+other) (bound : pure ≤ h) :
    other ≥ 1 := by omega

theorem strict_neighbors (m r u v : ℤ) (nonempty : 0 < u)
    (maxSize : m-v+u ≤ m) (tie : m-v+u = m → r+u ≤ r) :
    u+1 ≤ v ∧ 2 ≤ v := by omega

theorem damaged_spokes (l g n z counted fromRows : ℤ)
    (quota : l-g-counted ≤ z/2) (exterior : counted-fromRows ≤ n) :
    fromRows ≥ l-g-z/2-n := by omega

theorem fan_lower (s paid extra : ℤ) (many : 2 ≤ s)
    (base : 1 ≤ paid) (miss : paid < 3 → extra ≥ s)
    (nonneg : 0 ≤ extra) :
    4*s+paid+extra ≥ 4*s+3 := by omega

theorem shortened (u whole held : ℤ) (n : whole = 2*3+2*u+3)
    (p : held = 2*3+u+3) : whole-held = u := by omega

#print axioms cut_cover
#print axioms surviving
#print axioms distinct_contact
#print axioms combine
#print axioms cut_bound
#print axioms requests
#print axioms overall
#print axioms strict_hit
#print axioms strict_neighbors
#print axioms damaged_spokes
#print axioms fan_lower
#print axioms shortened
end TuzaRepair
