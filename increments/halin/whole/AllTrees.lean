import Row0
import Row1
import Row2
import Row3
import Row4
import Row5
import Row6
import Row7
import Row8
import Row9
import Row10
import Index
/-!
Exhaustive classification by induction on the ordered tree, with no
restriction on the number of vertices.
-/
namespace Halin.Whole

theorem all_rules (i j : Form) : Rule i j := by
  cases i
  · exact rules0 j
  · exact rules1 j
  · exact rules2 j
  · exact rules3 j
  · exact rules4 j
  · exact rules5 j
  · exact rules6 j
  · exact rules7 j
  · exact rules8 j
  · exact rules9 j
  · exact rules10 j

theorem all_trees (t : Tree) : Offered t (states (form t)) := by
  induction t with
  | leaf => exact start_ok
  | node x y hx hy =>
    exact all_rules (form x) (form y) x y (is_tip x) (is_tip y) hx hy

theorem five_except {t : Tree} (ht : t ≠ .leaf) (h : t.size ≠ 3) :
    Colourable (Graph t) 5 := by
  apply end_ok ht (all_trees t)
  apply can_finish
  · intro q
    have e := is_tip t
    rw [q] at e
    cases t with
    | leaf => contradiction
    | node x y => contradiction
  · rw [rank_eq]
    omega

theorem index_unique {V : Type} {A : V → V → Prop} {q r : Nat}
    (u : Index A q) (v : Index A r) : q = r := by
  rcases Nat.lt_trichotomy q r with h|h|h
  · exact (v.2 q h u.1).elim
  · exact h
  · exact (u.2 r h v.1).elim

theorem classification {t : Tree} (ht : t ≠ .leaf) :
    Index (Graph t) (if t.size = 3 then 6 else 5) := by
  split
  · exact prism_index (by assumption)
  · exact (five_iff ht).mpr (five_except ht (by assumption))

theorem exactly_five {t : Tree} (ht : t ≠ .leaf) :
    Index (Graph t) 5 ↔ t.size ≠ 3 := by
  refine ⟨fun h n => ?_,fun n => (five_iff ht).mpr (five_except ht n)⟩
  exact (by decide : 5 ≠ 6) (index_unique h (prism_index n))

theorem exactly_six {t : Tree} (ht : t ≠ .leaf) :
    Index (Graph t) 6 ↔ t.size = 3 := by
  refine ⟨fun h => ?_,prism_index⟩
  by_contra n
  exact (by decide : 6 ≠ 5) (index_unique h ((exactly_five ht).mpr n))
end Halin.Whole
#print axioms Halin.Whole.all_trees
#print axioms Halin.Whole.classification
#print axioms Halin.Whole.exactly_five
#print axioms Halin.Whole.exactly_six
