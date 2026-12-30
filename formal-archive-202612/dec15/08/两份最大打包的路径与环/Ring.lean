import Std
set_option autoImplicit false
namespace RingCover

variable {I E T : Type}

/-- A candidate triangle uses at least two distinct edges from this set. -/
def two (edge : T → E → Prop) (t : T) (X : E → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ X x ∧ X y ∧ edge t x ∧ edge t y

/-- Switching in the first request would make the other request meet three
    vertices. The contact-count rule here is an input from the graph proof. -/
theorem tips_separate (extra : I → E) (contact : I → I → Nat)
    (count : ∀ i j, i ≠ j → extra i = extra j → contact i j ≥ 3)
    (path : ∀ i j, i ≠ j → contact i j ≤ 2) :
    ∀ i j, i ≠ j → extra i ≠ extra j := by
  intro i j hij h
  have h₁ := count i j hij h
  have h₂ := path i j hij
  omega

/-- Each choice drops the shared status of the chosen contact. If all the
    chosen rotations coexist, we can destroy every unique hit at once. -/
theorem double_hit (edge : T → E → Prop) (X : I → E → Prop)
    (keep : (I → E) → I → E → Prop)
    (nonempty : ∀ i, ∃ x, X i x)
    (loses : ∀ f : I → E, (∀ i, X i (f i)) →
      ∀ i x, keep f i x → X i x ∧ x ≠ f i)
    (t : T)
    (rule : ∀ f : I → E, (∀ i, X i (f i)) →
      (∃ i x, keep f i x ∧ edge t x) ∨ (∃ i, two edge t (X i))) :
    ∃ i, two edge t (X i) := by
  classical
  by_cases yes : ∃ i, two edge t (X i)
  · exact yes
  have localChoice : ∀ i, ∃ x, X i x ∧ ∀ y, X i y → edge t y → y = x := by
    intro i
    by_cases hits : ∃ x, X i x ∧ edge t x
    · obtain ⟨x, hx, ht⟩ := hits
      refine ⟨x, hx, ?_⟩
      intro y hy hy'
      exact Classical.byContradiction fun ne => yes ⟨i, y, x, ne, hy, hx, hy', ht⟩
    · obtain ⟨x, hx⟩ := nonempty i
      exact ⟨x, hx, fun y hy hy' => False.elim (hits ⟨y, hy, hy'⟩)⟩
  let f : I → E := fun i => Classical.choose (localChoice i)
  have valid : ∀ i, X i (f i) := fun i => (Classical.choose_spec (localChoice i)).1
  rcases rule f valid with ⟨i, x, hk, ht⟩ | done
  · obtain ⟨hx, ne⟩ := loses f valid i x hk
    exact False.elim (ne ((Classical.choose_spec (localChoice i)).2 x hx ht))
  · exact done

/-- Forbidden simultaneous omissions are tested within a ring, in the actual
    triangle family. There is no independence assumption between rings. -/
theorem cover (edge : T → E → Prop) (X skipped : I → E → Prop)
    (indep : ∀ i t x y, edge t x → edge t y → skipped i x → skipped i y → x = y)
    (t : T) (hit : ∃ i, two edge t (X i)) :
    ∃ i x, X i x ∧ ¬ skipped i x ∧ edge t x := by
  obtain ⟨i, x, y, ne, hx, hy, ex, ey⟩ := hit
  by_cases h : skipped i x
  · exact ⟨i, y, hy, fun h' => ne (indep i t x y ex ey h h'), ey⟩
  · exact ⟨i, x, hx, h, ex⟩

theorem accounting (cost k c g b mb rest idle active savings : Nat)
    (parts : k = c + g + b)
    (bill : cost + idle + savings ≤ 3*c + 2*g + mb + rest)
    (gain : active ≤ savings) :
    cost + (2*b + idle + active) ≤ 2*k + c + mb + rest := by
  omega

/-- Reachability includes zero-step paths. A cover of all marked reachable
    pairs gives a forward-closed choice without any uncovered mark left. -/
theorem forward_choice (reach : I → I → Prop)
    (refl : ∀ i, reach i i)
    (trans : ∀ a b c, reach a b → reach b c → reach a c)
    (left right buyL buyR : I → Prop)
    (pay : ∀ i j, left i → right j → reach i j → buyL i ∨ buyR j) :
    ∃ U : I → Prop, (∀ i j, U i → reach i j → U j) ∧
      (∀ i, left i → ¬ U i → buyL i) ∧ (∀ j, right j → U j → buyR j) := by
  refine ⟨fun j => ∃ i, left i ∧ ¬ buyL i ∧ reach i j, ?_, ?_, ?_⟩
  · rintro i j ⟨a, ha, hn, hi⟩ hij
    exact ⟨a, ha, hn, trans a i j hi hij⟩
  · intro i hi h
    exact Classical.byContradiction fun hn => h ⟨i, hi, hn, refl i⟩
  · rintro j hj ⟨i, hi, hn, hij⟩
    exact (pay i j hi hj hij).resolve_left hn

def marked15 : List Nat := [0,3,5,8,10,13]
def bill15 (j : Nat) : Nat :=
  (((List.range 7).map (fun a => (j + 2 * (a+1)) % 15)).filter
    (fun x => marked15.contains x)).length

theorem odd_gaps_not_exact :
    (List.range 15).all (fun j => 2 ≤ bill15 j) = true ∧ bill15 12 = 2 := by
  decide

#print axioms forward_choice
#print axioms odd_gaps_not_exact
#print axioms tips_separate
#print axioms double_hit
#print axioms cover
#print axioms accounting
end RingCover
