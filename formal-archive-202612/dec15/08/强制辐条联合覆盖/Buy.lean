import Std

/- The graph construction in the accompanying note supplies independent
   choices of maximum packings and the local payment assumptions. -/
namespace StarBuy
universe u v w t

/-- If a request hits every product choice in some coordinate, then
    there is one coordinate on which every choice hits it. -/
theorem forced_coordinate {ι : Type u} {M : ι → Type v}
    (hit : (i : ι) → M i → Prop)
    (h : ∀ f : (i : ι) → M i, ∃ i, hit i (f i)) :
    ∃ i, ∀ m, hit i m := by
  classical
  apply Classical.byContradiction
  intro hbad
  have evade : ∀ i, ∃ m, ¬ hit i m := by
    intro i
    apply Classical.byContradiction
    intro n
    apply hbad
    refine ⟨i, fun m => ?_⟩
    apply Classical.byContradiction
    intro hm
    exact n ⟨m,hm⟩
  let f := fun i => Classical.choose (evade i)
  obtain ⟨i, hi⟩ := h f
  exact Classical.choose_spec (evade i) hi

/-- The output chooses one cover per piece before quantifying over all
    requests. Covers and packings may be dependent types carrying budgets. -/
theorem simultaneous {ι : Type u} {M : ι → Type v} {C : ι → Type w}
    {P : Type t} (hit : P → (i : ι) → M i → Prop)
    (paid : P → (i : ι) → C i → Prop)
    (blocked : ∀ p, ∀ f : (i : ι) → M i, ∃ i, hit p i (f i))
    (buy : ∀ i, ∃ c : C i, ∀ p, (∀ m : M i, hit p i m) → paid p i c) :
    ∃ g : (i : ι) → C i, ∀ p, ∃ i, paid p i (g i) := by
  refine ⟨fun i => Classical.choose (buy i), fun p => ?_⟩
  obtain ⟨i, hi⟩ := forced_coordinate (hit p) (blocked p)
  exact ⟨i, Classical.choose_spec (buy i) p hi⟩

/-- Deleting a compulsory edge from a slack-one piece leaves equality. -/
theorem pivot (d e tau residual : Nat) (slack : tau + 1 = 2*d)
    (compulsory : e + 1 = d) (restore : tau ≤ residual + 1)
    (proper : residual ≤ 2*e) : residual = 2*e := by omega

/-- The two-port alternative, with no outstanding singleton. -/
theorem profile (d t0 t1 t2 top r : Nat)
    (pa : t1 = 2*d) (restoreA : t1 ≤ t0+1) (mono : t0 ≤ t1)
    (restoreP : top ≤ t1+1) (restoreOther : top ≤ t2+1)
    (inactive : t2 ≤ 2*d) (fail : 2*d < top)
    (proper : top ≤ 2*r) (one : r ≤ d+1) :
    (t0 = 2*d ∨ t0+1 = 2*d) ∧ t2 = 2*d ∧ top = 2*d+1 ∧ r = d+1 := by
  omega

/-- The numbers pay for the pivot and two recursive sides. The other
    pieces have total rank z. -/
theorem combine (d a b z ca cb cz : Nat) (rank : d = a+b+z+1)
    (left : ca ≤ 2*a) (right : cb ≤ 2*b) (rest : cz ≤ 2*z) :
    1+ca+cb+cz+1 ≤ 2*d := by omega

#print axioms forced_coordinate
#print axioms simultaneous
#print axioms pivot
#print axioms profile
#print axioms combine
end StarBuy
