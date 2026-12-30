import Std
set_option autoImplicit false
namespace Reserve

/-- The third vertex t of a contact owner and its page tip w
    give the only possible spoke tw of the same book. -/
structure Extra {V : Type} (p v : V) (free : Prop) where
  third : V
  tip : V
  farBase : Prop
  spoke : third = p ∨ third = v ∨ tip = p ∨ tip = v
  notThirdP : third ≠ p
  notTipP : tip ≠ p
  noSecondBase : tip = v → ¬farBase
  oldAtV : third = v → ¬free
  freeAtV : tip = v → ¬farBase → free

/-- Either the fixed edge bv or the external edge bv would be used. -/
theorem forced {V : Type} {p v : V} {free : Prop} (e : Extra p v free) :
    (e.third = v ∧ ¬free) ∨ (e.tip = v ∧ ¬e.farBase ∧ free) := by
  rcases e.spoke with h|h|h|h
  · exact False.elim (e.notThirdP h)
  · exact Or.inl ⟨h,e.oldAtV h⟩
  · exact False.elim (e.notTipP h)
  · exact Or.inr ⟨h,e.noSecondBase h,e.freeAtV h (e.noSecondBase h)⟩

theorem fourImpossible {V : Type} {p v : V} {free : Prop}
    (e f : Extra p v free) (oldDisjoint : e.third ≠ f.third)
    (incoming : ¬(e.tip = v ∧ ¬e.farBase ∧ f.tip = v ∧ ¬f.farBase)) : False := by
  rcases forced e with ⟨h,hn⟩|⟨h,he,hf⟩ <;>
    rcases forced f with ⟨i,hin⟩|⟨i,hi,hg⟩
  · exact oldDisjoint (h.trans i.symm)
  · exact hn hg
  · exact hin hf
  · exact incoming ⟨h,he,i,hi⟩

/-- A maximum ordinary matching is a nodup list of resource pairs.
    Charging a deleted pair to one of its deleted endpoints. -/
theorem injectDeleted {A : Type} (l : List (A × A))
    (disjoint : ∀ p ∈ l, ∀ q ∈ l, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (take : A × A → A)
    (endpoint : ∀ p ∈ l, take p = p.1 ∨ take p = p.2)
    (p q : A × A) (hp : p ∈ l) (hq : q ∈ l) (eq : take p = take q) :
    p = q := by
  apply Classical.byContradiction
  intro h
  obtain ⟨h1,h2,h3,h4⟩ := disjoint p hp q hq h
  rcases endpoint p hp with a|a <;> rcases endpoint q hq with b|b
  · exact h1 (a.symm.trans (eq.trans b))
  · exact h2 (a.symm.trans (eq.trans b))
  · exact h3 (a.symm.trans (eq.trans b))
  · exact h4 (a.symm.trans (eq.trans b))

theorem repair (s k loss : Nat) (pos : 0 < s) (a : loss ≤ 3*s)
    (b : loss ≤ 8) (large : 2*s-1+min (3*s) 8 ≤ k) :
    2*(s-1) < k-loss := by omega

theorem budget (n m q saved cost : Nat)
    (bound : cost+saved ≤ n+2*m+q) (enough : q ≤ n+saved) :
    cost ≤ 2*(n+m) := by omega

#print axioms forced
#print axioms fourImpossible
#print axioms injectDeleted
#print axioms repair
#print axioms budget
end Reserve
