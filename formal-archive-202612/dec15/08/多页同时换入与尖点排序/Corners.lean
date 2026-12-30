import Std
set_option autoImplicit false
namespace Corners

/-- Each request in I touches at most one page in a given book.
    Two requests touching the same book touch the same page. -/
theorem selectAvoiding {I Book Page : Type}
    (inBook : Book → Page → Prop) (touch : I → Book → Page → Prop)
    (two : ∀ b, ∃ p q, inBook b p ∧ inBook b q ∧ p ≠ q)
    (coherent : ∀ i j b p q, touch i b p → touch j b q → p = q) :
    ∃ f : Book → Page, ∀ b, inBook b (f b) ∧ ∀ i, ¬touch i b (f b) := by
  classical
  have one : ∀ b, ∃ p, inBook b p ∧ ∀ i, ¬touch i b p := by
    intro b
    obtain ⟨p,q,hp,hq,hne⟩ := two b
    by_cases seen : ∃ i, touch i b p
    · obtain ⟨i,hi⟩ := seen
      exact ⟨q,hq, fun j hj => hne (coherent i j b p q hi hj)⟩
    · exact ⟨p,hp, fun i hi => seen ⟨i,hi⟩⟩
  exact ⟨fun b => Classical.choose (one b), fun b => Classical.choose_spec (one b)⟩

/-- 0,1,2 denote the vertices of the joint request. With third
    side 12 a spoke, send out its tip and the shared vertex 0. -/
def allocation (tipAtOne : Bool) : Nat × Nat :=
  if tipAtOne then (1,0) else (0,2)
theorem twoContacts (tipAtOne : Bool) :
    let p := allocation tipAtOne
    (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 2) ∧ p.1 ≠ p.2 ∧
    (p.1 = 0 ∨ p.2 = 0) ∧ (if tipAtOne then p.1 = 1 else p.2 = 2) := by
  cases tipAtOne <;> decide

theorem threeContacts :
    let t : List ((Nat × Nat) × Nat) := [((0,1),0),((1,2),1),((2,0),2)]
    (t.map Prod.snd).Nodup ∧ t.all (fun p => p.2 == p.1.1 || p.2 == p.1.2) = true := by
  decide

theorem separate {A B : Type} (inside : B → A → Prop) (u v : A)
    (fixed : ∀ b, inside b u → ¬inside b v)
    (i j : B) (iu : inside i u) (jv : inside j v) : i ≠ j := by
  intro eq
  subst j
  exact fixed i iu jv

/-- No estimates on d or on the number of joint requests. -/
theorem budget (k n n3 d t r z cost : Nat)
    (parts : k = n+d+t+r) (books : n3 ≤ n)
    (allBooks : cost ≤ n+z+3*r+2*d+n3+t)
    (colour : 4*cost + t ≤ 4*(n+z+3*r+2*d+2*t) + 2*n3) :
    cost + (n-n3) + max t ((2*n3+t+3)/4) ≤ 2*k+r+z ∧
    (r+z ≤ (n+1)/2 → cost ≤ 2*k) ∧
    (n3 = 0 → r+z ≤ n → cost ≤ 2*k) := by omega

#print axioms selectAvoiding
#print axioms twoContacts
#print axioms threeContacts
#print axioms separate
#print axioms budget
end Corners
