import Std
namespace ThreeSlots
abbrev Hue := Fin 3

/-- A proper sequence of n colours with the indicated first and last terms. -/
inductive Ends : Nat → Hue → Hue → Prop where
  | single (x : Hue) : Ends 1 x x
  | prepend {n : Nat} {x y z : Hue} : x ≠ y → Ends n y z → Ends (n+1) x z

theorem spare (x y : Hue) : ∃ z : Hue, z ≠ x ∧ z ≠ y := by
  by_cases h : (0 : Hue) ≠ x ∧ (0 : Hue) ≠ y
  · exact ⟨0,h⟩
  by_cases k : (1 : Hue) ≠ x ∧ (1 : Hue) ≠ y
  · exact ⟨1,k⟩
  refine ⟨2, ?_, ?_⟩ <;> unfold Hue at * <;> omega

theorem arbitrary_path (n : Nat) (x y : Hue) : Ends (n+3) x y := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z,zx,zy⟩ := spare x y
    exact .prepend (Ne.symm zx) (.prepend zy (.single y))
  | succ n ih =>
    obtain ⟨z,zx,_⟩ := spare x y
    exact .prepend (Ne.symm zx) (ih z)

/-- If a two-edge path cannot leave colour q unused at the middle, both
    endpoint lists must be exactly the same pair. -/
theorem exception (L R : Hue → Prop) (q : Hue)
    (left : ∀ z, ∃ x, L x ∧ x ≠ z)
    (right : ∀ z, ∃ x, R x ∧ x ≠ z)
    (blocked : ∀ x y, L x → R y → x ≠ q → y ≠ q → x = y) :
    ∃ p, p ≠ q ∧ (∀ x, L x ↔ x = p ∨ x = q) ∧
      (∀ x, R x ↔ x = p ∨ x = q) := by
  obtain ⟨p,lp,pq⟩ := left q
  obtain ⟨t,rt,tq⟩ := right q
  have pt := blocked p t lp rt pq tq
  subst t
  obtain ⟨a,la,ap⟩ := left p
  obtain ⟨b,rb,bp⟩ := right p
  have aq : a = q := by
    apply Classical.byContradiction
    exact fun h => ap (blocked a p la rt h pq)
  have bq : b = q := by
    apply Classical.byContradiction
    exact fun h => bp (blocked p b lp rb pq h).symm
  subst a
  subst b
  refine ⟨p, pq, ?_, ?_⟩
  · intro x
    constructor
    · intro lx
      by_cases xq : x = q
      · exact Or.inr xq
      exact Or.inl (blocked x p lx rt xq pq)
    · rintro (rfl | rfl)
      · exact lp
      · exact la
  · intro x
    constructor
    · intro rx
      by_cases xq : x = q
      · exact Or.inr xq
      exact Or.inl (blocked p x lp rx pq xq).symm
    · rintro (rfl | rfl)
      · exact rt
      · exact rb

/-- On the cycle made by a chord, p and q are the two prescribed missing
    colours at the chord ends. When the original route has at least three
    edges, even p = q is allowed. -/
theorem chord (n : Nat) (p q : Hue) :
    ∃ e x y : Hue, e ≠ p ∧ e ≠ q ∧ x ≠ e ∧ x ≠ p ∧
       y ≠ e ∧ y ≠ q ∧ Ends (n+3) x y := by
  obtain ⟨e,ep,eq⟩ := spare p q
  obtain ⟨x,xe,xp⟩ := spare e p
  obtain ⟨y,ye,yq⟩ := spare e q
  exact ⟨e,x,y,ep,eq,xe,xp,ye,yq,arbitrary_path n x y⟩

theorem short_chord (p q : Hue) (hpq : p ≠ q) :
    ∃ e : Hue, e ≠ p ∧ e ≠ q ∧ Ends 2 q p := by
  obtain ⟨e,ep,eq⟩ := spare p q
  exact ⟨e,ep,eq,.prepend (Ne.symm hpq) (.single p)⟩

theorem half (a m d n s z w r : Nat)
    (cost : 2*a+max 1 (d+z) ≤ w)
    (extend : w+s ≤ 2*a+n) (split : m = n+d) (bound : w ≤ 2*r) :
    2*n ≥ m+s+z ∧ 0 < n ∧ a < r := by omega

theorem forced_payment (a m t d b ell s z q h p : Nat)
    (split : m = d+ell+2*b+t)
    (cost : 2*(a+m)+z ≤ 2*t+2*b+ell+d+q+h)
    (old : h ≤ p+t+ell+2*b) :
    2*a+(m-t)+z ≤ q+h ∧
    (∀ eta : Nat, q+p+s = 2*a+eta → t+eta ≥ d+s+z) := by
  constructor
  · omega
  · intro eta hpay
    omega

#print axioms spare
#print axioms arbitrary_path
#print axioms exception
#print axioms chord
#print axioms short_chord
#print axioms half
#print axioms forced_payment
end ThreeSlots
