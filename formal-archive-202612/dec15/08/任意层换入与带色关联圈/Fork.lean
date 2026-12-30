import Std
set_option autoImplicit false
namespace Fork

/- The ancestor relation is reflexive. Input below is restricted to one
    terminal and the colors in its dependency closure. -/
variable {C V : Type}

def Free (alt : C → V → Prop) (a b : C) : Prop :=
  ∀ x, alt a x → alt b x → False

/-- A whole closure is used. Two copies of the same supplier are one
    vertex, so disjointness is only required for different colors. -/
theorem switchTogether (old alt : C → V → Prop) (replace : C → Prop)
    (orig : ∀ a b, a ≠ b → Free old a b)
    (new : ∀ a b, replace a → replace b → a ≠ b → Free alt a b)
    (closed : ∀ a b x, replace a → alt a x → old b x → replace b) :
    ∀ a b, a ≠ b → Free (fun i x =>
      (replace i ∧ alt i x) ∨ (¬replace i ∧ old i x)) a b := by
  intro a b ne x ax bx
  rcases ax with ⟨ra,ea⟩ | ⟨na,ea⟩ <;>
    rcases bx with ⟨rb,eb⟩ | ⟨nb,eb⟩
  · exact new a b ra rb ne x ea eb
  · exact nb (closed a b x ra ea eb)
  · exact na (closed b a x rb eb ea)
  · exact orig a b ne x ea eb

/-- A failed compatibility test has no common earlier descendant.
    This includes the case where a path has length zero. -/
theorem onlyMeetAtTerminal (anc : C → C → Prop) (alt : C → V → Prop)
    (term a b : C) (x : V)
    (ok : ∀ i, i ≠ term → ∀ j k, anc j i → anc k i → j ≠ k → Free alt j k)
    (ab : a ≠ b) (ax : alt a x) (bx : alt b x) :
    ∀ t, anc a t → anc b t → t = term := by
  intro t h g
  apply Classical.byContradiction
  intro ne
  exact ok t ne a b h g ab x ax bx

/-- Edge labels of outgoing dependencies at distinct colors are distinct. -/
theorem labels (old : C → V → Prop)
    (orig : ∀ a b, a ≠ b → Free old a b)
    (a b : C) (x y : V) (diff : a ≠ b) (ax : old a x) (byy : old b y) :
    x ≠ y := by
  intro h
  subst y
  exact orig a b diff x ax byy

/-- A shared input cannot be an arc label later on either branch. -/
theorem avoidInput (old alt : C → V → Prop) (time : C → Nat)
    (order : ∀ a b x, alt a x → old b x → time b < time a)
    (a b : C) (x : V) (ax : alt a x) (later : time a ≤ time b) :
    ¬ old b x := fun h => Nat.not_lt_of_ge later (order a b x ax h)

theorem global (base activeSaving paid rem degree : Nat)
    (fees : paid + activeSaving ≤ base + rem)
    (inc : 2*rem ≤ degree) :
    2*paid + 2*activeSaving ≤ 2*base + degree := by omega

theorem four (t m p n cover b active degree : Nat)
    (pack : 3*t + m + p ≤ n)
    (allBases : cover ≤ 3*t + 3*m)
    (second : cover ≤ 9*t + m + b)
    (color : 2*b+6*active ≤ 8*p+degree) :
    4*cover+6*active ≤ 8*n+degree := by omega

theorem cutBound (packing paid p active unselected innerPack innerPay slack loss : Nat)
    (pack : packing = p+innerPack+loss)
    (sig : 2*innerPack=innerPay+slack)
    (fees : paid+2*active ≤ 3*p+unselected+innerPay)
    (fail : 2*packing < paid) :
    2*active+slack+2*loss+1 ≤ p+unselected := by omega

#print axioms switchTogether
#print axioms onlyMeetAtTerminal
#print axioms labels
#print axioms avoidInput
#print axioms global
#print axioms four
#print axioms cutBound
end Fork
