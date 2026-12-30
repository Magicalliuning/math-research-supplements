import Std
set_option autoImplicit false
namespace Books

/-- For two disjoint spokes the only possibly missing cross edge
    is between tips. If it is missing the complementary pair is a spine. -/
def Opp {V : Type} (E B : V → V → Prop) (a b c d : V) : Prop :=
  (E a c ∨ B b d) ∧ (E a d ∨ B b c) ∧
  (E b c ∨ B a d) ∧ (E b d ∨ B a c) ∧ (E a d ∨ E b c)

theorem forceCorner {V : Type} (E B : V → V → Prop) (a b c x y : V)
    (by0 : ¬ E b y) (xc0 : ¬ E x c)
    (ay : ¬ B a y) (ax : ¬ B x a) :
    ¬ Opp E B b x c y ∧ ¬ Opp E B a x c y ∧ ¬ Opp E B b x a y := by
  unfold Opp
  grind

def win (x y z : Nat) : Nat := if x < y ∧ x < z then 1 else 0

theorem simultaneous (x y z : Nat) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    win x y z + win y x z + win z x y = 1 := by
  unfold win
  split <;> split <;> split <;> omega

def tri (a b c : Nat) : List (Nat × Nat) :=
  [(min a b, max a b),(min b c, max b c),(min c a, max c a)]
-- a,A,b,c,d,e,x,y in that order
def base := tri 0 2 3 ++ tri 1 4 5 ++ tri 0 1 6
def nextFour := tri 0 2 6 ++ tri 0 3 7 ++ tri 1 4 6 ++ tri 1 5 7
def aux : List (Nat × Nat) := [(2,6),(3,7),(4,6),(5,7),(0,7),(1,7)]

theorem bothEnds :
    base.Nodup ∧ nextFour.Nodup ∧ nextFour.length = 12 ∧
    nextFour.all (fun e => base.contains e || aux.contains e) = true := by decide

/-- A two-tip book with base bB. x is one tip. Its other tip z is not
    y. Disjointness of the eight core names is used only as needed.
    No assumption z ≠ d or z ≠ e. -/
def spoke {V : Type} (b B z u v : V) : Prop :=
  ((u = b ∨ u = B) ∧ v = z) ∨ ((v = b ∨ v = B) ∧ u = z)

theorem remoteSpoke {V : Type} (b B x z d e y : V)
    (bx : x ≠ b) (Bx : x ≠ B) (xz : x ≠ z)
    (by0 : y ≠ b) (By : y ≠ B) (yz : y ≠ z) :
    ¬spoke b B z d x ∧ ¬spoke b B z e y := by
  unfold spoke
  grind

def hit (a b c : Bool) : Nat :=
  (if a || b then 1 else 0) + (if !a || c then 1 else 0) +
  (if !b || !c then 1 else 0)
theorem anySigns (a b c : Bool) : 2 ≤ hit a b c := by
  cases a <;> cases b <;> cases c <;> decide

def same (x y : Bool) : Nat := if x = y then 1 else 0
def mono (x y z : Bool) : Nat := if x = y ∧ y = z then 1 else 0
theorem bicolour (x y z : Bool) :
    same x y + same x z + same y z = 1 + 2 * mono x y z := by
  cases x <;> cases y <;> cases z <;> decide

theorem budget (k n b t r cost : Nat)
    (parts : k = n+t+r) (books : b ≤ n)
    (allBooks : cost ≤ n+b+t+3*r)
    (colour : 4*cost + t ≤ 4*(n+3*r+2*t) + 2*b) :
    cost + (n-b) + max t ((2*b+t+3)/4) ≤ 2*k+r := by omega

#print axioms forceCorner
#print axioms simultaneous
#print axioms bothEnds
#print axioms remoteSpoke
#print axioms anySigns
#print axioms bicolour
#print axioms budget
end Books
