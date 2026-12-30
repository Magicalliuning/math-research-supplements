import Std
set_option autoImplicit false
namespace Gates

-- a,b,x,c,d,p,y,z use 0,...,7 respectively.  The four triangles in (2).
def tri (a b c : Nat) : List (Nat × Nat) :=
  [(min a b, max a b),(min b c, max b c),(min c a, max c a)]
def old := tri 0 1 2 ++ tri 0 3 6 ++ tri 2 4 7
def incoming := tri 0 1 3 ++ tri 2 1 4 ++ tri 0 6 5 ++ tri 2 7 5
def outside : List (Nat × Nat) := [(1,3),(1,4),(0,5),(2,5),(5,6),(5,7)]

theorem four_for_three :
    old.Nodup ∧ incoming.Nodup ∧ incoming.length = 12 ∧
    incoming.all (fun e => old.contains e || outside.contains e) = true := by decide

/-- For the third owner, a new page uses one base and a tip.
    A remote page could intersect (x,z,p) only in the following way.
    The base vertex t cannot be x or p, and when t=z a tip x or p is forbidden. -/
theorem remote {V : Type} [DecidableEq V] (b t r x z p : V)
    (hb : b ≠ x ∧ b ≠ z ∧ b ≠ p)
    (ht : t ≠ x ∧ t ≠ p)
    (tip : t = z → r ≠ x ∧ r ≠ p) (hr : t ≠ r) :
    ¬ ((b = x ∨ b = z ∨ b = p) ∧ (r = x ∨ r = z ∨ r = p)) ∧
    ¬ ((t = x ∨ t = z ∨ t = p) ∧ (r = x ∨ r = z ∨ r = p)) := by
  grind

/-- Each gate is marked by a two-contact or a three-contact request.
    Two two-contact marks on opposite gates are forbidden. -/
def buy (same other two : Bool) : Bool := same && (!other || two)

theorem pair_pay (other altTwo : Bool) (forbid : altTwo = false) :
    buy true other true = true ∧ ¬(other = true ∧ altTwo = true) := by
  simp [buy, forbid]

-- The two implications on the third owner's base cannot hold at once.
theorem triple_pay (oppU oppV baseB baseC : Bool)
    (left : oppU = true → baseB = true)
    (right : oppV = true → baseC = true)
    (base : ¬ (baseB = true ∧ baseC = true)) :
    buy true oppU false = true ∨ buy true oppV false = true := by
  cases oppU <;> cases oppV <;> simp_all [buy]

/-- The two assigned sides for a matching pair. Each of the possible
    opposite-side burdens comes from a skipped neighbour. -/
theorem pair_reserve (altA altB : Bool)
    (independent : ¬ (altA = true ∧ altB = true)) :
    ∃ a b : Bool, (altA = true → a = false) ∧
      (altB = true → b = false) ∧ (a = true ∨ b = true) := by
  exact ⟨!altA,!altB,by cases altA <;> cases altB <;> simp_all⟩

theorem invoice (k q h s d l w t chosen : Nat)
    (total : k = q+h+s+d) (matching : 2*l ≤ d)
    (saved : t = max (d-l) w)
    (first : chosen ≤ 3*q+(h+s+d)+s+l)
    (second : chosen+w ≤ 3*q+(h+s+d)+s+d) :
    chosen+h+t ≤ 2*k+q ∧ d ≤ 2*t := by omega

theorem threshold (k q h s d t r : Nat)
    (total : k = q+h+s+d) (degree : d ≤ 2*t)
    (size : s ≤ r*t*(t+1)) (qpos : 1 ≤ q)
    (large : 2*(q-1) + r*(q-1)*q < k-q) :
    q ≤ h+t := by
  apply Classical.byContradiction
  intro bad
  have ht : t ≤ q-1 := by omega
  have hs : s ≤ r*(q-1)*q :=
    Nat.le_trans size (Nat.mul_le_mul (Nat.mul_le_mul_left r ht) (by omega))
  omega

#print axioms four_for_three
#print axioms remote
#print axioms pair_pay
#print axioms triple_pay
#print axioms pair_reserve
#print axioms invoice
#print axioms threshold
end Gates
