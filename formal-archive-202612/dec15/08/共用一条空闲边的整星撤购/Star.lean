import Std
set_option autoImplicit false
namespace Star

/-- Three partners with different outer endpoints suffice to avoid two of them. -/
theorem avoid {V : Type} (a b c r l : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ x, (x=a ∨ x=b ∨ x=c) ∧ x ≠ r ∧ x ≠ l := by
  by_cases ar : a = r
  · by_cases bl : b = l
    · exact ⟨c, .inr (.inr rfl), fun h => ac (ar.trans h.symm), fun h => bc (bl.trans h.symm)⟩
    · exact ⟨b, .inr (.inl rfl), fun h => ab (ar.trans h.symm), bl⟩
  · by_cases al : a = l
    · by_cases br : b = r
      · exact ⟨c, .inr (.inr rfl), fun h => bc (br.trans h.symm), fun h => ac (al.trans h.symm)⟩
      · exact ⟨b, .inr (.inl rfl), br, fun h => ab (al.trans h.symm)⟩
    · exact ⟨a, .inl rfl, ar, al⟩

/-- Both ends of the base of the extra source are possible. -/
theorem contact {V : Type} (d r a l : V) (da : d ≠ a) (dl : d ≠ l)
    (meet : d = a ∨ d = l ∨ r = a ∨ r = l) : r = a ∨ r = l :=
  (meet.resolve_left da).resolve_left dl

theorem otherEndExample :
    ∃ d r a l : Nat, d ≠ a ∧ d ≠ l ∧ (r = a ∨ r = l) ∧ r ≠ l :=
  ⟨0,1,1,2,by decide⟩

/-- When a second stranded spoke is present, its base cannot be withdrawn. -/
theorem pairUnique {V : Type} (a l r s : V) (E : V → Prop)
    (ea : E a) (nr : ¬E r) (ns : ¬E s)
    (hr : r = a ∨ r = l) (hs : s = a ∨ s = l) : r = s := by
  have rl := hr.resolve_left (fun h => nr (h.symm ▸ ea))
  have sl := hs.resolve_left (fun h => ns (h.symm ▸ ea))
  exact rl.trans sl.symm

/-- The endpoint at the other side of a reverse contact is forced. -/
theorem reverse {V : Type} (d x a r : V) (used : V → Prop)
    (free : ¬used a) (busy : used r) (ports : d = x ∨ a = r) : d = x :=
  ports.resolve_right (fun h => free (h.symm ▸ busy))

/-- The same unordered label cannot be the image of two different deficits
    at a fixed noncentral vertex of label-degree at most two. -/
theorem injectAt {V : Type} (p q r a b : V) (pq : p ≠ q) (pr : p ≠ r)
    (hp : p=a ∨ p=b) (hq : q=a ∨ q=b) (hr : r=a ∨ r=b) : q=r := by
  rcases hp with h|h
  · exact (hq.resolve_left (fun u => pq (h.trans u.symm))).trans
      (hr.resolve_left (fun v => pr (h.trans v.symm))).symm
  · exact (hq.resolve_right (fun u => pq (h.trans u.symm))).trans
      (hr.resolve_right (fun v => pr (h.trans v.symm))).symm

theorem centerBudget (C N R old extra : Nat)
    (noncentral : 2*old+R ≤ 2*N)
    (ports : extra ≤ 2*C) (labels : extra ≤ R+1) :
    old+extra ≤ N+C := by omega

theorem centerOddBoundary :
    ∃ C N R old extra : Nat, 2*old+R ≤ 2*N ∧ extra ≤ 2*C ∧
      extra ≤ R+1 ∧ R+1 = 2*C ∧ old+extra = N+C :=
  ⟨1,1,1,0,2,by decide⟩

theorem reimburse (n L I single surplus pairs : Nat)
    (balance : 2*L+surplus = I+single)
    (degrees : I ≤ 2*n) (assign : single ≤ surplus+2*pairs) :
    L ≤ n+pairs := by omega

theorem starCost (p b h s m pairs cost : Nat)
    (size : p=b+h+s)
    (costBound : cost+m ≤ p+2*b+1+s+pairs) :
    cost+h+m ≤ 2*p+b+1+pairs := by omega

theorem obstruction (p b h m pairs cost innerPack innerCost slack gain
    surcharge pack cover : Nat)
    (bound : cost+h+m ≤ 2*p+b+1+pairs)
    (inner : innerCost+slack = 2*innerPack)
    (glue : pack = p+innerPack+gain)
    (pay : cover ≤ cost+innerCost+surcharge)
    (bad : 2*pack < cover) :
    h+m+slack+2*gain ≤ b+pairs+surcharge := by omega

/-- Regression on the two supplied witnesses. Vertices 0,1,2,3 are z,w,d,r,
    4 through 9 are leaves, 10 through 15 form K3,3. -/
def lower (second : Bool) (x y : Nat) : Bool :=
  (x == 0 && 1 ≤ y && y ≤ 15) ||
  (x == 1 && 4 ≤ y && y ≤ 9) ||
  (4 ≤ x && x ≤ 9 && y == x+6) ||
  (10 ≤ x && x ≤ 12 && 13 ≤ y && y ≤ 15) ||
  (x == 2 && y == 3) ||
  (if second then x == 1 && (y == 2 || y == 3)
   else (y == 16 && (x == 0 || x == 2)) ||
        (y == 17 && (x == 0 || x == 3)) ||
        (y == 18 && (x == 2 || x == 3)))

def chosen (second : Bool) (x y : Nat) : Bool :=
  (x == 0 && 4 ≤ y && y ≤ 9) || (x == 2 && y == 3) ||
  (!second && x == 0 && (y == 2 || y == 3))

def witnessTest (second : Bool) : Bool × Bool :=
  let vs := List.range 19
  let adj := lower second
  let sel := chosen second
  let inClique := vs.any fun x => 1 < x && adj 0 x && adj 1 x &&
      vs.any fun y => x < y && adj 0 y && adj 1 y && adj x y
  let inTriangle := vs.any fun x => 0 < x && sel 0 x &&
      vs.any fun y => x < y && sel 0 y && sel x y
  (inClique, inTriangle)

set_option maxRecDepth 4000 in
theorem firstWitness : witnessTest false = (false,true) := by decide
set_option maxRecDepth 4000 in
theorem secondWitness : witnessTest true = (true,false) := by decide

#print axioms firstWitness
#print axioms secondWitness
#print axioms avoid
#print axioms contact
#print axioms otherEndExample
#print axioms pairUnique
#print axioms reverse
#print axioms injectAt
#print axioms centerBudget
#print axioms centerOddBoundary
#print axioms reimburse
#print axioms starCost
#print axioms obstruction
end Star
