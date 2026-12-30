import Std
set_option autoImplicit false
namespace Peel

def removeSet {V : Type} (G : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  G a b ∧ ¬S a ∧ ¬S b

def keepOne {V : Type} (G : V → V → Prop) (u v : V) (a b : V) : Prop :=
  G a b ∧ (a = u → b = v) ∧ (b = u → a = v)

/-- Removing the ends of ux erases all prior deletions at u. -/
theorem prior {V : Type} (G H : V → V → Prop) (u x a b : V)
    (agrees : ∀ i j, i ≠ u → j ≠ u → (H i j ↔ G i j)) :
    removeSet H (fun t => t = u ∨ t = x) a b ↔
      removeSet G (fun t => t = u ∨ t = x) a b := by
  unfold removeSet
  by_cases ha : a = u
  · simp [ha]
  by_cases hb : b = u
  · simp [hb]
  rw [agrees a b ha hb]

/-- Link of the final deleted edge vw, using a common vertex set. -/
theorem lastLink {V : Type} (G : V → V → Prop) (u v w a b : V) :
    removeSet (keepOne G u v) (fun t => t = v ∨ t = w) a b ↔
      removeSet G (fun t => t = u ∨ t = v ∨ t = w) a b := by
  unfold removeSet keepOne
  grind

def covers {V : Type} (G : V → V → Prop) (C : V → Prop) : Prop :=
  ∀ i j, G i j → C i ∨ C j

/-- A cover in the graph missing u,v,w lifts by adding only u,w. -/
theorem liftCover {V : Type} (G : V → V → Prop) (C : V → Prop) (u v w : V)
    (symm : ∀ i j, G i j → G j i)
    (degree : ∀ z, G v z → z = u ∨ z = w)
    (h : covers (removeSet G (fun t => t = u ∨ t = v ∨ t = w)) C) :
    covers G (fun t => C t ∨ t = u ∨ t = w) := by
  intro a b ab
  have first : a = v → b = u ∨ b = w := fun e => degree b (e ▸ ab)
  have second : b = v → a = u ∨ a = w := fun e => degree a (e ▸ symm a b ab)
  have outside := h a b
  unfold removeSet at outside
  grind

theorem peelOrder (cover link : Nat) (lift : cover ≤ link+2) :
    (cover+1)/2 ≤ (link+1)/2+1 := by omega

theorem oddCritical (cover deleted : Nat)
    (loss : cover ≤ deleted+1) (bad : (deleted+1)/2 < (cover+1)/2) :
    cover % 2 = 1 ∧ cover = deleted+1 := by omega

/-- deficit reverses under complement, with ceilings. -/
theorem rainbowBudget (col kept defect r b vc : Nat)
    (subset : kept ≤ col)
    (best : defect + (vc+1)/2 = kept)
    (rainbow : col ≤ r+defect)
    (payment : b+kept ≤ col+vc) : b+(col-kept) ≤ 2*r := by omega

#print axioms prior
#print axioms lastLink
#print axioms liftCover
#print axioms peelOrder
#print axioms oddCritical
#print axioms rainbowBudget
end Peel
