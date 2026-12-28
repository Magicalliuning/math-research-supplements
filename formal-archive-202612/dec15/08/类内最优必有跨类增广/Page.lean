import Std

namespace Page
universe u v
variable {V : Type u} {E : Type v}

def Available (hits : E → V → Prop) (A : E → Prop) (y : V) : Prop :=
  ∀ e, A e → ¬ hits e y

def CanUse (hits : E → V → Prop) (ni nb : V → Prop)
    (X L : E → Prop) (f : E) (y : V) : Prop :=
  ni y ∧ nb y ∧ Available hits X y ∧ Available hits (fun e => L e ∧ e ≠ f) y

theorem ready {hits : E → V → Prop} {ni nb : V → Prop} {X L : E → Prop}
    {f : E} {y : V}
    (i : ni y) (b : nb y) (free : Available hits X y)
    (owner : L f) (touch : hits f y)
    (matching : ∀ e g z, L e → L g → hits e z → hits g z → e = g) :
    CanUse hits ni nb X L f y := by
  refine ⟨i, b, free, ?_⟩
  intro e h hhit
  exact h.2 (matching e f y h.1 owner hhit touch)

theorem fromRequest {hits : E → V → Prop} {ni nb : V → Prop}
    {X L T : E → Prop} {f : E} {y : V}
    (targetRows : ∀ e z, T e → hits e z → ni z)
    (otherRows : ∀ e z, L e → hits e z → nb z)
    (both : T f ∧ L f) (touch : hits f y)
    (free : Available hits X y)
    (matching : ∀ e g z, L e → L g → hits e z → hits g z → e = g) :
    CanUse hits ni nb X L f y :=
  ready (targetRows f y both.1 touch) (otherRows f y both.2 touch)
    free both.2 touch matching

-- One edge on two points, both present only in the second neighborhood.
theorem privateTip :
    let hits : Unit → Bool → Prop := fun _ _ => True
    let X : Unit → Prop := fun _ => False
    let L : Unit → Prop := fun _ => True
    let ni : Bool → Prop := fun _ => False
    let nb : Bool → Prop := fun _ => True
    L () ∧ hits () true ∧ nb true ∧ Available hits X true ∧
      ¬ CanUse hits ni nb X L () true := by
  exact ⟨True.intro, True.intro, True.intro,
    fun _ h => False.elim h, fun h => h.1⟩

def Omits (A B : E → Prop) : Prop := ∀ e, A e → ¬ B e

theorem stillLocked {X L : E → Prop} {e f : E} {full : (E → Prop) → Prop}
    (lock : ∀ B, full B → Omits B X → B e)
    (owner : L e) (ne : e ≠ f) :
    ¬ ∃ B, full B ∧ Omits B (fun a => X a ∨ (L a ∧ a ≠ f)) := by
  rintro ⟨B, h, avoid⟩
  have bx : Omits B X := fun a ha hx => avoid a ha (.inl hx)
  exact avoid e (lock B h bx) (.inr ⟨owner, ne⟩)

theorem charge {p m n d ci cb nu tau rn rt : Nat}
    (size : p + d + 1 = m + n)
    (pack : p + 1 + rn ≤ nu)
    (cover : tau ≤ p + 1 + ci + cb + rt)
    (outside : rt ≤ 2 * rn)
    (fail : 2 * nu < tau)
    (saveI : ci + 1 ≤ m) (saveB : cb + 1 ≤ n) :
    3 ≤ d ∧ (d = 3 → ci + 1 = m ∧ cb + 1 = n ∧ rt = 2 * rn ∧ p + 1 + rn = nu) := by
  omega

#print axioms ready
#print axioms fromRequest
#print axioms privateTip
#print axioms stillLocked
#print axioms charge
end Page
