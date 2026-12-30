import StoredSix

/-! Exact dependency pattern for the final section. Four consecutive
ranks have identical sparse support. At every coefficient the third
forward difference vanishes, and all changes are confined to multiplier
indices 18 through 27. These are statements about the *stored* tables. -/
noncomputable section
namespace Qutrit.RankDifferences
open Qutrit.BernsteinCore Qutrit.StoredSix
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

abbrev Rel (α : Type) := α → α → α → α → Bool

def joint {α : Type} (f : Rel α) : Rel (List α)
  | [], [], [], [] => true
  | a::as,b::bs,c::cs,d::ds => f a b c d && joint f as bs cs ds
  | _,_,_,_ => false

def lockstep {α : Type} (f : Rel α) : Rel (Nat × α) :=
  fun a b c d => Nat.beq a.1 b.1 && Nat.beq a.1 c.1 && Nat.beq a.1 d.1 &&
    f a.2 b.2 c.2 d.2

def coeff : Rel (Nat × S) := fun a b c d =>
  lockstep (fun x y z w => (w.toInt + 3*y.toInt == x.toInt + 3*z.toInt)) a b c d &&
    ((Nat.ble 18 a.1 && Nat.blt a.1 28) ||
      (a.2.toInt == b.2.toInt && a.2.toInt == c.2.toInt && a.2.toInt == d.2.toInt))

abbrev Cs := List (Nat × S)
abbrev Ys := List (Nat × Cs)
abbrev Row := List (Nat × Ys)

def ycheck : Rel (Nat × Cs) := lockstep (joint coeff)
def xcheck : Rel (Nat × Ys) := lockstep (joint ycheck)
def rowcheck : Rel Row := joint xcheck
def check : Rel Entries := joint rowcheck

theorem joint_nil {α : Type} {f : Rel α} {b c d : List α}
    (h : joint f [] b c d = true) : b = [] ∧ c = [] ∧ d = [] := by
  cases b <;> cases c <;> cases d <;> simp [joint] at h ⊢

theorem joint_cons {α : Type} {f : Rel α} {x : α} {a b c d : List α}
    (h : joint f (x::a) b c d = true) :
    ∃ y z w b' c' d', b = y::b' ∧ c = z::c' ∧ d = w::d' ∧
      f x y z w = true ∧ joint f a b' c' d' = true := by
  cases b with
  | nil => simp [joint] at h
  | cons y b =>
    cases c with
    | nil => simp [joint] at h
    | cons z c =>
      cases d with
      | nil => simp [joint] at h
      | cons w d =>
        simp only [joint,Bool.and_eq_true] at h
        exact ⟨y,z,w,b,c,d,rfl,rfl,rfl,h⟩

theorem step_info {α : Type} {f : Rel α} {a b c d : Nat × α}
    (h : lockstep f a b c d = true) :
    a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = d.1 ∧ f a.2 b.2 c.2 d.2 = true := by
  simp only [lockstep,Bool.and_eq_true,Nat.beq_eq,and_assoc] at h
  exact h

theorem coeff_info {a b c d : Nat × S} (h : coeff a b c d = true) :
    a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = d.1 ∧
    d.2.toInt + 3*b.2.toInt = a.2.toInt + 3*c.2.toInt ∧
    ((18 ≤ a.1 ∧ a.1 < 28) ∨
     (a.2.toInt = b.2.toInt ∧ a.2.toInt = c.2.toInt ∧ a.2.toInt = d.2.toInt)) := by
  unfold coeff at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hx,hy⟩ := h
  obtain ⟨h₁,h₂,h₃,he⟩ := step_info hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    beq_iff_eq,and_assoc] at hy
  exact ⟨h₁,h₂,h₃,beq_iff_eq.mp he,hy⟩

theorem ranks1234 : check (last 0) (last 1) (last 2) (last 3) = true := Eq.refl _
theorem ranks2345 : check (last 1) (last 2) (last 3) (last 4) = true := Eq.refl _
theorem ranks3456 : check (last 2) (last 3) (last 4) (last 5) = true := Eq.refl _

#print axioms joint_cons
#print axioms coeff_info
#print axioms ranks1234
#print axioms ranks2345
#print axioms ranks3456
end Qutrit.RankDifferences
