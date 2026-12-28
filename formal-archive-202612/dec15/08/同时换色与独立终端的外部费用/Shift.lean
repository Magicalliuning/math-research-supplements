import Std
namespace Shift
universe u v
variable {E : Type u} {I : Type v}

inductive Reaches (dep : E → E → Prop) (start : E → Prop) : E → Prop
| base (e : E) (h : start e) : Reaches dep start e
| step (e f : E) (h : Reaches dep start e) (edge : dep e f) : Reaches dep start f

def Evacuates (dep : E → E → Prop) (start : E → Prop) (toColor : E → I)
    (touch : E → E → Prop) (i : I) : Prop :=
  (∀ e, Reaches dep start e → toColor e ≠ i) ∧
  (∀ e f, Reaches dep start e → Reaches dep start f →
    touch e f → toColor e ≠ toColor f)

theorem closedFirst {dep : E → E → Prop} {start : E → Prop}
    (init : ∀ e, start e → ∀ f, ¬ dep e f) :
    ∀ e, Reaches dep start e → start e := by
  intro e reach
  induction reach with
  | base _ h => exact h
  | step x f _ edge ih => exact False.elim (init x ih f edge)

theorem batch {dep touch : E → E → Prop} {initial : E → Prop}
    {old new : E → I} (i : I)
    (init : ∀ e, initial e → ∀ f, ¬ dep e f)
    (change : ∀ e, initial e → new e ≠ old e)
    (legal : ∀ e f, touch e f → old e ≠ old f) :
    Evacuates dep (fun e => initial e ∧ old e = i) new touch i := by
  have sub : ∀ e, Reaches dep (fun e => initial e ∧ old e = i) e →
      initial e ∧ old e = i :=
    closedFirst (fun e h => init e h.1)
  constructor
  · intro e he h
    exact change e (sub e he).1 (h.trans (sub e he).2.symm)
  · intro e f he hf adj
    exact False.elim (legal e f adj ((sub e he).2.trans (sub f hf).2.symm))

-- The four-vertex path has three edges labeled 0,1,2.
def oldColor (e : Nat) := e + 1
def newColor (e : Nat) := if e = 2 then 1 else e + 2
def adj (e f : Nat) := e < 3 ∧ f < 3 ∧ (e+1 = f ∨ f+1 = e)
def later (e f : Nat) := adj e f ∧ newColor e = oldColor f
theorem delayedError :
    (∀ e, e < 3 → ∀ f, adj e f → oldColor f ≠ 4) ∧
    (∀ e f, later e f → e < f) ∧
    ¬ Evacuates later (fun e => e = 0) newColor adj 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he f h
    unfold oldColor
    unfold adj at h
    omega
  · intro e f h
    unfold later adj newColor oldColor at h
    split at h <;> omega
  · intro h
    have b : Reaches later (fun e => e = 0) 0 := .base 0 rfl
    have c : Reaches later (fun e => e = 0) 1 := .step 0 1 b (by unfold later adj newColor oldColor; decide)
    have d : Reaches later (fun e => e = 0) 2 := .step 1 2 c (by unfold later adj newColor oldColor; decide)
    exact h.1 2 d rfl

theorem fees {p moves r b c : Nat}
    (cap : moves ≤ p) (price : c ≤ r + 2*(p-moves))
    (first : b ≤ moves) (enough : r ≤ 2*b) : c ≤ 2*p := by omega
#print axioms closedFirst
#print axioms batch
#print axioms delayedError
#print axioms fees
end Shift
