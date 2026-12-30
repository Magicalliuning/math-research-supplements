import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Restrictions of the pair tables which make a zero-parity class homogeneous
include a vertex potential and one common bit. A spanning forest can always
carry arbitrary labels of that form. One additional same-parity chord is free. -/
namespace Erdos564SwitchGraph
abbrev Bit := ZMod 2
private theorem cancelTwice (x : Bit) : x + x = 0 := by
  rw [← two_mul]; change (0 : Bit) * x = 0; rw [zero_mul]

/-- The two directions are a parent edge. Equal parent and child denotes a root. -/
def potential {V : Type*} (parent : V → V) (label : V → V → Bit) : Nat → V → Bit
  | 0, _ => 0
  | k+1, v => label v (parent v) + potential parent label k (parent v)

theorem fit_parent {V : Type*} (parent : V → V) (depth : V → Nat) (label : V → V → Bit)
    (decreases : ∀ v, parent v ≠ v → depth v = depth (parent v) + 1) :
    ∃ u : V → Bit, ∀ v, parent v ≠ v → u v + u (parent v) = label v (parent v) := by
  refine ⟨fun v => potential parent label (depth v) v, ?_⟩
  intro v hv
  change potential parent label (depth v) v + potential parent label (depth (parent v)) (parent v) = _
  rw [decreases v hv, potential]
  rw [add_assoc, cancelTwice, add_zero]

/-- An odd fundamental cycle: its endpoints have equal levels modulo two.
The conclusion realizes every input forest-edge label and the extra chord. -/
theorem fit_forest_and_odd_chord {V : Type*} (parent : V → V) (depth : V → Nat)
    (label : V → V → Bit) (decreases : ∀ v, parent v ≠ v → depth v = depth (parent v) + 1)
    (a b : V) (same : (depth a : Bit) = (depth b : Bit)) :
    ∃ (u : V → Bit) (s : Bit),
      (∀ v, parent v ≠ v → u v + u (parent v) + s = label v (parent v)) ∧
      u a + u b + s = label a b := by
  obtain ⟨w, hw⟩ := fit_parent parent depth label decreases
  let s := label a b + w a + w b
  refine ⟨fun v => w v + (depth v : Bit) * s, s, ?_, ?_⟩
  · intro v hv
    have hn : (depth v : Bit) = (depth (parent v) : Bit) + 1 := by
      exact_mod_cast (congrArg (fun k : ℕ => (k : Bit)) (decreases v hv))
    change (w v + (depth v : Bit) * s) + (w (parent v) + (depth (parent v) : Bit) * s) + s = _
    rw [hn, ← hw v hv]
    calc
      _ = (w v + w (parent v)) + ((depth (parent v) : Bit) * s + (depth (parent v) : Bit) * s) + (s+s) := by ring
      _ = _ := by rw [cancelTwice, cancelTwice, add_zero, add_zero]
  · change (w a + (depth a : Bit) * s) + (w b + (depth b : Bit) * s) + s = _
    rw [same]
    calc
      _ = label a b + ((depth b : Bit)*s + (depth b : Bit)*s) + (w a+w a) + (w b+w b) := by dsimp [s]; ring
      _ = _ := by rw [cancelTwice, cancelTwice, cancelTwice, add_zero, add_zero, add_zero]

end Erdos564SwitchGraph
