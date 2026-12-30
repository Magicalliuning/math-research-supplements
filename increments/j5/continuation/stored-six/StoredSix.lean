import PrefixesSixK1Entries
import PrefixesSixK2Entries
import PrefixesSixK3Entries
import PrefixesSixK4Entries
import PrefixesSixK5Entries
import PrefixesSixK6Entries

/-! Exact checks on the six stored projection tables. Sections 0 through
3 coincide. Section 4 distinguishes all ranks at one explicit coefficient.
This file does not assume soundness of any geometric covering. -/
noncomputable section
namespace Qutrit.StoredSix
open Qutrit.BernsteinCore
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

abbrev First := Entries × Entries × Entries × Entries
def shared : First := (PrefixesSixK1.entries_s0,PrefixesSixK1.entries_s1,
  PrefixesSixK1.entries_s2,PrefixesSixK1.entries_s3)

def first (k : Fin 6) : First :=
  match k.val with
  | 0 => (PrefixesSixK1.entries_s0,PrefixesSixK1.entries_s1,
      PrefixesSixK1.entries_s2,PrefixesSixK1.entries_s3)
  | 1 => (PrefixesSixK2.entries_s0,PrefixesSixK2.entries_s1,
      PrefixesSixK2.entries_s2,PrefixesSixK2.entries_s3)
  | 2 => (PrefixesSixK3.entries_s0,PrefixesSixK3.entries_s1,
      PrefixesSixK3.entries_s2,PrefixesSixK3.entries_s3)
  | 3 => (PrefixesSixK4.entries_s0,PrefixesSixK4.entries_s1,
      PrefixesSixK4.entries_s2,PrefixesSixK4.entries_s3)
  | 4 => (PrefixesSixK5.entries_s0,PrefixesSixK5.entries_s1,
      PrefixesSixK5.entries_s2,PrefixesSixK5.entries_s3)
  | _ => (PrefixesSixK6.entries_s0,PrefixesSixK6.entries_s1,
      PrefixesSixK6.entries_s2,PrefixesSixK6.entries_s3)

def last (k : Fin 6) : Entries :=
  match k.val with
  | 0 => PrefixesSixK1.entries_s4
  | 1 => PrefixesSixK2.entries_s4
  | 2 => PrefixesSixK3.entries_s4
  | 3 => PrefixesSixK4.entries_s4
  | 4 => PrefixesSixK5.entries_s4
  | _ => PrefixesSixK6.entries_s4

def key (es : Entries) : Option (Nat × S) := do
  let e ← es[0]?
  let x ← e[0]?
  let y ← x.2[0]?
  y.2[6]?

def shape (len dx dy : Nat) (es : Entries) : Bool :=
  Nat.beq es.length len && es.all fun e => e.all fun p =>
    Nat.ble p.1 dx && p.2.all fun q =>
      Nat.ble q.1 dy && q.2.all fun c => Nat.blt c.1 74

def Shaped (len dx dy : Nat) (es : Entries) : Prop :=
  es.length = len ∧ ∀ e ∈ es, ∀ p ∈ e, p.1 ≤ dx ∧
    ∀ q ∈ p.2, q.1 ≤ dy ∧ ∀ c ∈ q.2, c.1 < 74

theorem shape_sound {len dx dy : Nat} {es : Entries} (h : shape len dx dy es = true) :
    Shaped len dx dy es := by
  simp only [shape, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at h
  exact h

theorem first_shared (k : Fin 6) : first k = shared := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Eq.refl _

theorem key_rank (k : Fin 6) :
    key (last k) = some (27, S.m (18720 * (k.val + 1))) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Eq.refl _

theorem rank_unique (i j : Fin 6) (h : last i = last j) : i = j := by
  have he := congrArg key h
  rw [key_rank,key_rank] at he
  have h' := S.m.inj (congrArg Prod.snd (Option.some.inj he))
  omega

theorem last_shape (k : Fin 6) : shape 105 8 8 (last k) = true := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Eq.refl _

theorem all_shapes (k : Fin 6) :
    Shaped 48 2 2 (first k).1 ∧ Shaped 66 4 4 (first k).2.1 ∧
    Shaped 56 4 5 (first k).2.2.1 ∧ Shaped 56 5 4 (first k).2.2.2 ∧
    Shaped 105 8 8 (last k) := by
  rw [first_shared]
  exact ⟨shape_sound (Eq.refl _),shape_sound (Eq.refl _),shape_sound (Eq.refl _),
    shape_sound (Eq.refl _),shape_sound (last_shape k)⟩

#print axioms first_shared
#print axioms key_rank
#print axioms rank_unique
#print axioms all_shapes
end Qutrit.StoredSix
