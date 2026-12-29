import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Fin
/-!
A recovery test for integer packet data. Liuning Peng with OpenAI Codex.
Methodological reference: the injectivity check in the finite protocol
definition in OpenAI math, revision 0364b3e06d1c, group 387, SAC I.
No arithmetic cohomology or entropy inequality is used.
-/
namespace PacketRecovery
abbrev Bag := Multiset ℕ

def code (p : Bag × Bag) : Bag × Bag := (p.1,p.1+p.2)
def read (p : Bag × Bag) : Bag × Bag := (p.1,p.2-p.1)

theorem recovery : Function.LeftInverse read code := by
  rintro ⟨B,C⟩
  simp [code,read]

def profile (p : Bag) := (p.card,p.sum)

theorem lost : ¬ Function.Injective profile := by
  intro h
  have e : profile {0,2} = profile {1,1} := by decide
  have same := h e
  have : 0 ∈ ({1,1} : Bag) := by rw [← same]; simp
  simp at this

def stock : Bag := {0,0,0,1,1,1,2,3}
def part : Bag := {0,0,1,3}
def other : Bag := {0,1,1,2}

theorem local_global :
    part ≤ stock ∧ profile part = (4,4) ∧
    profile other = (4,4) ∧ part+other=stock ∧ ¬part+part ≤ stock := by
  decide

end PacketRecovery
