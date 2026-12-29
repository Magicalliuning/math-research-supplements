import Mathlib

/-!
# What two actual window summaries fail to distinguish
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

Definitions of event, surprise and charge from OpenAI, Apache-2.0,
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean
Extracted just these definitions and their variable binders. The diagnostic
below concerns two finite records. It does not apply a number-field theorem.
-/

noncomputable section
namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
variable {Ω O : Type*} {Y : O → Type*} [Fintype Ω] [LinearOrder O]

open Classical in
def event (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then p x else 0

def surprise (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) (x : Ω) : ℝ :=
  Real.log (event p fun z => ∀ j < o, y z j = y x j) -
  Real.log (event p fun z => ∀ j ≤ o, y z j = y x j)

/-- Entropy of output `o` conditioned on the preceding outputs. -/
def charge (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) : ℝ :=
  ∑ x, p x * surprise p y o x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
end

namespace Sum301.Probe
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Two sample cuts, labelled false for 548 and true for 606.
These input rows are separately reproduced by the table checker. -/
def row (b : Bool) : ℕ × ℕ × ℕ × ℕ × Bool :=
  if b then (407514,1891,347,53,true) else (407514,1691,315,53,false)

def summary (b : Bool) : ℕ × ℕ × ℕ × ℕ :=
  let (head,len,lag,mex,_) := row b
  (head,len%2,lag%2,mex)

def used407 (b : Bool) := (row b).2.2.2.2

/-- Among the legal cuts 40, 407, 4075, 40751, the first is used
and the last two are unused at both records. -/
def chosen (b : Bool) := if used407 b then 4075 else 407

theorem collision : summary false = summary true ∧ chosen false ≠ chosen true := by decide

theorem no_decoder : ¬ ∃ f : ℕ × ℕ × ℕ × ℕ → ℕ, ∀ b, f (summary b) = chosen b := by
  rintro ⟨f,h⟩
  exact collision.2 ((h false).symm.trans ((congrArg f collision.1).trans (h true)))

theorem repaired : ∃ f : (ℕ × ℕ × ℕ × ℕ) × Bool → ℕ,
    ∀ b, f (summary b, used407 b) = chosen b :=
  ⟨fun x => if x.2 then 4075 else 407,fun _ => rfl⟩

/-- Complementing the reported bit preserves every equality partition
and therefore its charge, while the old decision rule gives the opposite
choice on both rows. -/
theorem charge_flip (p : Bool → ℝ) (i : Fin 1) :
    Protocol.charge (Y:=fun _ : Fin 1 => Bool) p (fun b _ => used407 b) i =
    Protocol.charge (Y:=fun _ : Fin 1 => Bool) p (fun b _ => !(used407 b)) i ∧
    ∀ b, (if !(used407 b) then 4075 else 407) ≠ chosen b := by
  constructor
  · have flip (x y : Bool) : ((!x) = (!y)) ↔ x = y := by cases x <;> cases y <;> decide
    simp only [Protocol.charge,Protocol.surprise,flip]
  · intro b
    cases b <;> decide

end Sum301.Probe
#print axioms Sum301.Probe.collision
#print axioms Sum301.Probe.no_decoder
#print axioms Sum301.Probe.repaired
#print axioms Sum301.Probe.charge_flip
