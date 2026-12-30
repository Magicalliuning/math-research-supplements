import Current
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Protocol observations of two genuine seven-walker blocks
Liuning Peng (Magicalliuning) with OpenAI Codex, GPT-6.
Motivated by the SevenProbe invariance test.
The following Protocol definitions are by OpenAI, under Apache-2.0.
Source: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean
Adapted import/visibility header for Lean 4.33.1 and closed the noncomputable section.
No cohomology theorem or entropy inequality is assumed.
-/

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- A binary-input binary-output protocol achieving the indicated
prediction sets `B` with input assignments `A`. -/
def BitCode {S I O : Type*} [LT O] (A : I → Finset S) (B : O → Finset S) : Prop :=
  ∃ y : (I → Bool) → O → Bool, Function.Injective y ∧
    ∀ o s, s ∈ B o → ∀ x x',
      (∀ i, s ∈ A i → x i = x' i) →
      (∀ j, j < o → y x j = y x' j) →
      y x o = y x' o

def BitIneq {S : Type*} (w : Finset S → ℝ) : Prop :=
  ∀ ⦃I O : Type⦄ [Fintype I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S), BitCode A B →
      ∑ i, w (A i) ≤ ∑ o, w (B o)

namespace Protocol

def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, p a * (-Real.log (p a))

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

end Protocol

open Classical in
/-- General entropy inequality. Use input alphabets restricted to the
support of each independent input variable. -/
def EntropyIneq {S : Type*} (w : Finset S → ℝ) : Prop :=
  ∀ ⦃I O : Type⦄ [Fintype I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S)
    (X : I → Type) (Y : O → Type) [∀ i, Fintype (X i)]
    (p : ∀ i, X i → ℝ) (y : (∀ i, X i) → ∀ o, Y o),
    (∀ i x, 0 < p i x) → (∀ i, ∑ x, p i x = 1) →
    Function.Injective y →
    (∀ o s, s ∈ B o → ∀ x z, (∀ i, s ∈ A i → x i = z i) →
      (∀ j < o, y x j = y z j) → y x o = y z o) →
      ∑ i, w (A i) * Protocol.entropy (p i) ≤
        ∑ o, w (B o) * Protocol.charge (fun x => ∏ i, p i (x i)) y o

structure Compression : Prop where
  upgrade : ∀ {S : Type u} {w : Finset S → ℝ},
    BitIneq w → EntropyIneq w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

end

noncomputable section
namespace RotorTape
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

def start : Bool → ℕ
  | false => 13
  | true => 20

def outflow (x : Bool) := flux central (start x) (start x+7)
def winding (x : Bool) := turnsAt (start x) (start x+7) s

lemma complementary (x : Bool) : outflow x = 6 - winding x := by
  obtain ⟨_,a,b,c,d,_⟩ := collision
  cases x
  · change flux central 13 20 = 6 - turnsAt 13 20 s
    omega
  · change flux central 20 27 = 6 - turnsAt 20 27 s
    omega

/-- The first five entries include the duration and both initial and final
phases. The last entry either reports the net current or the turns. -/
def channel (f : Bool → ℤ) (x : Bool) (i : Fin 6) : ℤ :=
  let a := start x
  let b := a+7
  if i.val = 0 then (b:ℤ)-a
  else if i.val = 1 then phase a s
  else if i.val = 2 then phase a e
  else if i.val = 3 then phase b s
  else if i.val = 4 then phase b e
  else f x

theorem recover_flow : Function.Injective (channel outflow) := by
  intro x y h
  have e := congrFun h (5 : Fin 6)
  change outflow x = outflow y at e
  have f : outflow false = 3 := collision.2.2.2.1
  have g : outflow true = 4 := collision.2.2.2.2.1
  cases x <;> cases y <;> simp_all

theorem recover_turns : Function.Injective (channel winding) := by
  intro x y h
  have e := congrFun h (5 : Fin 6)
  change winding x = winding y at e
  have f : winding false = 3 := collision.2.1
  have g : winding true = 2 := collision.2.2.1
  cases x <;> cases y <;> simp_all

theorem same_partition (x y : Bool) (i : Fin 6) :
    channel outflow y i = channel outflow x i ↔
    channel winding y i = channel winding x i := by
  by_cases e : i.val = 5
  · have a (b : Bool) (f : Bool → ℤ) : channel f b i = f b := by simp [channel,e]
    rw [a,a,a,a,complementary,complementary]
    omega
  · have a (b : Bool) : channel outflow b i = channel winding b i := by
      unfold channel
      split_ifs <;> first | rfl | omega
    rw [a,a]

theorem actual_charge (p : Bool → ℝ) (i : Fin 6) :
    Protocol.charge (Y := fun _ : Fin 6 => ℤ) p (channel outflow) i =
    Protocol.charge (Y := fun _ : Fin 6 => ℤ) p (channel winding) i := by
  unfold Protocol.charge Protocol.surprise
  apply Finset.sum_congr rfl
  intro x _
  have h (J : Fin 6 → Prop) :
      (fun y => ∀ j, J j → channel outflow y j = channel outflow x j) =
      (fun y => ∀ j, J j → channel winding y j = channel winding x j) := by
    funext y
    apply propext
    exact ⟨fun g j hj => (same_partition x y j).mp (g j hj),
           fun g j hj => (same_partition x y j).mpr (g j hj)⟩
  rw [h (fun j => j < i),h (fun j => j ≤ i)]

theorem distinct_values :
    (channel outflow true 5 = 4 ∧ channel winding true 5 = 2) ∧
    (∀ p : Bool → ℝ, ∀ i : Fin 6,
     Protocol.charge (Y := fun _ : Fin 6 => ℤ) p (channel outflow) i =
     Protocol.charge (Y := fun _ : Fin 6 => ℤ) p (channel winding) i) :=
  ⟨⟨collision.2.2.2.2.1,collision.2.2.1⟩,actual_charge⟩

end RotorTape
end
#print axioms RotorTape.recover_flow
#print axioms RotorTape.recover_turns
#print axioms RotorTape.actual_charge
#print axioms RotorTape.distinct_values
