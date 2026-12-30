import PrefixCheck
import Protocol266

/-!
# A two-history recovery test on the actual sequence
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

Uses OpenAI's Protocol.charge definition from BSD/P2/Protocol.lean
(revision 0364b3e06d1c3b91010358658966a9ae79491f15).
No entropy inequality, compression theorem or cohomology comparison
is assumed. This is a test on two deterministic histories.
-/

namespace Odd266.State
open OMA.S_oeis_a266191
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Classical

def stage (x : Bool) : ℕ := if x then 9 else 6

noncomputable def coarse (x : Bool) :=
  ((stage x)%3,level (stage x) 3,(fun u : ℕ => admissible u (stage x)))

noncomputable def spent (x : Bool) : Bool := decide (15 ∈ terms (stage x))

noncomputable def output (x : Bool) := a (stage x + 4)

lemma coarse_constant (x y : Bool) : coarse x = coarse y := by
  have he : coarse false = coarse true := by
    change ((6:ℕ)%3,level 6 3,fun u : ℕ => admissible u 6) =
      ((9:ℕ)%3,level 9 3,fun u : ℕ => admissible u 9)
    rw [collision.2.1,collision.2.2.1,
      show (fun u : ℕ => admissible u 6) = (fun u : ℕ => admissible u 9) from
        funext (fun u => propext (same_tests u))]
  cases x <;> cases y <;> first | rfl | exact he | exact he.symm

lemma spent_recovery (x : Bool) : spent x = x := by
  cases x
  · change decide (15 ∈ terms 6) = false
    rw [stage6]
    decide
  · change decide (15 ∈ terms 9) = true
    rw [stage9]
    decide

lemma output_spec (x : Bool) : output x = if spent x then 24 else 15 := by
  rw [spent_recovery]
  cases x
  · exact next_values.1
  · exact next_values.2

theorem zero_charge (p : Bool → ℝ) :
    Protocol.charge (Y := fun _ : Fin 1 => ℕ × ℕ × (ℕ → Prop)) p
      (fun x _ => coarse x) 0 = 0 := by
  unfold Protocol.charge Protocol.surprise
  apply Finset.sum_eq_zero
  intro x _
  have he (J : Fin 1 → Prop) :
      (fun z => ∀ j, J j → coarse z = coarse x) = (fun _ => True) := by
    funext z
    exact propext (iff_true_intro (fun _ _ => coarse_constant z x))
  rw [he (fun j => j < 0),he (fun j => j ≤ 0),sub_self,mul_zero]

/-- One membership bit restores all the information needed to distinguish
these two choices, for every probability distribution on the two histories. -/
theorem same_charge (p : Bool → ℝ) :
    Protocol.charge (Y := fun _ : Fin 1 => Bool) p (fun x _ => spent x) 0 =
    Protocol.charge (Y := fun _ : Fin 1 => ℕ) p (fun x _ => output x) 0 := by
  have hi (x y : Bool) : spent x = spent y ↔ output x = output y := by
    rw [output_spec x,output_spec y,spent_recovery,spent_recovery]
    cases x <;> cases y <;> decide
  unfold Protocol.charge Protocol.surprise
  refine Finset.sum_congr rfl ?_
  intro x _
  have he (J : Fin 1 → Prop) :
      (fun z => ∀ j, J j → spent z = spent x) =
      (fun z => ∀ j, J j → output z = output x) := by
    funext z
    simp only [hi]
  rw [he (fun j => j < 0),he (fun j => j ≤ 0)]

end Odd266.State
