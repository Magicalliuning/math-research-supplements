import Stream
import Accounting

/-!
Two-sided finite differences of the biased energy.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset

def energy (R : ℤ) (K : Edge → ℤ) :=
  ∑ e ∈ edges R, (K e ^ 2 - bias e * K e)

variable {R h : ℤ} {K L : Edge → ℤ} {ψ : Pt → ℤ}

def Connects (R : ℤ) (K L : Edge → ℤ) (h : ℤ) (ψ : Pt → ℤ) :=
  Vanish R ψ ∧ ∀ e ∈ edges R, diff ψ e = L e - K e - baseCurrent h e

theorem reversed (c : Connects R K L h ψ) :
    Connects R L K (-h) (-ψ) := by
  constructor
  · intro f hf side
    simp [c.1 _ hf side]
  · intro e he
    have a := c.2 e he
    have b : baseCurrent (-h) e = -baseCurrent h e := by
      simp only [baseCurrent]; split <;> simp
    rw [b]
    simp only [diff,Pi.neg_apply] at a ⊢
    omega

theorem reciprocal (R : ℤ) (ψ : Pt → ℤ) : excess R (-ψ) = excess R ψ := by
  apply sum_congr rfl
  intro e _
  have a : diff (-ψ) e = -diff ψ e := by simp only [diff,Pi.neg_apply]; ring
  rw [a]
  simp [slack]

theorem cost (hR : 1 ≤ R) (c : Connects R K L h ψ) :
    energy R L - energy R K = 2*h*L direct - h^2 + gain R K ψ := by
  have single : (∑ e ∈ edges R, if e = direct then 2*h*L direct - h^2 else 0) =
      2*h*L direct - h^2 := by simp [direct_mem hR]
  unfold energy gain
  conv_rhs => lhs; rw [← single]
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [c.2 e he,baseCurrent]
  by_cases a : e = direct
  · subst e
    have b : bias direct = 0 := by decide
    simp only [b,if_true]
    ring
  · simp only [if_neg a]
    ring

/-- All signs of h are allowed. The two roots can be selected independently. -/
theorem variation {u v : Pt → ℕ} {ru rv : Pt → ℤ} (hR : 1 ≤ R)
    (au : Supported R u) (av : Supported R v)
    (gu : Ranked R (fun p => lastDir true (u p)) ru)
    (gv : Ranked R (fun p => lastDir true (v p)) rv)
    (c : Connects R (J u) (J v) h ψ) {r s : Pt} (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*h*J v direct - h^2 + 2*ψ r + excess R ψ ≤ energy R (J v) - energy R (J u) ∧
    energy R (J v) - energy R (J u) ≤ 2*h*J u direct + h^2 + 2*ψ s - excess R ψ := by
  have up := strict_gain hR av gv (reversed c).1 hs
  rw [Pi.neg_apply,reciprocal] at up
  constructor
  · linarith only [cost hR c,strict_gain hR au gu c.1 hr]
  · linarith only [cost hR (reversed c),up]

end RotorDual
#print axioms RotorDual.cost
#print axioms RotorDual.variation
