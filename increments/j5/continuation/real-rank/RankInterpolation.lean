import RankDifferences
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Every real entry of the stored 14-dimensional block is a quadratic
function of the rank on ranks 1–6. The interpolation holds for arbitrary
common multipliers and evaluation point. It does not compare values at
different multipliers, nor interpolate positivity across ranks. -/
noncomputable section
namespace Qutrit.RankDifferences
open Qutrit.BernsteinCore Qutrit.StoredSix

def Recurs {α : Type} (g : Rel α) (f : α → ℝ) : Prop :=
  ∀ a b c d, g a b c d = true → f d + 3*f b = f a + 3*f c

theorem sum_recurs {α : Type} {g : Rel α} {f : α → ℝ} (h : Recurs g f) :
    Recurs (joint g) (fun l => (l.map f).sum) := by
  intro a
  induction a with
  | nil =>
    intro b c d hh
    obtain ⟨rfl,rfl,rfl⟩ := joint_nil hh
    simp
  | cons x a ih =>
    intro b c d hh
    obtain ⟨y,z,w,b',c',d',rfl,rfl,rfl,h₁,h₂⟩ := joint_cons hh
    simp only [List.map_cons,List.sum_cons]
    linarith only [h x y z w h₁,ih _ _ _ h₂]

theorem scale_recurs {α : Type} {g : Rel α} {f : α → ℝ} (h : Recurs g f)
    (u : Nat → ℝ) :
    Recurs (lockstep g) (fun p => u p.1 * f p.2) := by
  intro a b c d hh
  obtain ⟨h₁,h₂,h₃,hg⟩ := step_info hh
  dsimp only
  rw [← h₁,← h₂,← h₃]
  have he := h _ _ _ _ hg
  linear_combination u a.1 * he

theorem coeff_recurs (r : Nat → ℝ) :
    Recurs coeff (fun p => r p.1 * (p.2.toInt : ℝ)) := by
  intro a b c d hh
  obtain ⟨h₁,h₂,h₃,he,_⟩ := coeff_info hh
  have hz : (d.2.toInt : ℝ) + 3 * b.2.toInt = a.2.toInt + 3 * (c.2.toInt : ℝ) := by
    exact_mod_cast he
  dsimp only
  rw [← h₁,← h₂,← h₃]
  linear_combination r a.1 * hz

def evaluate (r : Nat → ℝ) (v w : ℝ) (e : Row) : ℝ :=
  (e.map fun p =>
      v ^ p.1 * (p.2.map fun q =>
        w ^ q.1 * (q.2.map fun c => r c.1 * (c.2.toInt : ℝ)).sum).sum).sum

theorem row_recurs (r : Nat → ℝ) (v w : ℝ) : Recurs rowcheck (evaluate r v w) :=
  sum_recurs (scale_recurs
    (sum_recurs (scale_recurs (sum_recurs (coeff_recurs r)) (fun i => w^i))) (fun i => v^i))

theorem entry_recurs {α : Type} {g : Rel α} {f : α → ℝ} (h : Recurs g f) (i : Nat) :
    Recurs (joint g) (fun l => (l.map f).getD i 0) := by
  intro a
  induction a generalizing i with
  | nil =>
    intro b c d hh
    obtain ⟨rfl,rfl,rfl⟩ := joint_nil hh
    simp
  | cons x a ih =>
    intro b c d hh
    obtain ⟨y,z,w,b',c',d',rfl,rfl,rfl,h₁,h₂⟩ := joint_cons hh
    cases i with
    | zero => exact h _ _ _ _ h₁
    | succ i => exact ih i b' c' d' h₂

def projected (r : Nat → ℝ) (v w : ℝ) (i : Nat) (k : Fin 6) :=
  ((last k).map (evaluate r v w)).getD i 0

def QuadraticSix (f : Fin 6 → ℝ) : Prop :=
  f 3 = f 0 - 3*f 1 + 3*f 2 ∧
  f 4 = 3*f 0 - 8*f 1 + 6*f 2 ∧
  f 5 = 6*f 0 - 15*f 1 + 10*f 2

theorem projected_quadratic (r : Nat → ℝ) (v w : ℝ) (i : Nat) :
    QuadraticSix (projected r v w i) := by
  let f := projected r v w i
  have h := entry_recurs (row_recurs r v w) i
  have h₁ : f 3 + 3*f 1 = f 0 + 3*f 2 := h _ _ _ _ ranks1234
  have h₂ : f 4 + 3*f 2 = f 1 + 3*f 3 := h _ _ _ _ ranks2345
  have h₃ : f 5 + 3*f 3 = f 2 + 3*f 4 := h _ _ _ _ ranks3456
  change QuadraticSix f
  unfold QuadraticSix
  exact ⟨by linarith only [h₁],by linarith only [h₁,h₂],by linarith only [h₁,h₂,h₃]⟩

theorem QuadraticSix.ext {f g : Fin 6 → ℝ} (hf : QuadraticSix f) (hg : QuadraticSix g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · rw [hf.1,hg.1,h0,h1,h2]
  · rw [hf.2.1,hg.2.1,h0,h1,h2]
  · rw [hf.2.2,hg.2.2,h0,h1,h2]

#print axioms row_recurs
#print axioms projected_quadratic
#print axioms QuadraticSix.ext
end Qutrit.RankDifferences
