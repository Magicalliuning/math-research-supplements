import Reference
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Exact equivalence with a one-register statement in Lean 4.33.1. The proposition
Target is copied from the body of #359903 and contains no proof term.
-/
open scoped BigOperators ComplexConjugate Matrix
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
noncomputable section
namespace S7

def Target : Prop :=
    ∀ (nA nB : ℕ), 3 ≤ nA → 3 ≤ nB →
      ∀ (μ : Fin 7 → ℝ),
        (∀ j : Fin 7, 0 < μ j) →
        (∀ i j : Fin 7, i ≤ j → μ j ≤ μ i) →
        (∑ j : Fin 7, (μ j) ^ 2 = 1) →
        ∀ (UA : Matrix (Fin nA → Bool) (Fin nA → Bool) ℂ)
          (UB : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ),
          IsUnitary UA →
          IsUnitary UB →
          stabilizerPurity (applyLocalUnitary UA UB (psiCB nA nB μ)) ≤
            stabilizerPurity (psiCB nA nB μ)

def Spectral (w : Fin 7 → ℝ) : Prop :=
  (∀ j, 0 < w j) ∧ (∀ i j, i ≤ j → w j ≤ w i) ∧ (∑ j, (w j) ^ 2 = 1)

def PairedProblem : Prop :=
  ∀ n, 3 ≤ n → ∀ w, Spectral w → ∀ U : Op n, IsUnitary U →
    pair w (cols U) ≤ stabilizerPurity (psiCB 3 3 w)

variable {n : ℕ}
def conjugate (U : Op n) : Op n := Matrix.of fun i j => conj (U i j)

theorem unitary_conjugate {U : Op n} (h : IsUnitary U) : IsUnitary (conjugate U) := by
  intro x y
  have hc := congrArg (starRingEnd ℂ) (h x y)
  simp only [map_sum, map_mul, starRingEnd_self_apply, apply_ite (starRingEnd ℂ),
    map_one, map_zero] at hc
  simp only [conjugate, Matrix.of_apply, starRingEnd_self_apply]
  exact hc

theorem paired_iff : Target ↔ PairedProblem := by
  constructor
  · intro h n hn w hw U hu
    have hx := h n n hn hn w hw.1 hw.2.1 hw.2.2 U (conjugate U) hu (unitary_conjugate hu)
    rw [action_eq, reference hn hn] at hx
    exact hx
  · intro h m n hm hn w hp ho hz U V hu hv
    have hw : Spectral w := ⟨hp, ho, hz⟩
    rw [reference hm hn w]
    have hh := local_bound w (fun i => (hp i).le) U V
    linarith only [hh, h m hm w hw U hu, h n hn w hw V hv]

def Frame (A : Col n (Fin 7)) : Prop :=
  ∀ i j, ∑ x, conj (A x i) * A x j = if i = j then 1 else 0

theorem selected_frame {U : Op n} (hn : 3 ≤ n) (hu : IsUnitary U) :
    Frame (cols U) := by
  have hh : U * Uᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu i j
  have hc : Uᴴ * U = 1 := mul_eq_one_comm.mp hh
  intro i j
  have hij := congrArg (fun M : Op n => M (binBasis n i) (binBasis n j)) hc
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply,
    (bin_inj hn).eq_iff] at hij
  exact hij

def energy {I : Type} [Fintype I] (w : I → ℝ) (A : Col n I) : ℝ :=
  ∑ e, twice (twice (twice w)) e * Complex.normSq (feature A e)

theorem pair_energy {I : Type} [Fintype I] (w : I → ℝ) (A : Col n I) :
    pair w A = energy w A := by
  unfold pair
  rw [purity_re, feature_cc, coef_re]
  simp only [energy, Complex.mul_conj, Complex.ofReal_re]

theorem reference_energy (w : Fin 7 → ℝ) :
    stabilizerPurity (psiCB 3 3 w) = energy w (basis (binBasis 3)) := by
  have hc : cc (basis (binBasis 3)) = basis (binBasis 3) := by
    funext x i
    unfold cc basis
    split <;> simp
  rw [psiCB_eq, ← pair_energy]
  unfold pair
  rw [hc]

def FrameProblem : Prop :=
  ∀ n, 3 ≤ n → ∀ w, Spectral w → ∀ A : Col n (Fin 7), Frame A →
    energy w A ≤ energy w (basis (binBasis 3))

theorem of_frame_problem (h : FrameProblem) : Target := by
  apply paired_iff.mpr
  intro n hn w hw U hu
  rw [pair_energy, reference_energy]
  exact h n hn w hw _ (selected_frame hn hu)

end S7
#print axioms S7.paired_iff
#print axioms S7.of_frame_problem
