import Moments

/-!
Rectangular paired reduction, in the exact conventions of OMA #359903.
The idea of reducing to conjugate frames is due to Sierant. For the
rectangular arithmetic mean see also H. Xiao, rank-seven supplement.
No positivity, normalization or orthogonality is needed for the equality.
-/
open scoped BigOperators ComplexConjugate
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
noncomputable section
namespace S7

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Word (n : ℕ) := Fin n → Fin 4
abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
abbrev Col (n : ℕ) (I : Type) := Bits n → I → ℂ

variable {I : Type} {m n : ℕ}

def src (p : Word n) (y : Bits n) : Bits n := fun i => xor (y i) (pauliFlips (p i))
def ph (p : Word n) (y : Bits n) : ℂ :=
  ∏ i, pauliPhase (p i) (src p y i)
def cc (A : Col n I) : Col n I := fun x i => conj (A x i)
def piece (A : Col n I) (p : Word n) (y : Bits n) (e : I × I) : ℂ :=
  conj (A y e.1) * ph p y * A (src p y) e.2
def block (A : Col n I) (p : Word n) (e : I × I) : ℂ := ∑ y, piece A p y e
def scale (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n
def feature (A : Col n I) := moment (scale n) (block A)
def eps (j : Fin 4) : ℂ := if j.val = 2 then -1 else 1

theorem phase_lemma (j : Fin 4) (b : Bool) :
    pauliPhase j b = eps j * conj (pauliPhase j b) := by
  fin_cases j <;> cases b <;> simp [eps, pauliPhase]

theorem phase_word (p : Word n) (y : Bits n) :
    ph p y = (∏ i, eps (p i)) * conj (ph p y) := by
  unfold ph
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ (fun i => phase_lemma _ _)

theorem feature_cc (A : Col n I) :
    feature (cc A) = fun e => conj (feature A e) := by
  apply moment_phase
  intro p
  refine ⟨∏ i, eps (p i), ?_, ?_⟩
  · rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    unfold eps
    split <;> simp
  · intro e
    unfold block
    rw [map_sum, Finset.mul_sum]
    apply Fintype.sum_congr
    intro y
    simp only [piece, cc, map_mul, starRingEnd_self_apply]
    conv => lhs; rw [phase_word p y]
    ring

variable [Fintype I]

def state (w : I → ℝ) (A : Col m I) (B : Col n I) (xy : Bits m × Bits n) : ℂ :=
  coef w (A xy.1) (B xy.2)

def pair (w : I → ℝ) (A : Col m I) : ℝ := stabilizerPurity (state w A (cc A))

theorem point (w : I → ℝ) (A : Col m I) (B : Col n I)
    (p : Word m) (q : Word n) (x : Bits m) (y : Bits n) :
    conj (state w A B (x,y)) * applyBipPauli p q (state w A B) (x,y) =
    coef (twice w) (piece A p x) (piece B q y) := by
  change conj (coef w (A x) (B y)) *
      (ph p x * ph q y * coef w (A (src p x)) (B (src q y))) = _
  unfold coef
  rw [map_sum, Finset.mul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  simp only [twice, piece, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem expectation (w : I → ℝ) (A : Col m I) (B : Col n I)
    (p : Word m) (q : Word n) :
    (∑ xy, conj (state w A B xy) * applyBipPauli p q (state w A B) xy) =
      coef (twice w) (block A p) (block B q) := by
  rw [Fintype.sum_prod_type]
  simp only [point]
  have h := coef_avgs (twice w) (piece A p) (piece B q) 1 1
  unfold avg at h
  simp only [Complex.ofReal_one, one_mul] at h
  exact h.symm

theorem purity_eq (w : I → ℝ) (A : Col m I) (B : Col n I) :
    (stabilizerPurity (state w A B) : ℂ) =
      coef (twice (twice (twice w))) (feature A) (feature B) := by
  unfold stabilizerPurity
  rw [pow_add]
  simp only [expectation]
  exact moment_factor (twice w) (block A) (block B) (scale m) (scale n)

theorem purity_re (w : I → ℝ) (A : Col m I) (B : Col n I) :
    stabilizerPurity (state w A B) =
      (coef (twice (twice (twice w))) (feature A) (feature B)).re := by
  rw [← purity_eq, Complex.ofReal_re]

/-- The exact weighted square defect, with no padding and no rank restriction. -/
theorem paired_gap (w : I → ℝ) (A : Col m I) (B : Col n I) :
    pair w A + pair w B - 2 * stabilizerPurity (state w A B) =
      ∑ e, twice (twice (twice w)) e * Complex.normSq (feature A e - conj (feature B e)) := by
  unfold pair
  rw [purity_re, purity_re w B, purity_re w A B, feature_cc, feature_cc]
  exact coef_gap _ _ _

theorem paired_bound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : Col m I) (B : Col n I) :
    2 * stabilizerPurity (state w A B) ≤ pair w A + pair w B := by
  apply sub_nonneg.mp
  rw [paired_gap]
  exact Finset.sum_nonneg fun e _ => mul_nonneg
    (twice_nonneg _ (twice_nonneg _ (twice_nonneg _ hw)) e) (Complex.normSq_nonneg _)

def cols (U : Op n) : Col n (Fin 7) := fun x j => U x (binBasis n j)

theorem action_eq (w : Fin 7 → ℝ) (U : Op m) (V : Op n) :
    applyLocalUnitary U V (psiCB m n w) = state w (cols U) (cols V) := by
  funext xy
  rcases xy with ⟨x, y⟩
  simp only [applyLocalUnitary, psiCB, state, coef, cols, Finset.mul_sum]
  simp_rw [Finset.sum_comm (t := Finset.univ (α := Fin 7)) (s := Finset.univ (α := Bits n))]
  rw [Finset.sum_comm (t := Finset.univ (α := Fin 7))]
  apply Fintype.sum_congr
  intro i
  simp [ite_and, mul_ite, Finset.sum_ite_irrel]
  ring

/-- Direct OMA specialization. Neither matrix needs to be assumed unitary. -/
theorem local_bound (w : Fin 7 → ℝ) (hw : ∀ i, 0 ≤ w i) (U : Op m) (V : Op n) :
    2 * stabilizerPurity (applyLocalUnitary U V (psiCB m n w)) ≤
      pair w (cols U) + pair w (cols V) := by
  rw [action_eq]
  exact paired_bound w hw _ _

end S7

#print axioms S7.paired_gap
#print axioms S7.local_bound
