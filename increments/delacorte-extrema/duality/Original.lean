import Sparse
noncomputable section
namespace DelacorteSparse
open Finset Matrix
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2

variable {P R : Type} [Fintype P] [Fintype R]

def budget (B : ℤ) (T : ℕ) : ℚ := (2*(T:ℚ)+1-(B:ℚ))/2

theorem cutoff (B z : ℤ) (T : ℕ) :
    B+2*z < 2*((T:ℤ)+1) ↔ (z:ℚ) ≤ budget B T := by
  have q : B+2*z ≤ 2*(T:ℤ)+1 ↔ ((B:ℚ)+2*z ≤ 2*(T:ℚ)+1) := by norm_cast
  refine Iff.trans (show B+2*z < 2*((T:ℤ)+1) ↔ B+2*z ≤ 2*(T:ℤ)+1 by omega) ?_
  rw [q,budget]
  constructor <;> intro h <;> linarith

theorem one_core (e : P ≃ R) (w : P → R → ℤ) (B : ℤ) (T : ℕ) :
    (∃ (u : P → ℤ) (v : R → ℤ), (∀ i j, w i j ≤ u i + v j) ∧
      B + 2 * ((∑ i, u i) + ∑ j, v j) < 2*((T:ℤ)+1)) ↔
    ¬∃ y, Certificate (array P R) (rhs w (budget B T)) y ∧ suppSize y = Fintype.card P + 1 := by
  simp only [cutoff]
  exact threshold_iff e _ _

/-- A core is an injective partial placement of all composite labels.
The other labels (primes and 1) occupy the exact remaining set. -/
abbrev composite {N : ℕ} (i : Fin N) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))

abbrev Cells (n : ℕ) := Fin n × Fin n
abbrev Core (n : ℕ) := {i : Fin (n*n) // composite i}
abbrev Rest (n : ℕ) := {i : Fin (n*n) // ¬ composite i}
abbrev Holes {n : ℕ} (x : Core n → Cells n) := {s // s ∉ Set.range x}
def W {N : ℕ} (i j : Fin N) : ℤ := Nat.gcd (i.val+1) (j.val+1)
def D {n : ℕ} (s t : Cells n) : ℤ := ((s.1.val:ℤ)-t.1.val)^2 + ((s.2.val:ℤ)-t.2.val)^2

variable {n : ℕ}
def key (x : Core n → Cells n) := toLex (fun i => finProdFinEquiv (x i))
def Canonical (x : Core n → Cells n) :=
  ∀ (g : Equiv.Perm (Fin (n*n))) (h : Equiv.Perm (Cells n)) (y : Core n → Cells n),
    (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
    (∀ s t, D (h s) (h t) = D s t) →
    (∀ i, ∃ j : Core n, g i.val = j.val ∧ y i = h (x j)) → key x ≤ key y

def fixedPart (x : Core n → Cells n) :=
   (∑ s : Cells n, ∑ t : Cells n, D s t) +
   ∑ i : Core n, ∑ j : Core n, (W i.val j.val - 1) * D (x i) (x j)
def profit (x : Core n → Cells n) (i : Rest n) (s : Holes x) :=
   ∑ j : Core n, (W i.val j.val - 1) * D s.val (x j)

theorem holes_equiv (x : Core n → Cells n) (hx : Function.Injective x) :
    Nonempty (Rest n ≃ Holes x) := by
  have cardC := Fintype.card_congr (Equiv.ofInjective x hx)
  have all : Fintype.card (Fin (n*n)) = Fintype.card (Cells n) :=
    Fintype.card_congr (finProdFinEquiv (m:=n) (n:=n)).symm
  refine ⟨Fintype.equivOfCardEq ?_⟩
  unfold Rest Holes
  rw [Fintype.card_subtype_compl composite,Fintype.card_subtype_compl (fun s => s ∈ Set.range x)]
  exact congrArg₂ Nat.sub all cardC

def Obstruction (T : ℕ) (x : Core n → Cells n) :=
   ∃ y, Certificate (array (Rest n) (Holes x)) (rhs (profit x) (budget (fixedPart x) T)) y ∧
     suppSize y = Fintype.card (Rest n) + 1

/-- Both directions of the obstruction test, with no restriction on the free radii. -/
theorem sparse_grid (n T : ℕ) :
    OMA.S_oeis_a261177.a n ≤ T ↔
    ∀ x : Core n → Cells n, Function.Injective x → Canonical x → ¬Obstruction T x := by
  have aux : OMA.S_oeis_a261177.a n ≤ T ↔
      ∀ σ : Equiv.Perm (Cells n), OMA.S_oeis_a261177.val n
        (fun p => (finProdFinEquiv (σ p)).val+1) ≤ T := by
    simp [OMA.S_oeis_a261177.a,Finset.sup_le_iff,Cells]
  refine aux.trans ((records n T).trans ?_)
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro _
  obtain ⟨e⟩ := holes_equiv (n:=n) x hx
  exact one_core e (profit x) (fixedPart x) T

theorem recover {x : Core n → Cells n} (hx : Function.Injective x) (T : ℕ) :
    Obstruction T x ↔
      ∃ f : Rest n ≃ Holes x, 2*((T:ℤ)+1) ≤ fixedPart x + 2 * ∑ i, profit x i (f i) := by
  obtain ⟨e⟩ := holes_equiv x hx
  obtain ⟨u,v,f,cov,eq⟩ := prices e (profit x)
  constructor
  · intro h
    refine ⟨f,le_of_not_gt (fun lt => ?_)⟩
    rw [← eq] at lt
    exact (one_core e (profit x) (fixedPart x) T).mp ⟨u,v,cov,lt⟩ h
  · rintro ⟨g,h⟩
    have p : budget (fixedPart x) T < (↑(∑ i, profit x i (g i)) : ℚ) := by
      rw [lt_iff_not_ge,← cutoff]
      exact h.not_gt
    exact ⟨_,strict g _ _ p,support g⟩

theorem sizes : Fintype.card (Rest 8) = 19 ∧ Fintype.card (Rest 9) = 23 ∧
    Fintype.card (Rest 10) = 26 ∧ Fintype.card (Rest 11) = 31 ∧
    Fintype.card (Rest 12) = 35 ∧ Fintype.card (Rest 13) = 40 := by decide +kernel
end DelacorteSparse
#check DelacorteSparse.sparse_grid
#check DelacorteSparse.recover
#print axioms DelacorteSparse.sparse_grid
#print axioms DelacorteSparse.recover
#print axioms DelacorteSparse.sizes
