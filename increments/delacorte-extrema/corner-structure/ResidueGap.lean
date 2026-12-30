import RoundTest
import FilterCore

/- Six-item counterexample to a sufficiency inference for assignment filters.
   Values 2 and 4 are available at every edge, whereas 3 is impossible.
   The upper and lower tests are unscaled 0/1 edge counts. -/
namespace DelacorteFilter.Balance
open Finset Residue
variable {P R : Type} [Fintype P] [Fintype R]

def bit (b : Bool) : ℤ := if b then 1 else 0
def same (a b : Bool) : ℤ := if a = b then 1 else 0

theorem balance (X : P → Bool) (Y : R → Bool) (q : P ≃ R) :
    (∑ i, same (X i) (Y (q i))) =
      (Fintype.card P:ℤ) - (∑ i, bit (X i)) - (∑ j, bit (Y j)) +
        2 * ∑ i, bit (X i) * bit (Y (q i)) := by
  have d (a b) : same a b = 1 - bit a - bit b + 2 * (bit a * bit b) := by
    cases a <;> cases b <;> decide
  rw [← Equiv.sum_comp q (fun j => bit (Y j))]
  simp only [d,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum]

abbrev J := Bool × Fin 3
def gain (i j : J) := same i.1 j.1
def score (q : Equiv.Perm J) := value gain q

theorem parity (q : Equiv.Perm J) : 2 ∣ score q := by
  have t := balance (P:=J) (R:=J) Prod.fst Prod.fst q
  have c : Fintype.card J = 6 := by decide +kernel
  have b : (∑ i : J, bit i.1) = 3 := by decide +kernel
  rw [c,b] at t
  exact ⟨∑ i, bit i.1 * bit (q i).1,by unfold score value gain;rw [t];norm_num⟩

def flip (keep : Fin 3 → Bool) (x : J) :=
  (if keep x.2 then x.1 else !x.1, x.2)
theorem invol (keep : Fin 3 → Bool) : Function.Involutive (flip keep) := by
  intro i
  rcases i with ⟨b,j⟩
  cases e : keep j <;> simp [flip,e]

def route (keep : Fin 3 → Bool) (d : Fin 3) : Equiv.Perm J :=
  (invol keep).toPerm.trans (Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight d))

def low (i j : J) : Equiv.Perm J :=
  route (fun k => if i.1 = j.1 then k == i.2 else k == i.2 + 1) (j.2-i.2)
def high (i j : J) : Equiv.Perm J :=
  route (fun k => if i.1 = j.1 then k != i.2 + 1 else k != i.2) (j.2-i.2)

theorem placements : ∀ i j : J, low i j i = j ∧ high i j i = j ∧
    score (low i j) = 2 ∧ score (high i j) = 4 := by decide +kernel

def blend (w : ℤ × ℤ) : Test J J :=
  ⟨fun i j => (w.1-w.2)*gain i j, (w.1-w.2)*3⟩

theorem criterion (w : ℤ × ℤ) (q : Equiv.Perm J) :
    (blend w).accepts q ↔ (w.1-w.2)*3 ≤ (w.1-w.2)*score q := by
  simp only [Test.accepts,blend,score,value,mul_sum]

theorem no_common : ¬∃ q : Equiv.Perm J,
    (blend (1,0)).accepts q ∧ (blend (0,1)).accepts q := by
  rintro ⟨q,a,b⟩
  rw [criterion] at a b
  norm_num at a b
  have p := parity q
  omega

theorem edge (w : ℤ × ℤ) (i j : J) : supports (blend w) univ (i,j) := by
  obtain ⟨l,h,u,v⟩ := placements i j
  rcases le_total w.1 w.2 with e|e
  · refine ⟨low i j,fun _ => mem_univ _,l,(criterion _ _).mpr ?_⟩
    rw [u];linarith
  refine ⟨high i j,fun _ => mem_univ _,h,(criterion _ _).mpr ?_⟩
  rw [v];linarith

theorem survives_all : core blend univ = univ := by
  apply stationary
  apply eq_univ_of_forall
  rintro ⟨i,j⟩
  exact (mem_step _).mpr ⟨mem_univ _,fun w => edge w i j⟩

theorem real_weights (a b : ℝ) (i j : J) :
    ∃ q : Equiv.Perm J, q i = j ∧ (a-b)*3 ≤ (a-b)*(score q:ℝ) := by
  obtain ⟨l,h,u,v⟩ := placements i j
  rcases le_total a b with e|e
  · refine ⟨low i j,l,?_⟩
    rw [u];norm_num;linarith
  refine ⟨high i j,h,?_⟩
  rw [v];norm_num;linarith

end DelacorteFilter.Balance
#print axioms DelacorteFilter.Balance.balance
#print axioms DelacorteFilter.Balance.placements
#print axioms DelacorteFilter.Balance.no_common
#print axioms DelacorteFilter.Balance.survives_all
#print axioms DelacorteFilter.Balance.real_weights
