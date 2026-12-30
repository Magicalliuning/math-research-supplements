import FilterCore
import Interface380

/- Each support test uses a full assignment matrix with an explicit
   integer penalty for unavailable edges. The sparse dual contains a
   permutation that meets all restrictions, including the forced edge. -/
noncomputable section
namespace DelacorteFilter
open Finset DelacorteSparse
open scoped Classical
variable {P R I : Type} [Fintype P] [Fintype R]

def Test.penalty (g : Test P R) : ℤ := (∑ i, ∑ j, |g.gain i j|) + |g.target| + 1

def Test.masked (g : Test P R) (ok : P → R → Prop) (i : P) (j : R) :=
  g.gain i j - (if ok i j then 0 else g.penalty)

theorem Test.masked_iff (g : Test P R) (ok : P → R → Prop) (q : P ≃ R) :
    ((↑(g.target-1) : ℚ) < ↑(∑ i, g.masked ok i (q i))) ↔
      (∀ i, ok i (q i)) ∧ g.accepts q := by
  have cast : ((↑(g.target-1) : ℚ) < ↑(∑ i, g.masked ok i (q i))) ↔
      g.target - 1 < ∑ i, g.masked ok i (q i) := by norm_cast
  rw [cast]
  clear cast
  by_cases good : ∀ i, ok i (q i)
  · have d (i : P) : g.masked ok i (q i) = g.gain i (q i) := by
      simp [masked,good]
    rw [and_iff_right good,sum_congr rfl (fun i _ => d i)]
    unfold accepts
    omega
  have K : 0 ≤ g.penalty := by unfold penalty; positivity
  have base : (∑ i, g.gain i (q i)) ≤ ∑ i, ∑ j, |g.gain i j| := by
    apply sum_le_sum
    intro i _
    exact (le_abs_self _).trans (single_le_sum (f:=fun j => |g.gain i j|)
      (fun _ _ => abs_nonneg _) (mem_univ (q i)))
  have paid : g.penalty ≤ ∑ i, if ok i (q i) then 0 else g.penalty := by
    obtain ⟨i,hi⟩ := not_forall.mp good
    have nn (j : P) (_ : j ∈ univ) : 0 ≤ if ok j (q j) then 0 else g.penalty := by
      split <;> omega
    have s := single_le_sum nn (mem_univ i)
    rwa [if_neg hi] at s
  constructor
  · intro h
    unfold masked at h
    rw [sum_sub_distrib] at h
    have ht := neg_le_abs g.target
    have pk : g.penalty = (∑ i, ∑ j, |g.gain i j|) + |g.target| + 1 := rfl
    exfalso
    omega
  exact fun h => (good h.1).elim

def Test.sparse (g : Test P R) (ok : P → R → Prop) : Prop :=
  ∃ y, OAI.Optimization.LinearProgramming.Certificate (numbered (array P R))
    (flat (rhs (g.masked ok) (↑(g.target-1)))) y ∧ suppSize y = Fintype.card P + 1

theorem Test.violation (g : Test P R) (ok : P → R → Prop) (e : P ≃ R) :
    g.sparse ok ↔ ∃ q : P ≃ R, (∀ i, ok i (q i)) ∧ g.accepts q := by
  unfold sparse
  rw [← original_format e]
  exact exists_congr fun q => g.masked_iff ok q

theorem Test.alternative (g : Test P R) (ok : P → R → Prop) (e : P ≃ R) :
    g.refutes ok ↔ ¬g.sparse ok := by
  rw [g.restricted ok e,g.violation ok e]
  simp only [not_exists,not_and]

theorem keep_iff (G : I → Test P R) (e : P ≃ R)
    (A : Finset (P × R)) (x : P × R) :
    x ∈ step G A ↔ x ∈ A ∧ ∀ k, (G k).sparse (uses A x) := by
  rw [mem_step]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  exact not_iff_not.mp ((no_support e (G k) A x).trans ((G k).alternative _ e))

end DelacorteFilter
#check DelacorteFilter.keep_iff
#print axioms DelacorteFilter.Test.masked_iff
#print axioms DelacorteFilter.Test.violation
#print axioms DelacorteFilter.keep_iff
