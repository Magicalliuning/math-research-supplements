import BabaiSeressTupleDiscrepancies
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Integral ordered-tuple certificates inside a single cyclic group -/

namespace BabaiSeressCyclicTupleSpan

open Finset Submodule Equiv Equiv.Perm BabaiSeressConjugacyProfiles BabaiSeressTupleDiscrepancies
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def actionMatrix (k : ℕ) : Alt X →* Matrix (Fin k → X) (Fin k → X) ℤ where
  toFun g := Matrix.of (fun y x => if g • x=y then 1 else 0)
  map_one' := by
    ext y x
    simp only [Matrix.of_apply,one_smul,Matrix.one_apply]
    by_cases eq : x=y
    · subst y; simp
    · simp [eq,Ne.symm eq]
  map_mul' := by
    intro g h
    ext y x
    simp [Matrix.mul_apply,mul_ite,mul_smul]

private theorem power_coeffs {Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : Matrix Y Y ℤ) (t : ℕ) :
    ∃ c : Fin (Fintype.card Y) → ℤ, (∑ i, c i • A^i.val)=A^t := by
  classical
  let powers (i : Fin (Fintype.card Y)) := A^i.val
  have rangeEq : Set.range powers=(↑((range A.charpoly.natDegree).image fun i => A^i) : Set _) := by
    ext M
    simp only [Set.mem_range,mem_coe,mem_image,mem_range,Matrix.charpoly_natDegree_eq_dim]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
  change A^t∈span ℤ (Set.range powers)
  have member : A^t∈(Algebra.adjoin ℤ {A}).toSubmodule :=
    (Algebra.adjoin ℤ {A}).pow_mem (Algebra.subset_adjoin rfl) t
  rw [←Submodule.span_range_natDegree_eq_adjoin A.charpoly_monic A.aeval_self_charpoly] at member
  apply span_mono _ member
  rw [rangeEq]
  intro M h
  simpa only [mem_coe,mem_image] using h

/-- The first `n^k` powers in an arithmetic progression already give an
integer combination for every later power, on all ordered `k`-tuples. -/
theorem progression_span (g : Alt X) (k r t : ℕ) :
    ∃ c : Fin (Fintype.card (Fin k → X)) → ℤ,
      (∑ i, c i • tupleGraph ℤ k (g^(r*i.val+1)))=tupleGraph ℤ k (g^(r*t+1)) := by
  let ρ := actionMatrix (X := X) k
  let A := ρ (g^r)
  obtain ⟨c,eq⟩ := power_coeffs A t
  have term (j : ℕ) : A^j*ρ g=ρ (g^(r*j+1)) := by
    simp only [A,pow_succ,pow_mul,map_mul,map_pow]
  have whole := congrArg (fun B => B*ρ g) eq
  simp only [Finset.sum_mul,smul_mul_assoc,term] at whole
  refine ⟨c,?_⟩
  funext xy
  have atXY := congrArg (fun B : Matrix (Fin k → X) (Fin k → X) ℤ => B xy.2 xy.1) whole
  simpa only [ρ,actionMatrix,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,tupleGraph] using atXY

/-- The integer coefficients in a matrix certificate do not give a short
group product. A signed product of sampled powers is one bounded exponent. -/
theorem product_exponent {G : Type*} [Group G] (g : G) (R : ℕ) (L : List G)
    (letters : ∀ a∈L, ∃ e : ℤ, e.natAbs≤R ∧ a=g^e) :
    ∃ e : ℤ, e.natAbs≤L.length*R ∧ L.prod=g^e := by
  induction L with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨j,jc,ja⟩ := letters a (by simp)
    obtain ⟨k,kc,ka⟩ := ih (fun b hb => letters b (List.mem_cons_of_mem _ hb))
    refine ⟨j+k,?_,by rw [List.prod_cons,zpow_add,ja,ka]⟩
    simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm R] using
      (Int.natAbs_add_le j k).trans (Nat.add_le_add jc kc)

end BabaiSeressCyclicTupleSpan

#print axioms BabaiSeressCyclicTupleSpan.progression_span
#print axioms BabaiSeressCyclicTupleSpan.product_exponent
