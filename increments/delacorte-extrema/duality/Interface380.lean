import Decode

/- Apache-2.0. Feasible and Certificate below are the two declarations from
OpenAI, OAI/Optimization/LinearProgramming/Specification.lean
at 0364b3e06d1c3b91010358658966a9ae79491f15, with a standalone header.
The finite reindexing and assignment bridge are new. See NOTICE.md. -/
namespace OAI.Optimization.LinearProgramming
open Matrix
variable {K : Type*}
def Feasible [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (x : Fin d → K) : Prop := A *ᵥ x ≤ b

def Certificate [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b y : Fin m → K) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
    (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1


end OAI.Optimization.LinearProgramming

namespace DelacorteSparse
open Finset Matrix
open scoped Classical
noncomputable section

variable {U V P R : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype R]
abbrev numRows (U : Type) [Fintype U] := Fin (Fintype.card U)
abbrev flat (u : U → ℚ) := fun i => u ((Fintype.equivFin U).symm i)
abbrev numbered (A : Matrix U V ℚ) :=
  Matrix.reindex (Fintype.equivFin U) (Fintype.equivFin V) A

theorem dot (u v : U → ℚ) : flat u ⬝ᵥ flat v = u ⬝ᵥ v :=
  Equiv.sum_comp (Fintype.equivFin U).symm (fun i => u i * v i)

theorem mul_flat (A : Matrix U V ℚ) (v : V → ℚ) :
    numbered A *ᵥ flat v = flat (A *ᵥ v) := by
  funext i
  exact dot (A ((Fintype.equivFin U).symm i)) v

theorem count_flat (u : U → ℚ) : suppSize (flat u) = suppSize u := by
  unfold suppSize
  rw [card_filter,card_filter]
  exact Equiv.sum_comp (Fintype.equivFin U).symm (fun i => if u i ≠ 0 then 1 else 0)

theorem spec (A : Matrix U V ℚ) (b y : U → ℚ) :
    OAI.Optimization.LinearProgramming.Certificate (numbered A) (flat b) (flat y) ↔
    Certificate A b y := by
  have nonneg : 0 ≤ flat y ↔ 0 ≤ y := by
    constructor
    · intro h i
      have m : 0 ≤ y ((Fintype.equivFin U).symm ((Fintype.equivFin U) i)) := h _
      rwa [Equiv.symm_apply_apply] at m
    · exact fun h i => h _
  have ann : (numbered A).transpose *ᵥ flat y = 0 ↔ A.transpose *ᵥ y = 0 := by
    change numbered A.transpose *ᵥ flat y = 0 ↔ _
    rw [mul_flat]
    constructor
    · intro h; funext i
      have m : (A.transpose *ᵥ y) ((Fintype.equivFin V).symm ((Fintype.equivFin V) i)) = 0 :=
        congrFun h _
      rwa [Equiv.symm_apply_apply] at m
    · intro h; rw [h]; rfl
  change (0 ≤ flat y ∧ (numbered A).transpose *ᵥ flat y = 0 ∧
    flat b ⬝ᵥ flat y < 0 ∧ suppSize (flat y) ≤ (numbered A).rank + 1) ↔ _
  rw [nonneg,ann,dot,count_flat,show (numbered A).rank = A.rank from Matrix.rank_reindex _ _ _]
  rfl

theorem primal (A : Matrix U V ℚ) (b : U → ℚ) (x : V → ℚ) :
    OAI.Optimization.LinearProgramming.Feasible (numbered A) (flat b) (flat x) ↔ A *ᵥ x ≤ b := by
  unfold OAI.Optimization.LinearProgramming.Feasible
  rw [mul_flat]
  refine ⟨fun h i => ?_,fun h i => h _⟩
  obtain ⟨j,rfl⟩ := (Fintype.equivFin U).symm.surjective i
  exact h j

/-- The actual group-380 interface on the k²+1 by 2k price system. -/
theorem original_format (e : P ≃ R) (w : P → R → ℤ) (t : ℚ) :
    (∃ f : P ≃ R, t < (↑(∑ i, w i (f i)) : ℚ)) ↔
    ∃ y, OAI.Optimization.LinearProgramming.Certificate (numbered (array P R))
      (flat (rhs w t)) y ∧ suppSize y = Fintype.card P + 1 := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨flat (witness f),(spec _ _ _).mpr (strict f w t h),(count_flat _).trans (support f)⟩
  rintro ⟨y,h,card⟩
  let z : Row P R → ℚ := fun j => y (Fintype.equivFin _ j)
  have eq : flat z = y := by funext i; simp [z,flat]
  rw [← eq] at h card
  obtain ⟨f,_,_,gt⟩ := decoding e ((spec _ _ _).mp h) ((count_flat _).symm.trans card)
  exact ⟨f,gt⟩

end
end DelacorteSparse
#print axioms DelacorteSparse.primal
#print axioms DelacorteSparse.spec
#print axioms DelacorteSparse.original_format
