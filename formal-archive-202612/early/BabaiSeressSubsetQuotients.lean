import BabaiSeressJointAverage
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! # 在同一个元组作用的一族商集上同时平均 -/

namespace BabaiSeressSubsetQuotients

open Equiv Equiv.Perm Function Finset BabaiSeressJointAverage
open scoped Classical

variable {G X I : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X] [Fintype I]

/-- For each quotient state, the target consists of one whole fiber. Each
quotient therefore contributes exactly the size of X to the sum of target sizes. -/
theorem short_quotient_hits {W : ℕ → G → Prop} {D : ℕ} (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ x y : X, ∃ g, W D g ∧ g • x=y)
    {T : I → Type*} [∀ i, Fintype (T i)] (π : ∀ i, X → T i) (onto : ∀ i, Surjective (π i))
    (start : (Σ i, T i) → X) :
    ∃ h, W (D*Fintype.card X^2) h ∧
      (univ.filter (fun z : Σ i, T i => π z.1 (h • start z)=z.2)).card≤2*Fintype.card I := by
  classical
  let B (z : Σ i, T i) := univ.filter (fun x => π z.1 x=z.2)
  obtain ⟨h,cost,bound⟩ := short_simultaneous_hits one mul move start B
  have row (i : I) : (∑ t : T i, (B ⟨i,t⟩).card)=Fintype.card X := by
    simpa [B] using sum_card_fiberwise_eq_card_filter (univ : Finset X) (univ : Finset (T i)) (π i)
  have total : (∑ z : Σ i, T i, (B z).card)=Fintype.card I*Fintype.card X := by
    rw [Fintype.sum_sigma]; simp [row]
  have indices : Fintype.card (Σ i, T i)≤Fintype.card I*Fintype.card X := by
    rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ => Fintype.card_le_of_surjective _ (onto i))
  rw [total] at bound
  have e : Fintype.card I*Fintype.card X+Fintype.card I*Fintype.card X=(2*Fintype.card I)*Fintype.card X := by ring
  have cap := bound.trans ((Nat.add_le_add_left indices _).trans_eq e)
  rw [Nat.mul_comm (Fintype.card X)] at cap
  refine ⟨h,cost,?_⟩
  simpa only [B,mem_filter,mem_univ,true_and] using Nat.le_of_mul_le_mul_right cap Fintype.card_pos

variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

private def prefixSet (i : Fin k) (u : Fin k ↪ R) : Set.powersetCard R (i.val+1) :=
  Set.powersetCard.ofFinEmb _ _ ((Fin.castLEEmb (Nat.succ_le_of_lt i.isLt)).trans u)

omit [Fintype R] in
private theorem prefix_smul (h : Perm R) (i : Fin k) (u : Fin k ↪ R) :
    prefixSet i (h • u)=h • prefixSet i u := by
  let π := Set.powersetCard.mulActionHom_of_embedding (Perm R) R (i.val+1)
  exact π.map_smul h ((Fin.castLEEmb (Nat.succ_le_of_lt i.isLt)).trans u)

omit [Fintype R] [DecidableEq R] in
private theorem prefix_onto [Nonempty (Fin k ↪ R)] (i : Fin k) : Surjective (prefixSet (R := R) i) := by
  intro t
  obtain ⟨a,rfl⟩ := Set.powersetCard.ofFinEmb_surjective (i.val+1) R t
  let u : Fin k ↪ R := Classical.choice inferInstance
  let r := Fin.castLEEmb (Nat.succ_le_of_lt i.isLt)
  obtain ⟨h,hit⟩ := exists_smul_eq_embedding (r.trans u) a
  exact ⟨h • u,congrArg (Set.powersetCard.ofFinEmb (i.val+1) R) hit⟩

/-- A single permutation controls all positive subset sizes up to k, for any
prescribed initial permutation b. The cost involves ordered k-tuples only. -/
theorem short_invariant_sizes [Nonempty (Fin k ↪ R)] {W : ℕ → Perm R → Prop} {D : ℕ}
    (one : W 0 1) (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ u w : Fin k ↪ R, ∃ h, W D h ∧ h • u=w) (b : Perm R) :
    ∃ h, W (D*Fintype.card (Fin k ↪ R)^2) h ∧
      (univ.filter (fun z : Σ i : Fin k, Set.powersetCard R (i.val+1) => (h*b) • z.2=z.2)).card≤2*k := by
  classical
  choose rep hreps using (fun (i : Fin k) (t : Set.powersetCard R (i.val+1)) => prefix_onto i t)
  obtain ⟨h,hc,hits⟩ := short_quotient_hits one mul move (fun i => prefixSet i) (fun i => prefix_onto i)
    (fun z => b • rep z.1 z.2)
  exact ⟨h,hc,by simpa only [prefix_smul,hreps,mul_smul,Fintype.card_fin] using hits⟩

end BabaiSeressSubsetQuotients

#print axioms BabaiSeressSubsetQuotients.short_invariant_sizes
