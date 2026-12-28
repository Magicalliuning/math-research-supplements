import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Module Module.End
namespace Recovery
abbrev E := Fin 3 → ℝ
noncomputable def lift (B : E →ₗ[ℝ] E) (b : E) (c : E →ₗ[ℝ] ℝ) (d : ℝ) :
    Module.End ℝ (E × ℝ) where
  toFun w := (-(B w.1 + w.2 • b), c w.1 + w.2 * d)
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, add_mul]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' := by
    intro r x
    apply Prod.ext <;> simp [smul_add, mul_smul, mul_assoc, mul_add]

theorem lift_equation (B : E →ₗ[ℝ] E) (b : E) (c : E →ₗ[ℝ] ℝ) (d t : ℝ) (x : E) :
   (lift B b c d).HasEigenvector t (x,1) ↔
    t • x + (B x + b) = 0 ∧ c x + d = t := by
  rw [hasEigenvector_iff, mem_eigenspace_iff]
  change ((-(B x + (1:ℝ) • b), c x + 1*d) = (t • x, t • (1:ℝ)) ∧ _) ↔ _
  simp only [one_smul, one_mul, smul_eq_mul, mul_one, Prod.mk.injEq, add_eq_zero_iff_eq_neg]
  have hn : ((x,(1:ℝ)) : E × ℝ) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    exact one_ne_zero this
  rw [and_iff_left hn, eq_comm (a := -(B x+b))]

theorem volume_count (A : Module.End ℝ (E × ℝ)) (S : Set ℝ) [Fintype S]
    (x : S → E) (h : ∀ t : S, A.HasEigenvector t.val (x t,1)) :
    Fintype.card S ≤ 4 := by
  have h' := (eigenvectors_linearIndependent A S (fun t => (x t,1)) h).fintype_card_le_finrank
  simpa [E, Module.finrank_prod, Module.finrank_pi] using h'

theorem positions {ι : Type} [Fintype ι] (A : Module.End ℝ (E × ℝ))
    (x : ι → E) (t : ι → ℝ) (hi : Function.Injective t)
    (h : ∀ i, A.HasEigenvector (t i) (x i,1)) :
    Fintype.card ι ≤ 4 := by
  classical
  let e := Equiv.ofInjective t hi
  have h' : ∀ u : Set.range t, A.HasEigenvector u.val (x (e.symm u),1) := by
    intro u
    have ht : t (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
    simpa only [ht] using h (e.symm u)
  rw [Fintype.card_congr e]
  exact volume_count A (Set.range t) (fun u => x (e.symm u)) h'

theorem local_sign (w l r : ℝ)
    (h : (0 ≤ w ∧ 0 ≤ l ∧ 0 ≤ r) ∨ (w ≤ 0 ∧ l ≤ 0 ∧ r ≤ 0)) :
    0 ≤ w * (l + r) := by
  rcases h with ⟨hw,hl,hr⟩ | ⟨hw,hl,hr⟩
  · exact mul_nonneg hw (add_nonneg hl hr)
  · exact mul_nonneg_of_nonpos_of_nonpos hw (add_nonpos hl hr)

theorem separation {ι : Type} (s : Finset ι) (w l r : ι → ℝ)
    (h : ∀ i ∈ s, (0 ≤ w i ∧ 0 ≤ l i ∧ 0 ≤ r i) ∨
       (w i ≤ 0 ∧ l i ≤ 0 ∧ r i ≤ 0))
    (hs : ∃ i ∈ s, w i * (l i + r i) ≠ 0) :
    0 < ∑ i ∈ s, w i * (l i + r i) := by
  apply Finset.sum_pos'
  · intro i hi
    exact local_sign _ _ _ (h i hi)
  obtain ⟨i,hi,hn⟩ := hs
  exact ⟨i,hi,lt_of_le_of_ne (local_sign _ _ _ (h i hi)) (Ne.symm hn)⟩

theorem midpoint (u v t s a b : ℝ) (h : u*t+a = v*s+b) :
   ((u+v)/2)*(t-s) + ((t+s)/2)*(u-v) + (a-b) = 0 := by
  linarith

#print axioms lift_equation
#print axioms volume_count
#print axioms positions
#print axioms local_sign
#print axioms separation
#print axioms midpoint
end Recovery
