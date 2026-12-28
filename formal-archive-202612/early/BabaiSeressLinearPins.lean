import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# 有限域中固定指定向量的对合

在线性张成空间上取恒等，在一个补空间上取负号。给定 `k` 个向量，
所得对合的不动点都在张成空间中，因而不超过 `q^k` 个。
另一方面，一个非恒等线性置换的不动空间至少有一个余维。
-/

namespace BabaiSeressLinearPins

open Module Function Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] [FiniteDimensional K V]

private noncomputable abbrev fixedSpace (g : V ≃ₗ[K] V) :=
  LinearMap.ker (g.toLinearMap - LinearMap.id)

omit [Fintype K] [Fintype V] [DecidableEq V] [FiniteDimensional K V] in
private theorem mem_fixedSpace (g : V ≃ₗ[K] V) (x : V) : x ∈ fixedSpace g ↔ g x=x := by
  simp [fixedSpace,LinearMap.mem_ker,sub_eq_zero]

theorem fixed_bound {g : V ≃ₗ[K] V} (ne : g≠1) :
    Fintype.card K * Fintype.card {x : V // g x=x} ≤ Fintype.card V := by
  classical
  let W := fixedSpace g
  have nt : W≠⊤ := by
    intro eq
    apply ne
    ext x
    exact (mem_fixedSpace g x).mp (show x ∈ W by rw [eq]; trivial)
  have lt : finrank K W < finrank K V := Submodule.finrank_lt nt
  let e : {x : V // g x=x} ≃ W :=
    Equiv.subtypeEquivRight (fun x => (mem_fixedSpace g x).symm)
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := K) (V := W),
    Module.card_eq_pow_finrank (K := K) (V := V), ← pow_succ']
  exact Nat.pow_le_pow_right Fintype.card_pos lt

omit [FiniteDimensional K V] in
theorem reflect_span {k : ℕ} (two : (2 : K)≠0) (room : k < finrank K V)
    (v : Fin k → V) :
    ∃ g : V ≃ₗ[K] V, g≠1 ∧ g*g=1 ∧ (∀ i, g (v i)=v i) ∧
      Fintype.card {x : V // g x=x} ≤ Fintype.card K^k := by
  classical
  let W := span K (Set.range v)
  have dimW : finrank K W ≤ k := by
    simpa [W,Set.finrank] using finrank_range_le_card (R := K) v
  obtain ⟨Z,comp⟩ := Submodule.exists_isCompl W
  let e := W.prodEquivOfIsCompl Z comp
  let flip := (LinearEquiv.refl K W).prodCongr (LinearEquiv.neg K (M := Z))
  let g := (e.symm.trans flip).trans e
  have action (y : W × Z) : g (e y)=e (y.1,-y.2) := by simp [g,flip]
  have square : g*g=1 := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    change g (g (e y))=e y
    rw [action,action]
    simp
  have character (x : V) : g x=x ↔ x ∈ W := by
    constructor
    · obtain ⟨⟨w,z⟩,rfl⟩ := e.surjective x
      intro h
      rw [action] at h
      have hz : -z=z := congrArg Prod.snd (e.injective h)
      have zero : (2 : K) • z=0 := by
        rw [two_smul]
        exact (congrArg (·+z) hz.symm).trans (neg_add_cancel z)
      have z0 := (smul_eq_zero.mp zero).resolve_left two
      simp [e,z0]
    · intro hx
      let w : W := ⟨x,hx⟩
      have eq : e (w,0)=x := by simp [e,w]
      rw [← eq,action,neg_zero]
  have ne : g≠1 := by
    intro eq
    have all : W=⊤ := top_unique (fun x _ => (character x).mp (by rw [eq]; rfl))
    rw [all,finrank_top] at dimW
    omega
  let fe : {x : V // g x=x} ≃ W := Equiv.subtypeEquivRight character
  refine ⟨g,ne,square,fun i => (character _).mpr (subset_span ⟨i,rfl⟩),?_⟩
  rw [Fintype.card_congr fe,Module.card_eq_pow_finrank (K := K) (V := W)]
  exact Nat.pow_le_pow_right Fintype.card_pos dimW

end BabaiSeressLinearPins

#print axioms BabaiSeressLinearPins.reflect_span
#print axioms BabaiSeressLinearPins.fixed_bound
