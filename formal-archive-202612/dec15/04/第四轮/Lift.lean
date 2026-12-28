import Mathlib
namespace Lift04
open Module Submodule Finset
set_option maxHeartbeats 680000

section Vector
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Separate one vector from a subspace at a prescribed nonzero value. -/
theorem separate (U : Submodule k V) (x : V) (a : k) (ha : a ≠ 0) :
    x ∉ U ↔ ∃ f : V →ₗ[k] k, f x = a ∧ U ≤ LinearMap.ker f := by
  constructor
  · intro hx
    let B := Basis.ofVectorSpace k (V ⧸ U)
    have h : ∃ i, B.coord i (U.mkQ x) ≠ 0 := by
      by_contra! h
      apply hx
      rw [← Submodule.Quotient.mk_eq_zero]
      apply B.repr.injective
      rw [map_zero]
      ext i
      exact h i
    obtain ⟨i,hi⟩ := h
    refine ⟨(a / B.coord i (U.mkQ x)) • ((B.coord i).comp U.mkQ), ?_, ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      exact div_mul_cancel₀ a hi
    · intro t ht
      rw [LinearMap.mem_ker]
      have ht' : U.mkQ t = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, ht', map_zero, smul_zero]
  · rintro ⟨f,hf,hker⟩ h
    exact ha (hf.symm.trans (LinearMap.mem_ker.mp (hker h)))

/-- Exact linear test, leaving the residue and the trace pairing as inputs. -/
theorem equations (x : V) (C : I → V) (a d : k) (ha : a ≠ 0) :
    x ∉ span k (Set.range (fun i => C i - d • x)) ↔
    ∃ f : V →ₗ[k] k, f x = a ∧ ∀ i, f (C i) = d*a := by
  rw [separate _ _ a ha]
  constructor
  · rintro ⟨f,hx,h⟩
    refine ⟨f,hx,fun i => ?_⟩
    have hi : C i - d • x ∈ span k (Set.range (fun j => C j - d • x)) :=
      subset_span (Set.mem_range_self i)
    have he := LinearMap.mem_ker.mp (h hi)
    simpa only [map_sub, map_smul, hx, smul_eq_mul, sub_eq_zero] using he
  · rintro ⟨f,hx,h⟩
    refine ⟨f,hx,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,h,sub_self]

theorem rank_drop (U T : Submodule k V) [FiniteDimensional k T]
    (f : V →ₗ[k] k) (hUT : U ≤ T) (h : U ≤ LinearMap.ker f)
    (ht : ¬ T ≤ LinearMap.ker f) (htd : finrank k T = 48) :
    finrank k U ≤ 47 := by
  have hlt : U < T := lt_of_le_not_ge hUT (fun h' => ht (le_trans h' h))
  have hdim := finrank_lt_finrank_of_lt hlt
  omega

theorem pair_witness (x : V) (C : I → V) [Fintype I]
    (d : k) (hs : ∑ i, C i = x) (hn : (Fintype.card I : k) = 0) :
    x ∈ span k (Set.range (fun i => C i - d • x)) := by
  have h : (∑ i, (C i - d • x)) ∈ span k (Set.range (fun i => C i - d • x)) :=
    Submodule.sum_mem _ (fun i _ => subset_span (Set.mem_range_self i))
  have h' : Fintype.card I • (d • x) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k, hn, zero_smul]
  rw [sum_sub_distrib, hs, sum_const, card_univ, h', sub_zero] at h
  exact h
end Vector

/-- A zero diagonal entry of an infinitesimal Hermitian rank-one product
    at a point with zero coordinate stays zero to first order. -/
theorem zero_slot {K : Type*} [Field K] [StarRing K] (x y : K)
    (h : x * star x = 0) : x * star y + y * star x = 0 := by
  have hx : x = 0 := by
    rcases mul_eq_zero.mp h with hx|hx
    · exact hx
    · simpa using hx
  simp [hx]

theorem binary_trace {k I : Type*} [Field k] [Fintype I]
    (w t : I → k) (a : k) (ha : a ≠ 0)
    (hw : ∀ i, w i = 0 ∨ w i = a) (hz : ∀ i, w i = 0 → t i = 0)
    (h : ∑ i, w i * t i = 0) : ∑ i, t i = 0 := by
  apply (mul_eq_zero.mp (show a * (∑ i, t i) = 0 from ?_)).resolve_left ha
  rw [mul_sum, ← h]
  apply sum_congr rfl
  intro i _
  rcases hw i with he|he
  · simp [hz i he]
  · rw [he]

#print axioms separate
#print axioms equations
#print axioms rank_drop
#print axioms pair_witness
#print axioms zero_slot
#print axioms binary_trace
end Lift04
