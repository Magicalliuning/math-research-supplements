import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
open LinearMap Module
namespace Reverse04
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem derivative_inclusion (A B A' B' : E →ₗ[K] E) (x x' : E)
    (y y' : E →ₗ[K] K) (t c : K) (ht : t ≠ 0) (hx : x ≠ 0)
    (hr : x ∈ range B) (h : ∀ v, B (A v) = y v • x)
    (hd : ∀ v, B' (A v) + B (A' v) =
      y v • x' + y' v • x + c • B (A v) + t • v) :
    ker A ≤ range B := by
  intro v hv
  have ha := mem_ker.mp hv
  have hy : y v = 0 := by
    apply (smul_eq_zero.mp (show y v • x = 0 from ?_)).resolve_right hx
    rw [← h v, ha, map_zero]
  have e := hd v
  rw [ha, map_zero, map_zero, zero_add, hy, zero_smul, zero_add,
    smul_zero, add_zero] at e
  apply ((range B).smul_mem_iff ht).mp
  have hm : B (A' v) ∈ range B := ⟨A' v,rfl⟩
  rw [e] at hm
  exact (range B).add_mem_iff_right ((range B).smul_mem (y' v) hr) |>.mp hm

variable [FiniteDimensional K E]
theorem restricted_dim (A B : E →ₗ[K] E) :
    finrank K (range (A.comp B)) + finrank K ↥(range B ⊓ ker A : Submodule K E)
      = finrank K (range B) := by
  have h := finrank_range_add_finrank_ker (A.domRestrict (range B))
  rw [range_domRestrict, ker_domRestrict, ← range_comp,
    ((range B).equivSubtypeMap _).finrank_eq, Submodule.map_comap_eq,
    Submodule.range_subtype] at h
  exact h

theorem reverse_rank (A B : E →ₗ[K] E) (hh : ker A ≤ range B)
    (h : finrank K (range (B.comp A)) = 1) :
    finrank K (range (A.comp B)) ≤ 1 := by
  have ha := restricted_dim A B
  rw [inf_eq_right.mpr hh] at ha
  have hb := restricted_dim B A
  have hle := Submodule.finrank_mono (show (range A ⊓ ker B : Submodule K E) ≤ ker B
    from inf_le_right)
  have h1 := finrank_range_add_finrank_ker A
  have h2 := finrank_range_add_finrank_ker B
  omega

theorem reflected_coefficient (x y u v : K)
    (hx : x^5=1) (hu : u=y*x⁻¹^2) (hv : v=x*y^2) :
    u^2=v := by
  have h : x ≠ 0 := by intro he; simp [he] at hx
  rw [hu,hv,mul_pow,← pow_mul,inv_pow]
  have h4 : (x^(2*2))⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ]
    exact hx
  rw [h4,mul_comm]
end Reverse04
#print axioms Reverse04.derivative_inclusion
#print axioms Reverse04.restricted_dim
#print axioms Reverse04.reverse_rank
#print axioms Reverse04.reflected_coefficient

namespace Reverse04
open Finset
variable {K G : Type*} [Field K]

theorem diagonal_product (a b c d e f g h : K)
    (h1 : a*b=c*d) (h2 : c^2=e) (h3 : d^2=f) (h4 : e*f=g*h) :
    (a*b)^2 = g*h := by rw [h1,mul_pow,h2,h3,h4]

theorem dyadic_diagonal (g : G → K) (o : G) (r n : G → G)
    (hr : ∀ i, r (r i) = n i)
    (ho : g o ^ 2 = g o)
    (hs : ∀ i, g i ^ 2 = g (n i))
    (hz : ∀ i, (g i * g o)^2 = g i * g (r i))
    (hc : ∀ i, (g i * g (n i))^2 = g (r i) * g (n (r i)))
    (hn : ∃ i, g i ≠ 0) :
    g o ≠ 0 ∧ ∀ i, g (n i) = g i := by
  have hstep (i : G) (hi : g i ≠ 0) : g (r i) ≠ 0 ∧ g (r i) = g i * g o := by
    have hne : g (n i) ≠ 0 := by rw [←hs]; exact pow_ne_zero 2 hi
    have hq := pow_ne_zero 2 (mul_ne_zero hi hne)
    rw [hc] at hq
    constructor
    · exact left_ne_zero_of_mul hq
    · apply mul_left_cancel₀ hi
      rw [←hz, mul_pow,ho,pow_two,mul_assoc]
  obtain ⟨i,hi⟩ := hn
  have h0 : g o ≠ 0 := by
    have h := hstep i hi
    rw [h.2] at h
    exact right_ne_zero_of_mul h.1
  refine ⟨h0,fun j => ?_⟩
  have hone : g o = 1 := by
    apply mul_left_cancel₀ h0
    rw [←pow_two,ho,mul_one]
  by_cases hj : g j = 0
  · rw [← hs,hj,zero_pow (by decide : 2 ≠ 0)]
  · rw [← hr, (hstep (r j) (hstep j hj).1).2, (hstep j hj).2, hone, mul_one, mul_one]

theorem trace_contradiction [Fintype G] (g : G → K) (o : G) (n : G → G)
    (hchar : ∀ a : K, a+a=0)
    (hinv : ∀ i, n (n i)=i) (hn : n o=o) (hfix : ∀ i, n i=i → i=o)
    (ho : g o ≠ 0) (he : ∀ i, g (n i)=g i) (htr : ∑ i, g i = 0) : False := by
  classical
  have hs : ∑ i ∈ univ.erase o, g i = 0 := by
    apply sum_involution (fun i _ => n i)
    · intro i _
      change g i + g (n i) = 0
      rw [he,hchar]
    · intro i hi _ hh
      exact (mem_erase.mp hi).1 (hfix i hh)
    · intro i hi
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro hh
      have eq := hinv i
      rw [hh,hn] at eq
      exact (mem_erase.mp hi).1 eq.symm
    · exact fun i _ => hinv i
  have ht := sum_erase_add univ g (mem_univ o)
  rw [hs,zero_add,htr] at ht
  exact ho ht
end Reverse04
#print axioms Reverse04.diagonal_product
#print axioms Reverse04.dyadic_diagonal
#print axioms Reverse04.trace_contradiction
