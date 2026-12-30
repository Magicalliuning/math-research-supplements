import Mathlib.Tactic

namespace Concentration
open Finset

/-- If all links on a selected set had small size, the sum could not
reach the lower bound given by the supported pairs. -/
theorem link {V : Type*} (W : Finset V) (score : V → ℕ)
    (pairs : ℕ) (many : 9*pairs*W.card ≤ 10*∑ x ∈ W, score x)
    (hp : 0 < pairs) (hw : 0 < W.card) :
    ∃ x ∈ W, 4*pairs < 5*score x := by
  by_contra! h
  have u : ∑ x ∈ W, 5*score x ≤ ∑ _x ∈ W, 4*pairs := sum_le_sum h
  rw [← mul_sum,sum_const,smul_eq_mul] at u
  nlinarith [Nat.mul_pos hp hw]

/-- One exceptional representative in the same cell as the anchor
can account for at most t - 1 additional pairs. -/
theorem exceptional (t P Q b : ℕ) (ht : 100 ≤ t)
    (hP : 2*P=t*(t-1)) (hQ : Q ≤ P)
    (large : 4*P < 5*b) : 3*Q+4*(t-1) < 4*b := by
  have y : t-1+1=t := by omega
  nlinarith

/-- A module may have only a few points per label unless at least one
label occurs L or more times. -/
theorem heavy {I : Type*} (S : Finset I) (n : I → ℕ)
    (t L : ℕ) (small : S.card ≤ t)
    (mass : t*L < ∑ i ∈ S, n i) :
    ∃ i ∈ S, L < n i := by
  by_contra! h
  have a : ∑ i ∈ S, n i ≤ ∑ _i ∈ S, L := sum_le_sum h
  rw [sum_const, smul_eq_mul] at a
  have := Nat.mul_le_mul_right L small
  omega

/-- Two heavy positions cannot have both different modules and
different labels. If all modules are represented they share one label. -/
theorem star {I J : Type*} (A : I → J → Prop)
    (cover : ∀ i, ∃ j, A i j)
    (forced : ∀ i i' j j', A i j → A i' j' → i ≠ i' → j = j')
    (u v : I) (uv : u ≠ v) :
    ∃ c, ∀ i j, A i j → j = c := by
  obtain ⟨c,hc⟩ := cover u
  obtain ⟨d,hd⟩ := cover v
  refine ⟨c,fun i j a => ?_⟩
  by_cases h : i = u
  · subst i
    exact (forced u v j d a hd uv).trans (forced v u d c hd hc (Ne.symm uv))
  · exact forced i u j c a hc h

/-- Count the number outside the distinguished cell. -/
theorem leakage {I : Type*} (S : Finset I) (n : I → ℕ)
    (t L : ℕ) (small : S.card ≤ t)
    (cap : ∀ i ∈ S, n i ≤ L) :
    ∑ i ∈ S, n i ≤ t*L := by
  have a : ∑ i ∈ S, n i ≤ ∑ _i ∈ S, L := sum_le_sum cap
  rw [sum_const, smul_eq_mul] at a
  exact a.trans (Nat.mul_le_mul_right L small)

#print axioms link
#print axioms exceptional
#print axioms heavy
#print axioms star
#print axioms leakage
end Concentration
