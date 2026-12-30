/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.Order.Filter.Cofinite

/-!
# A finite set of exceptional primes does not obstruct principality

For each exceptional prime P, choose an element in P but outside P² and
congruent to one at every other exceptional prime. Its principal ideal
is P times an ideal supported away from the exceptional set. This makes
the use of the Frobenius generators independent of class field theory.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.CofinitePrincipal

open Filter UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private theorem product (s : Multiset (Ideal R))
    (h : ∀ P ∈ s, ∃ x : R, Ideal.span {x} = P) :
    ∃ x : R, Ideal.span {x} = s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons P s ih =>
    obtain ⟨a, ha⟩ := h P (Multiset.mem_cons_self P s)
    obtain ⟨b, hb⟩ := ih (fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ))
    exact ⟨a * b, by rw [Multiset.prod_cons, ← ha, ← hb, Ideal.span_singleton_mul_span_singleton]⟩

theorem outside_finite_set (S : Finset (Ideal R)) (hS : ∀ Q ∈ S, Prime Q)
    (hgen : ∀ Q : Ideal R, Prime Q → Q ∉ S → ∃ a : R, Ideal.span {a} = Q) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hP hne
  by_cases hbad : P ∈ S
  · obtain ⟨x, hx, hx2⟩ := P.exists_mem_pow_notMem_pow_succ hne hP.ne_top 1
    rw [pow_one] at hx
    let f (Q : S) : R := if Q.val = P then x else 1
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
      (fun Q => Q) (fun _ => 2) hS (fun _ _ _ _ h => h) f
    have hxy : y - x ∈ P ^ 2 := by simpa [f] using hy P hbad
    have hyp : y ∈ P := by
      have hw : y - x ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0) hxy
      simpa using P.add_mem hw hx
    have hy2 : y ∉ P ^ 2 := fun h => hx2 (by simpa using (P ^ 2).sub_mem h hxy)
    obtain ⟨J, hj⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hyp)
    have hj0 : J ≠ 0 := by
      intro hj0
      have hy0 : y ∈ (0 : Ideal R) := by
        rw [← mul_zero P, ← hj0, ← hj]
        exact Ideal.subset_span (Set.mem_singleton y)
      have hl : (0 : Ideal R) ≤ P ^ 2 := bot_le
      exact hy2 (hl hy0)
    have hjg : ∀ Q ∈ normalizedFactors J, ∃ a : R, Ideal.span {a} = Q := by
      intro Q hQ
      have hq := prime_of_normalized_factor Q hQ
      apply hgen Q hq
      intro hb
      have hJQ := ((Ideal.mem_normalizedFactors_iff hj0).mp hQ).2
      have hmem : y ∈ P * J := by
        rw [← hj]
        exact Ideal.subset_span (Set.mem_singleton y)
      by_cases he : Q = P
      · subst Q
        apply hy2
        rw [sq]
        exact Ideal.mul_mono_right hJQ hmem
      · have hyq : y ∈ Q := hJQ (Ideal.mul_le_right hmem)
        have hy1 : y - 1 ∈ Q ^ 2 := by simpa [f, he] using hy Q hb
        have hone : (1 : R) ∈ Q := by
          have hs : y - 1 ∈ Q := Ideal.pow_le_self (by decide : 2 ≠ 0) hy1
          simpa using Q.sub_mem hyq hs
        exact (Ideal.isPrime_of_prime hq).ne_top ((Ideal.eq_top_iff_one Q).mpr hone)
    obtain ⟨b, hb⟩ := product _ hjg
    rw [Ideal.prod_normalizedFactors_eq_self hj0] at hb
    have hyb : y ∈ Ideal.span {b} := by
      rw [hb]
      apply Ideal.mul_le_right (I := P)
      rw [← hj]
      exact Ideal.subset_span (Set.mem_singleton y)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hyb
    refine ⟨a, ?_⟩
    change P = Ideal.span {a}
    apply mul_left_cancel₀ hj0
    rw [mul_comm J P, ← hj, ha, ← hb, Ideal.span_singleton_mul_span_singleton]
  · obtain ⟨a, ha⟩ := hgen P (Ideal.prime_of_isPrime hne hP) hbad
    exact ⟨a, ha.symm⟩

theorem of_cofinite_principal
    (h : ∀ᶠ w : HeightOneSpectrum R in cofinite, ∃ x : R, Ideal.span {x} = w.asIdeal) :
    IsPrincipalIdealRing R := by
  let B := {w : HeightOneSpectrum R | ¬ ∃ x : R, Ideal.span {x} = w.asIdeal}
  have hb : B.Finite := h
  let S := (hb.image HeightOneSpectrum.asIdeal).toFinset
  apply outside_finite_set S
  · intro Q hQ
    obtain ⟨w, _, rfl⟩ := (hb.image HeightOneSpectrum.asIdeal).mem_toFinset.mp hQ
    exact Ideal.prime_of_isPrime w.ne_bot w.isPrime
  · intro Q hQ hout
    let w : HeightOneSpectrum R := ⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero⟩
    by_contra hn
    exact hout ((hb.image HeightOneSpectrum.asIdeal).mem_toFinset.mpr ⟨w, hn, rfl⟩)

end SatoTateElliptic.CofinitePrincipal
