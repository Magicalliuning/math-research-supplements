import BakerHeegnerStark.ModularForms.ModularPolynomial.Basic
import SerreUniformity.AutomaticGraphs

/-!
# Specializing the monic integral modular polynomial input

The product formula is the one in Frankie Wang's BakerHeegnerStark.
Only the triple (1,0,n) is needed. For prime n the full index set has
at most n+1 terms.
-/

open Polynomial UpperHalfPlane BakerHeegnerStark
open scoped Polynomial.Bivariate
namespace SerreUniformity

theorem prime_triples_card {p : ℕ} (hp : p.Prime) :
    (cyclicSublatticeTriples p).card ≤ p + 1 := by
  let T := (Finset.range p).image (fun b => (1, b, p))
  have hs : cyclicSublatticeTriples p ⊆ insert (p, 0, 1) T := by
    rintro ⟨a, b, d⟩ ht
    obtain ⟨had, hb, _⟩ := (mem_cyclicSublatticeTriples hp.pos).mp ht
    change a * d = p at had
    change b < d at hb
    have hav : a ∣ p := ⟨d, had.symm⟩
    rcases (Nat.dvd_prime hp).mp hav with rfl | rfl
    · rw [one_mul] at had
      subst d
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩)
    · have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (had.trans (mul_one _).symm)
      subst d
      have : b = 0 := by omega
      subst b
      exact Finset.mem_insert_self _ _
  have hT : T.card ≤ p := Finset.card_image_le.trans (Finset.card_range p).le
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by omega))

def MonicModularPolynomials : Prop :=
  ∀ n : ℕ, 0 < n → ∃ P : ℤ[X][Y], P.Monic ∧
    P.natDegree = (cyclicSublatticeTriples n).card ∧
    (∀ τ : ℍ, aevalAeval (C (Modular.jInvariant τ)) X P =
      ∏ t ∈ cyclicSublatticeTriples n, (X - C (Modular.jInvariant (cyclicSublatticePoint t τ)))) ∧
    (¬ IsSquare n → IsUnit (aevalAeval (X : ℤ[X]) X P).leadingCoeff)

theorem bounded_equations_of_monic (input : MonicModularPolynomials) : BoundedEquations := by
  intro n hn
  obtain ⟨P, hm, hd, hfac, hu⟩ := input n hn
  refine ⟨P, hm, ?_, ?_, fun hp => hd.le.trans (prime_triples_card hp)⟩
  · intro ns
    have he : (aevalAeval (X : ℤ[X]) X : ℤ[X][Y] →ₐ[ℤ] ℤ[X]).toRingHom =
        evalRingHom X := by ext <;> simp
    change IsUnit ((evalRingHom X) P).leadingCoeff
    rw [← he]
    exact hu ns
  · intro τ
    have mem : (1, 0, n) ∈ cyclicSublatticeTriples n := by
      rw [mem_cyclicSublatticeTriples hn]
      simpa using hn
    have he : (aevalAeval (C (Modular.jInvariant τ)) X : ℤ[X][Y] →ₐ[ℤ] ℂ[X]).toRingHom =
        Polynomial.mapRingHom (aeval (Modular.jInvariant τ)).toRingHom := by
      ext <;> simp
    rw [eval₂_eq_eval_map]
    rw [← show aevalAeval (C (Modular.jInvariant τ)) X P =
        P.map (aeval (Modular.jInvariant τ)).toRingHom from DFunLike.congr_fun he P]
    rw [hfac, eval_prod]
    apply Finset.prod_eq_zero mem
    simp [cyclicSublatticePoint]

#print axioms bounded_equations_of_monic
end SerreUniformity
