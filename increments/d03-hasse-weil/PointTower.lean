import Tate

/-!
# From a division tower to a vector in a fixed integral Tate basis

Use compactness of compatible residue classes in the existing gln
Tate-basis library. There is no hypothesis of a basis adapted to the line.
-/

namespace TwoPrime
open scoped Classical

open NumberField IsDedekindDomain Matrix Polynomial Map
open FontaineMazurTheory FontaineMazurTheory.Elliptic

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem nonzero_tower {A : Type} [AddCommGroup A]
    (hcard : Nat.card {x : A // ℓ • x = 0} = ℓ)
    (hdiv : Function.Surjective fun x : A => ℓ • x) :
    ∃ t : ℕ → A, t 0 = 0 ∧ t 1 ≠ 0 ∧ ∀ n : ℕ, ℓ • t (n + 1) = t n := by
  classical
  have hn : 1 < Nat.card {x : A // ℓ • x = 0} := hcard.symm ▸ (Fact.out : ℓ.Prime).one_lt
  have : Finite {x : A // ℓ • x = 0} := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨u, v, hne⟩ := nontrivial_iff.mp (Finite.one_lt_card_iff_nontrivial.mp hn)
  let p := u.val - v.val
  have hp : p ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.mp e))
  have h0 : ℓ • p = 0 := by rw [show p = u.val - v.val from rfl, smul_sub, u.property,
    v.property, sub_zero]
  choose f hf using hdiv
  let t : ℕ → A := fun n => Nat.casesOn n 0 (fun k => f^[k] p)
  refine ⟨t, rfl, hp, ?_⟩
  rintro (_ | n)
  · exact h0
  · change ℓ • f^[n+1] p = f^[n] p
    rw [Function.iterate_succ_apply']
    exact hf _

omit [Fact ℓ.Prime] in
theorem tower_torsion {A : Type} [AddCommGroup A] {t : ℕ → A} (h0 : t 0 = 0)
    (ht : ∀ n, ℓ • t (n+1) = t n) (n : ℕ) : ℓ ^ n • t n = 0 := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [pow_succ, mul_smul, ht, ih]

theorem coordinates_of_tower {A : Type} [AddCommGroup A]
    {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ A} (hb : Inputs.IsTateBasis b)
    (card : ∀ n : ℕ, Nat.card {P : A // ℓ ^ n • P = 0} = (ℓ ^ n) ^ 2)
    {t : ℕ → A} (h0 : t 0 = 0) (ht : ∀ n, ℓ • t (n+1) = t n) :
    ∃ x, ∀ n, b n x = t n := by
  apply Local.Periods.Tate.exists_forall_residues (p := fun n x => b n x = t n)
  · exact fun _ _ _ e => (hb.eq_iff.mpr e).symm.trans
  · intro n x e
    rw [← hb.succ, e, ht]
  · exact fun n => hb.exists_eq card (tower_torsion h0 ht n)

theorem coordinate_ext {A : Type} [AddCommGroup A]
    {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ A} (hb : Inputs.IsTateBasis b)
    {x y : Fin 2 → ℤ_[ℓ]} (h : ∀ n, b n x = b n y) : x = y :=
  funext fun i => PadicInt.ext_of_toZModPow.mp fun n => hb.eq_iff.mp (h n) i

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)

theorem vector_of_tower {W : WeierstrassCurve K} [W.IsElliptic]
    {ρ : AutK →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hr : IsTateRep W ρ)
    (U : Ideal (𝓞 Ω)) (g : AutK) (q : ℕ) (a : ℤ)
    {t : ℕ → Pt W Ω} (h0 : t 0 = 0) (hn : t 1 ≠ 0)
    (ht : ∀ n, ℓ • t (n+1) = t n)
    (hi : ∀ σ ∈ U.inertia AutK, ∀ n, ptMap W (σ : Ω →ₐ[K] Ω) (t n) = t n)
    (hf : ∀ n, ptMap W (g : Ω →ₐ[K] Ω) (t n) = ((q : ℤ) * a) • t n) :
    ∃ x : Fin 2 → ℤ_[ℓ], x ≠ 0 ∧ (∀ σ ∈ U.inertia AutK, ρ σ *ᵥ x = x) ∧
      ρ g *ᵥ x = ((q : ℤ_[ℓ]) * a) • x := by
  obtain ⟨b, hb, act⟩ := hr
  obtain ⟨x, hx⟩ := coordinates_of_tower hb (card_torsion_pow ℓ W) h0 ht
  refine ⟨x, fun e => hn (by rw [← hx, e, map_zero]), fun σ hs => ?_, ?_⟩
  · exact coordinate_ext hb fun n => by rw [← act, hx, hi σ hs]
  · apply coordinate_ext hb
    intro n
    rw [← act, hx, hf]
    have e : ((q : ℤ_[ℓ]) * a) • x = ((q : ℤ) * a) • x := by
      rw [← Int.cast_smul_eq_zsmul ℤ_[ℓ]]
      push_cast
      rfl
    rw [e, map_zsmul, hx]

end TwoPrime

#print axioms TwoPrime.nonzero_tower
#print axioms TwoPrime.coordinates_of_tower
#print axioms TwoPrime.vector_of_tower
