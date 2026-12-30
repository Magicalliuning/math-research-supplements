import OneVector
import Cyclotomic

/-!
# Using the cyclotomic twist of the covariant Tate module

Only determinants at the good places are used. At a multiplicative
place a torsion line in the covariant representation with eigenvalue
±q becomes a signed line after the twist.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial
open FontaineMazurTheory FontaineMazurTheory.Elliptic

theorem adjugate_charpoly {R : Type} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.charpoly = A.charpoly := by
  rw [charpoly_fin_two, charpoly_fin_two, adjugate_fin_two]
  simp [trace_fin_two, det_fin_two, add_comm, mul_comm]

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[ℓ]

noncomputable def twistInt (ρ : AutK →* Mat) : AutK →* Mat where
  toFun g := (chi K ℓ g⁻¹).val • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [_root_.mul_inv_rev, map_mul, map_mul, Units.val_mul, smul_mul_assoc,
      mul_smul_comm, mul_comm, mul_smul]

noncomputable def twist (ρ : AutK →* Mat) :
    AutK →* GL (Fin 2) (PadicAlgCl ℓ) :=
  MonoidHom.toHomUnits
    { toFun g := (twistInt ρ g).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))
      map_one' := by simp
      map_mul' g h := by rw [map_mul, Matrix.map_mul] }

theorem twist_continuous {ρ : AutK →* Mat} (hc : Continuous ρ) : Continuous (twist ρ) := by
  have cc : Continuous (fun g : AutK => (chi K ℓ g⁻¹).val) :=
    Units.continuous_val.comp ((chi_continuous ℓ).comp continuous_inv)
  have c : Continuous (fun g => (twist ρ g).val) :=
    (cc.smul hc).matrix_map
      ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val)
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_inv⟩

theorem twist_inverse {ρ : AutK →* Mat} {g : AutK}
    (hdet : (ρ g).det = (chi K ℓ g).val) :
    twistInt ρ g⁻¹ = (ρ g).adjugate := by
  change (chi K ℓ g⁻¹⁻¹).val • ρ g⁻¹ = _
  rw [inv_inv, ← hdet]
  calc
    _ = ((ρ g).det • (1 : Mat)) * ρ g⁻¹ := by rw [smul_mul_assoc, one_mul]
    _ = _ := by rw [← adjugate_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem outside_lies_over {v : Pl} {U : Ideal (𝓞 Ω)} (hov : U.LiesOver v.asIdeal)
    (hl : (ℓ : 𝓞 K) ∉ v.asIdeal) : (ℓ : 𝓞 Ω) ∉ U := by
  intro h
  apply hl
  rw [hov.over]
  exact Ideal.mem_comap.mpr (by rwa [map_natCast])

theorem twist_good {W : WeierstrassCurve K} [W.IsElliptic] {ρ : AutK →* Mat}
    (hr : IsTateRep W ρ) {v : Pl} (good : IsGood W v) (hl : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (U : Ideal (𝓞 Ω)) (hm : U.IsMaximal) (ho : U.LiesOver v.asIdeal) :
    (∀ g ∈ U.inertia AutK, twist ρ g = 1) ∧
    ∀ g : AutK, (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) →
      (twist ρ g⁻¹).val.charpoly = (polynomial W v).map (algebraMap ℚ (PadicAlgCl ℓ)) := by
  obtain ⟨hi, hf⟩ := hr.of_isGood good hl U
  have hu := outside_lies_over ho hl
  constructor
  · intro g hg
    apply Units.ext
    change ((chi K ℓ g⁻¹).val • ρ g).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) = _
    rw [chi_inertia ℓ U hu g⁻¹ (inv_mem hg), hi g hg, one_smul]
    simp
  · intro g h
    have hd := (hf g h).2.trans (chi_power ℓ U hu g _ h).symm
    have hc := (hr.polynomials (algebraMap ℚ (PadicAlgCl ℓ)) ⟨good, hl⟩ U hm ho).2 g h
    change ((twistInt ρ g⁻¹).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).charpoly = _
    rw [twist_inverse hd, charpoly_map, adjugate_charpoly, ← hc,
      cohomology_apply, inv_inv, charpoly_transpose, charpoly_map]

theorem twist_eigen {ρ : AutK →* Mat} {g : AutK} {x : Fin 2 → ℤ_[ℓ]} {a : ℤ}
    (h : ρ g *ᵥ x = ((chi K ℓ g).val * a) • x) :
    (twist ρ g).val *ᵥ (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) ∘ x) =
      (a : PadicAlgCl ℓ) • (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) ∘ x) := by
  let f := algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
  have he : twistInt ρ g *ᵥ x = (a : ℤ_[ℓ]) • x := by
    change ((chi K ℓ g⁻¹).val • ρ g) *ᵥ x = _
    rw [smul_mulVec, h, ← mul_smul, ← mul_assoc, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
  change (twistInt ρ g).map f *ᵥ (f ∘ x) = (a : PadicAlgCl ℓ) • (f ∘ x)
  funext i
  rw [← RingHom.map_mulVec, he]
  simp [f]

end TwoPrime

#print axioms TwoPrime.adjugate_charpoly
#print axioms TwoPrime.twist_continuous
#print axioms TwoPrime.twist_good
#print axioms TwoPrime.twist_eigen
