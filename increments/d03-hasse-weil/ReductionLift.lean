import PointTower
import NodeAction

/-!
# Frobenius on prime-to-residue-characteristic torsion in E₀

The reduction map, torsion-free kernel at such primes and integrality
lemmas are from constantterm/gln, AbelianVarieties/EllipticCurves.
The local-ring comparison follows the argument of its GoodReduction.lean.
We compare the Galois image with a *known* member of E₀ by coordinates,
so no assertion about extending the reduction map to all points is needed.
-/

namespace TwoPrime
open scoped Classical

open Map IsLocalRing NumberField IsDedekindDomain WeierstrassCurve
open FontaineMazurTheory FontaineMazurTheory.Elliptic

variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)
variable {A : ValuationSubring (AlgebraicClosure K)}

theorem local_inclusion (above : IsOver (K := K) R A) :
    ∃ f : R →+* A, IsLocalHom f ∧ (algebraMap A Ω).comp f =
      (algebraMap K Ω).comp (algebraMap R K) := by
  let f := ((algebraMap K Ω).comp (algebraMap R K)).codRestrict A
    (fun r => (above _).mpr ⟨r, rfl⟩)
  refine ⟨f, ⟨fun r hr => ?_⟩, rfl⟩
  obtain ⟨x, hx⟩ := hr.exists_right_inv
  have e : algebraMap K Ω (algebraMap R K r) * x = 1 := congrArg Subtype.val hx
  obtain ⟨s, hs⟩ := (above (algebraMap R K r)⁻¹).mp (by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right e]
    exact x.property)
  exact IsUnit.of_mul_eq_one s (IsFractionRing.injective R K (by
    rw [_root_.map_mul, hs, _root_.map_one, mul_inv_cancel₀]
    intro h
    simp [h] at e))

/-- Coordinates of nonzero torsion reduce to affine coordinates. -/
theorem reduction_coordinates {k : Type} [Field k] [Algebra k (ResidueField A)]
    (V : WeierstrassCurve A) (W : WeierstrassCurve Ω) [W.IsElliptic]
    [W.IsIntegral A.valuation.integer] (V₀ : WeierstrassCurve k)
    (gen : V.baseChange Ω = W) (sp : V.map (residue A) = V₀.baseChange (ResidueField A)) :
    ∃ red : E₀ W A.valuation →+ Pt V₀ (ResidueField A), ∀ (m : ℕ), A.valuation m = 1 →
      ∀ P : E₀ W A.valuation, m • P = 0 → P ≠ 0 →
        red P ≠ 0 ∧ ∃ x y : A, xc P.val = (x : Ω) ∧ yc P.val = (y : Ω) ∧
          xc (red P) = residue A x ∧ yc (red P) = residue A y := by
  subst W
  have : HenselianLocalRing A := by rw [← A.valuationSubring_valuation]; infer_instance
  have ints : A.valuation.Integers A :=
    ⟨Subtype.val_injective, A.valuation_le_one, fun x hx => ⟨⟨x, A.mem_of_valuation_le_one x hx⟩, rfl⟩⟩
  obtain ⟨red, _, kernel, coord⟩ := exists_red V ints (residue A) residue_surjective sp
  refine ⟨red, fun m hm P hP hn => ?_⟩
  have out : P.val ∉ E₁ (V.baseChange Ω) A.valuation :=
    fun h => hn (Subtype.ext (eq_zero_of_mem_E₁ A.valuation hm h (congrArg Subtype.val hP)))
  have hne := mt (kernel P).mp out
  have hx := ((not_mem_E₁ A.valuation).mp out).2
  let x : A := ⟨_, A.mem_of_valuation_le_one _ hx⟩
  let y : A := ⟨_, A.mem_of_valuation_le_one _ (yCoord_mem_integer A.valuation hx)⟩
  exact ⟨hne, x, y, rfl, rfl, coord P x y hne rfl rfl⟩

theorem near_power {g : AutK} {q : ℕ} (h : ActsAsPower A g q)
    (x y : A) (he : residue A y = residue A x ^ q) :
    A.valuation (g x - y) < 1 := by
  have hy : A.valuation ((x : Ω)^q - y) < 1 := by
    rw [← _root_.map_pow, eq_comm, ← sub_eq_zero, ← _root_.map_sub,
      residue_eq_zero_iff, A.valuation_lt_one_iff] at he
    exact he
  simpa using A.valuation.map_add_lt (h x x.property) hy

theorem frob_on_E₀ [IsLocalRing R] [Finite (ResidueField R)]
    (V : WeierstrassCurve R) [(V.baseChange K).IsElliptic]
    [((V.baseChange K).baseChange Ω).IsIntegral A.valuation.integer] (above : IsOver (K := K) R A)
    (δ : ℤ) (hd : |δ| = 1) (hΔ : (V.map (residue R)).Δ = 0)
    (he : lpoly (V.map (residue R)) = 1 - Polynomial.C δ * Polynomial.X)
    (g : AutK) (hg : ActsAsPower A g (Nat.card (ResidueField R)))
    (m : ℕ) (hm : A.valuation m = 1)
    (P : E₀ ((V.baseChange K).baseChange Ω) A.valuation) (hP : m • P = 0) :
    ptMap (V.baseChange K) g.toAlgHom P.val =
      ((Nat.card (ResidueField R) : ℤ) * δ) • P.val := by
  classical
  by_cases hp : P = 0
  · subst P
    simp
  obtain ⟨f, hf, hfg⟩ := local_inclusion above
  let := (ResidueField.map f).toAlgebra
  let := Fintype.ofFinite (ResidueField R)
  have : IsAlgClosed (ResidueField A) := by rw [← A.valuationSubring_valuation]; infer_instance
  let φ := FiniteField.frobeniusAlgHom (ResidueField R) (ResidueField A)
  let V₀ := V.map (residue R)
  let k : ℤ := (Nat.card (ResidueField R) : ℤ) * δ
  let Q := k • P
  obtain ⟨red, spec⟩ := reduction_coordinates (V.map f) ((V.baseChange K).baseChange Ω)
    V₀ (congrArg V.map hfg) rfl
  obtain ⟨hr, x, y, hx, hy, hxr, hyr⟩ := spec m hm P hP hp
  have hfr : ptMap V₀ φ (red P) ≠ 0 := (map_ne_zero_iff _ (ptMap_injective _)).mpr hr
  have eq : ptMap V₀ φ (red P) = red Q := by
    rw [show Q = k • P from rfl, map_zsmul]
    exact frob_singular V₀ hΔ δ hd he (red P) _ hr hfr (xCoord_ptMap _ _) (yCoord_ptMap _ _)
  have hQ : m • Q = 0 := by rw [show Q = k • P from rfl, smul_comm, hP, smul_zero]
  have hq : Q ≠ 0 := fun h => hfr (by rw [eq, h, map_zero])
  obtain ⟨_, x', y', hx', hy', hxr', hyr'⟩ := spec m hm Q hQ hq
  have hφ (a : ResidueField A) : φ a = a ^ Nat.card (ResidueField R) := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have nearx : A.valuation (g x - x') < 1 := near_power hg x x' (by
    rw [← hxr', ← hxr, ← eq, xCoord_ptMap, hφ])
  have neary : A.valuation (g y - y') < 1 := near_power hg y y' (by
    rw [← hyr', ← hyr, ← eq, yCoord_ptMap, hφ])
  let Z := ptMap (V.baseChange K) g.toAlgHom P.val
  have hxZ : xc Z = g x := by unfold Z; rw [xCoord_ptMap, hx]; rfl
  have hyZ : yc Z = g y := by unfold Z; rw [yCoord_ptMap, hy]; rfl
  have zn : Z ≠ 0 := (map_ne_zero_iff _ (ptMap_injective _)).mpr (fun h => hp (Subtype.ext h))
  have zint : xc Z ∈ A.valuation.integer := by
    rw [hxZ]
    have hle := A.valuation.map_add_le nearx.le (A.valuation_le_one x')
    rw [sub_add_cancel] at hle
    exact hle
  have hqout : Q.val ∉ E₁ _ A.valuation := (not_mem_E₁ _).mpr
    ⟨fun h => hq (Subtype.ext h), by rw [hx']; exact A.valuation_le_one x'⟩
  have hsub : Z - Q.val ∈ E₁ _ A.valuation :=
    sub_mem_E₁ _ ((not_mem_E₁ _).mpr ⟨zn, zint⟩) hqout Q.property
      (by rw [hxZ, hx']; exact nearx) (by rw [hyZ, hy']; exact neary)
  change Z = Q.val
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_E₁ A.valuation hm hsub
  have hZ : m • Z = 0 := by
    unfold Z
    rw [← map_nsmul, show m • P.val = 0 from congrArg Subtype.val hP, map_zero]
  rw [nsmul_sub, hZ, show m • Q.val = 0 from congrArg Subtype.val hQ, sub_zero]

end TwoPrime

#print axioms TwoPrime.local_inclusion
#print axioms TwoPrime.reduction_coordinates
#print axioms TwoPrime.frob_on_E₀
