import SerreUniformity.Statement
import SerreUniformity.SmallDiscriminants
import Definitions.EllipticCurve.GaloisAction
import Lib.Elliptic.Uniformization
import Lib.Modular.Invariant

/-!
# A direct normalization of the lattice of a CM curve

Start with the periods in the definition of complex multiplication. Normalize
by the second period, correcting the orientation by a sign. Homogeneity of
the Eisenstein sums then gives the j-invariant, without a surjectivity
theorem for j or a choice of a second uniformization of the curve.
-/

open UpperHalfPlane Modular ModularForm Real

namespace SerreUniformity

theorem normalize_periods (L : PeriodPair) :
    ∃ (τ : ℍ) (w : ℂ), w ≠ 0 ∧
      ∀ z : ℂ, w * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
  have hw : L.ω₂ ≠ 0 := by simpa using L.basis.ne_zero 1
  let t := L.ω₁ / L.ω₂
  have ht : t * L.ω₂ = L.ω₁ := div_mul_cancel₀ _ hw
  have hne : t.im ≠ 0 := by
    intro h
    have he : (t.re : ℂ) = t := by apply Complex.ext <;> simp [h]
    have bad := LinearIndependent.pair_iff.mp L.indep (-1) t.re (by
      simp [Complex.real_smul, he, ht])
    exact neg_ne_zero.mpr one_ne_zero bad.1
  have aux (τ : ℍ) (h : (τ : ℂ) * L.ω₂ = L.ω₁ ∨ (τ : ℂ) * L.ω₂ = -L.ω₁) :
      ∀ z : ℂ, L.ω₂ * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
    intro z
    simp only [PeriodPair.mem_lattice, periodPair, mul_one]
    constructor
    · rintro ⟨m, n, eq⟩
      rcases h with h | h
      · refine ⟨m, n, mul_left_cancel₀ hw ?_⟩
        linear_combination eq + (m : ℂ) * h
      · refine ⟨-m, n, mul_left_cancel₀ hw ?_⟩
        push_cast
        linear_combination eq - (m : ℂ) * h
    · rintro ⟨m, n, eq⟩
      rcases h with h | h
      · refine ⟨m, n, ?_⟩
        linear_combination L.ω₂ * eq - (m : ℂ) * h
      · refine ⟨-m, n, ?_⟩
        push_cast
        linear_combination L.ω₂ * eq - (m : ℂ) * h
  rcases lt_or_gt_of_ne hne with h | h
  · let τ : ℍ := ⟨-t, by simpa using h⟩
    exact ⟨τ, _, hw, aux τ (.inr (by change -t * _ = _; rw [neg_mul, ht]))⟩
  · let τ : ℍ := ⟨t, h⟩
    exact ⟨τ, _, hw, aux τ (.inl ht)⟩

theorem j_of_normalized_periods (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : PeriodPair) (hg₂ : L.g₂ = (E.c₄ : ℂ) / 12) (hg₃ : L.g₃ = (E.c₆ : ℂ) / 216)
    (τ : ℍ) (w : ℂ) (hw : w ≠ 0)
    (hm : ∀ z : ℂ, w * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice) :
    jInvariant τ = (E.j : ℂ) := by
  let u : ℂ := 2 * π / w
  have hu : u ≠ 0 := by simp [u, hw]
  have hc₄ : (E.c₄ : ℂ) = u ^ 4 * E₄ τ := by
    rw [PeriodPair.g₂, PeriodPair.G_eq_div_of_mul_mem_iff hw hm, periodPair_G (k := 4) (by decide)] at hg₂
    simp [riemannZeta_four] at hg₂
    rw [← div_left_inj₀ (by norm_num : (12 : ℂ) ≠ 0), ← hg₂]
    dsimp [u, E₄]
    ring
  have hc₆ : (E.c₆ : ℂ) = u ^ 6 * E₆ τ := by
    rw [PeriodPair.g₃, PeriodPair.G_eq_div_of_mul_mem_iff hw hm, periodPair_G (k := 6) (by decide)] at hg₃
    simp [riemannZeta_six] at hg₃
    rw [← div_left_inj₀ (by norm_num : (216 : ℂ) ≠ 0), ← hg₃]
    dsimp [u, E₆]
    ring
  have hd : (E.Δ : ℂ) = u ^ 12 * discriminant τ := by
    have e : (1728 : ℂ) * (E.Δ : ℂ) = (E.c₄ : ℂ) ^ 3 - (E.c₆ : ℂ) ^ 2 := by
      exact_mod_cast E.c_relation
    rw [hc₄, hc₆] at e
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination e / 1728
  rw [WeierstrassCurve.j_eq, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, hc₄, hd, jInvariant]
  field_simp [hu, discriminant_ne_zero τ]

/-- Primitive negative-discriminant equation obtained from a lattice multiplier. -/
theorem quadratic_of_multiplier (τ : ℍ) (α : ℂ) (hα_not_int : ∀ n : ℤ, α ≠ n)
    (hα_tau : ∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice) :
    ∃ a b c : ℤ, 0 < a ∧ Int.gcd a (Int.gcd b c) = 1 ∧
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
      b ^ 2 - 4 * a * c < 0 := by
  have h1_mem : (1 : ℂ) ∈ (periodPair τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨0, 1, by simp [periodPair]⟩
  have hτ_mem : (τ : ℂ) ∈ (periodPair τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨1, 0, by simp [periodPair]⟩
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.1 (hα_tau 1 h1_mem)
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.1 (hα_tau τ hτ_mem)
  simp only [periodPair, mul_one] at hrs hpq
  have hr_ne : r ≠ 0 := by
    intro hr0; subst hr0; exact hα_not_int s (by simpa using hrs.symm)
  have hquad_raw : (r : ℂ) * (τ : ℂ) ^ 2 + ((s - p : ℤ) : ℂ) * (τ : ℂ) + ((-q : ℤ) : ℂ) = 0 := by
    have h1 : α = (r : ℂ) * (τ : ℂ) + (s : ℂ) := by linear_combination -hrs
    have h2 : α * (τ : ℂ) = (p : ℂ) * (τ : ℂ) + (q : ℂ) := by linear_combination -hpq
    push_cast; linear_combination h2 - h1 * (τ : ℂ)
  set A₀ : ℤ := if 0 < r then r else -r
  set B₀ : ℤ := if 0 < r then s - p else -(s - p)
  set C₀ : ℤ := if 0 < r then -q else q
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; split_ifs <;> omega
  have hquad0 : (A₀ : ℂ) * (τ : ℂ) ^ 2 + (B₀ : ℂ) * (τ : ℂ) + (C₀ : ℂ) = 0 := by
    dsimp [A₀, B₀, C₀]; split_ifs
    · exact hquad_raw
    · push_cast at hquad_raw ⊢
      linear_combination -hquad_raw
  set g : ℕ := Int.gcd A₀ (Int.gcd B₀ C₀)
  have hg_pos : 0 < g := by
    have hne : g ≠ 0 := fun h0 => by have := (Int.gcd_eq_zero_iff.1 h0).1; omega
    omega
  obtain ⟨a, ha_eq⟩ := Int.gcd_dvd_left A₀ (Int.gcd B₀ C₀)
  change A₀ = (g : ℤ) * a at ha_eq
  have hgBC : (g : ℤ) ∣ (Int.gcd B₀ C₀ : ℤ) := Int.gcd_dvd_right A₀ (Int.gcd B₀ C₀)
  obtain ⟨b, hb_eq⟩ := hgBC.trans (Int.gcd_dvd_left B₀ C₀)
  obtain ⟨c, hc_eq⟩ := hgBC.trans (Int.gcd_dvd_right B₀ C₀)
  have ha_pos : 0 < a := by
    have hprod : 0 < (g : ℤ) * a := ha_eq ▸ hA₀_pos
    exact pos_of_mul_pos_right hprod (Int.natCast_nonneg g)
  have hprim : Int.gcd a (Int.gcd b c) = 1 := by
    have hmul : g * Int.gcd a (Int.gcd b c) = g := by
      have h1 : Int.gcd B₀ C₀ = g * Int.gcd b c := by
        rw [hb_eq, hc_eq, Int.gcd_mul_left, Int.natAbs_natCast]
      have h2 : Int.gcd A₀ (Int.gcd B₀ C₀) = g * Int.gcd a (Int.gcd b c) := by
        rw [ha_eq, h1, show ((g * Int.gcd b c : ℕ) : ℤ) = (g : ℤ) * (Int.gcd b c : ℤ) by push_cast <;> rfl,
          Int.gcd_mul_left, Int.natAbs_natCast]
      exact h2.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hquad : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 := by
    have h1 : ((g : ℤ) : ℂ) * ((a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ)) = 0 := by
      have hA : (A₀ : ℂ) = ((g : ℤ) : ℂ) * (a : ℂ) := by exact_mod_cast ha_eq
      have hB : (B₀ : ℂ) = ((g : ℤ) : ℂ) * (b : ℂ) := by exact_mod_cast hb_eq
      have hC' : (C₀ : ℂ) = ((g : ℤ) : ℂ) * (c : ℂ) := by exact_mod_cast hc_eq
      linear_combination hquad0 - hA * (τ : ℂ) ^ 2 - hB * (τ : ℂ) - hC'
    have hgC0 : ((g : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show (g : ℤ) ≠ 0 by omega)
    exact (mul_eq_zero.1 h1).resolve_left hgC0
  have hdisc_neg : b ^ 2 - 4 * a * c < 0 := by
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.add_im, Complex.mul_im, sq, Complex.zero_re, Complex.zero_im,
      zero_mul, sub_zero, add_zero] at hre him
    have him_pos : (0 : ℝ) < (τ : ℂ).im := τ.im_pos
    have h2a_re : 2 * (a : ℝ) * (τ : ℂ).re + (b : ℝ) = 0 := by
      have : (2 * (a : ℝ) * (τ : ℂ).re + (b : ℝ)) * (τ : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right him_pos.ne'
    have hdisc_real : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) = -(4 * (a : ℝ) ^ 2 * (τ : ℂ).im ^ 2) := by
      push_cast
      linear_combination -4 * (a : ℝ) * hre + ((b : ℝ) + 2 * (a : ℝ) * (τ : ℂ).re) * h2a_re
    have hneg_real : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
      rw [hdisc_real]
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      exact neg_neg_of_pos (by positivity)
    exact_mod_cast hneg_real
  exact ⟨a, b, c, ha_pos, hprim, hquad, hdisc_neg⟩

/-- From `E.HasComplexMultiplication` over `ℚ`, extract a point `τ : ℍ` with
`jInvariant τ = (E.j : ℂ)` and a primitive positive-definite quadratic equation
`a * τ² + b * τ + c = 0`. -/
theorem exists_primitive_quadratic_of_hasComplexMultiplication
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : E.HasComplexMultiplication) :
    ∃ (τ : ℍ) (a b c : ℤ),
      jInvariant τ = (E.j : ℂ) ∧
      0 < a ∧ Int.gcd a (Int.gcd b c) = 1 ∧
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
      b ^ 2 - 4 * a * c < 0 := by
  obtain ⟨σ, L, hg₂, hg₃, α, hn, hm⟩ := hCM
  have hσ : σ = Rat.castHom ℂ := Subsingleton.elim _ _
  subst σ
  obtain ⟨τ, w, hw, hwL⟩ := normalize_periods L
  have hmul : ∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice := by
    intro z hz
    apply (hwL _).mp
    rw [mul_left_comm]
    exact hm _ ((hwL z).mpr hz)
  obtain ⟨a, b, c, ha, hp, hq, hd⟩ := quadratic_of_multiplier τ α hn hmul
  exact ⟨τ, a, b, c, j_of_normalized_periods E L hg₂ hg₃ τ w hw hwL, ha, hp, hq, hd⟩

#print axioms exists_primitive_quadratic_of_hasComplexMultiplication

end SerreUniformity

namespace SerreUniformity

/-- Pass to the fundamental domain before extracting the form. This avoids
a separate transformation law for the content of a quadratic form. -/
theorem cm_in_fundamental_domain (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hCM : E.HasComplexMultiplication) :
    ∃ (τ : ℍ) (a b c : ℤ), jInvariant τ = (E.j : ℂ) ∧ τ ∈ ModularGroup.fd ∧
      0 < a ∧ Int.gcd a (Int.gcd b c) = 1 ∧
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
      b ^ 2 - 4 * a * c < 0 := by
  obtain ⟨z, _, _, _, hj, _⟩ := exists_primitive_quadratic_of_hasComplexMultiplication E hCM
  obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd z
  let τ := g • z
  have hτ : jInvariant τ = (E.j : ℂ) := (jInvariant_smul g z).trans hj
  obtain ⟨σ, L, hg₂, hg₃, α, hn, hm⟩ := hCM
  have hσ : σ = Rat.castHom ℂ := Subsingleton.elim _ _
  subst σ
  have hjτ : (weierstrassCurve τ).j = jInvariant τ := by
    rw [WeierstrassCurve.j_eq, weierstrassCurve_Δ, weierstrassCurve_c₄, jInvariant, div_eq_inv_mul]
  haveI : (E.baseChange ℂ).IsElliptic := inferInstanceAs (E.map (Rat.castHom ℂ)).IsElliptic
  have hp : (E.baseChange ℂ).IsPeriodPair L := by
    change (E.map (Rat.castHom ℂ)).IsPeriodPair L
    exact ⟨by rw [WeierstrassCurve.map_c₄]; exact hg₂,
      by rw [WeierstrassCurve.map_c₆]; exact hg₃⟩
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (E.baseChange ℂ)
    (hjτ.trans (hτ.trans (E.map_j (Rat.castHom ℂ)).symm))
  obtain ⟨M, hM, hmem⟩ := exists_isPeriodPair hC
  have heq := hM.lattice_eq hp
  have hmul : ∀ v ∈ (periodPair τ).lattice, α * v ∈ (periodPair τ).lattice := by
    intro v hv
    apply (hmem _).mp
    rw [mul_left_comm, heq]
    apply hm
    rw [← heq]
    exact (hmem _).mpr hv
  obtain ⟨a, b, c, ha, hpr, hq, hd⟩ := quadratic_of_multiplier τ α hn hmul
  exact ⟨τ, a, b, c, hτ, hfd, ha, hpr, hq, hd⟩

theorem reduced_coefficients {τ : ℍ} (hfd : τ ∈ ModularGroup.fd)
    {a b c : ℤ} (ha : 0 < a)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0) :
    |b| ≤ a ∧ a ≤ c := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, sq, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_zero, add_zero] at hre him
  have hline : 2 * (a : ℝ) * (τ : ℂ).re + (b : ℝ) = 0 := by
    have : (2 * (a : ℝ) * (τ : ℂ).re + (b : ℝ)) * (τ : ℂ).im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right τ.im_pos.ne'
  have hpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hhalf : |(τ : ℂ).re| ≤ 1 / 2 := hfd.2
  have hab : |(b : ℝ)| ≤ a := by
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hhalf
    constructor <;> nlinarith
  have hnorm : 1 ≤ Complex.normSq (τ : ℂ) := hfd.1
  rw [Complex.normSq_apply] at hnorm
  have hac : (a : ℝ) ≤ c := by
    have he : (a : ℝ) * ((τ : ℂ).re * (τ : ℂ).re + (τ : ℂ).im * (τ : ℂ).im) = c := by
      linear_combination (τ : ℂ).re * hline - hre
    rw [← he]
    exact le_mul_of_one_le_right hpos.le hnorm
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hac⟩

end SerreUniformity

/-!
# From a rational singular-modulus classification to the list formulation

The two arguments of `uniformity_of_classification` are explicit.  The
first has the geometric type used by Sernau's `Theorems.serre_uniformity_rat`,
with the threshold a parameter. The second concerns a modular function
and integral quadratic forms, with no curves or torsion representations.
-/

open UpperHalfPlane Modular
open scoped AddSubgroup Classical

namespace SerreUniformity

/-- The only direction of rational CM classification needed here. -/
def RationalSingularModuli : Prop :=
  ∀ (τ : ℍ) (a b c : ℤ), 0 < a → |b| ≤ a → a ≤ c → Int.gcd a (Int.gcd b c) = 1 →
    (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 →
    b ^ 2 - 4 * a * c < 0 →
    ∀ q : ℚ, jInvariant τ = (q : ℂ) → q ∈ cmJInvariants

theorem listed_of_cm (h : RationalSingularModuli)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : E.HasComplexMultiplication) :
    E.j ∈ cmJInvariants := by
  obtain ⟨τ, a, b, c, hj, hf, ha, hp, hq, hd⟩ := cm_in_fundamental_domain E hCM
  obtain ⟨hb, hc⟩ := reduced_coefficients hf ha hq
  exact h τ a b c ha hb hc hp hq hd E.j hj

theorem uniformity_of_classification (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (classify : RationalSingularModuli) :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p := by
  refine ⟨B, fun E _ hj p hp hB f => ?_⟩
  exact geom E (fun h => hj (listed_of_cm classify E h)) hp hB f

example (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (classify : RationalSingularModuli) : SerreUniformityStatement :=
  uniformity_of_classification B geom classify

#print axioms uniformity_of_classification
end SerreUniformity

#print axioms SerreUniformity.reduced_form_a_eq_one_of_mem_cmDiscriminants
#print axioms SerreUniformity.exists_small_split_witness_of_le_324
