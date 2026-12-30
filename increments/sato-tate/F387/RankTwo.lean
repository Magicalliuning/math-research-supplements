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

public import F387.RationalFrame
public import SatoTateElliptic.LinearAlgebraBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Law

/-!
# Rank two reduction for the openai/math Sato–Tate law

A single congruence lattice gives full monodromy. The multiplier of
a nonzero alternating two-dimensional form is the determinant.
The normalized Jordan representative has the desired half trace.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open LinearAlgebraBridge MeasureTheory Filter Topology Matrix
open scoped Classical

local notation "G" => GL (Fin 2) ℂ

/-- Real part of half the trace as a function on the actual class space. -/
def classHalf (U : Subgroup G) : C(ConjClasses U, ℝ) where
  toFun := Quotient.lift (s := IsConj.setoid U)
    (fun u : U => u.val.val.trace.re / 2) (by
      intro u v huv
      obtain ⟨k, rfl⟩ := isConj_iff.mp (show IsConj u v from huv)
      change u.val.val.trace.re / 2 =
        (k.val.val * u.val.val * (↑(k.val⁻¹) : Matrix _ _ ℂ)).trace.re / 2
      rw [Matrix.trace_units_conj])
  continuous_toFun := by
    apply (continuous_coinduced_dom (f := (ConjClasses.mk : U → ConjClasses U))).mpr
    have h : Continuous (fun u : U => u.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact (Complex.continuous_re.comp h.matrix_trace).div_const 2

/-- For the real statistic, the two pushforwards in the class law reduce
to a single pushforward of Haar on the group itself. -/
theorem map_classHalf (U : Subgroup G) [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    ((haarProb U).map ConjClasses.mk).map (classHalf U) =
      (haarProb U).map (fun u : U => u.val.val.trace.re / 2) := by
  have : BorelSpace (ConjClasses U) := ⟨rfl⟩
  have hmk : Continuous (ConjClasses.mk : U → ConjClasses U) := continuous_coinduced_rng
  rw [Measure.map_map (classHalf U).continuous.measurable hmk.measurable]
  rfl

/-- The trace of the conjugacy class in the normalization used by the
comparator is the real part of the input trace divided by twice the square root. -/
theorem classAt_half {N U : Subgroup G} {p : ℕ} (hp : 0 < p) {g : G} {u : U}
    (hc : ClassAt N p g u) :
    classHalf U (ConjClasses.mk u) = g.val.trace.re / (2 * Real.sqrt p) := by
  obtain ⟨x, y, hscale, hj, hu⟩ := hc
  obtain ⟨k, hk⟩ := (hu u).mp (isConj_iff.mpr ⟨1, by simp⟩)
  have hut : u.val.val.trace = x.val.val.trace := by
    rw [← hk]
    exact (Matrix.trace_units_conj k.val y.val.val).trans (trace_eq_of_jordan hj).symm
  change u.val.val.trace.re / 2 = _
  rw [hut, ← hscale, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  field_simp

theorem multiplier_eq_det {P A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hskew : Pᵀ = -P) (hnd : P.det ≠ 0) (hs : Aᵀ * P * A = z • P) :
    z = A.det := by
  have hk (i j) : P j i = -P i j := congrFun (congrFun hskew i) j
  have hz (i) : P i i = 0 := by
    have h2 : (2 : ℂ) * P i i = 0 := by linear_combination hk i i
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hne : P 0 1 ≠ 0 := by
    intro he
    exact hnd (by rw [Matrix.det_fin_two, hz, he]; ring)
  apply mul_right_cancel₀ hne
  have h := congrFun (congrFun hs 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hz, hk 0 1,
    Matrix.smul_apply, smul_eq_mul] at h
  rw [Matrix.det_fin_two]
  linear_combination -h

variable {V : View → Galois ℚ →* G} {P : Matrix (Fin 2) (Fin 2) ℂ}
  {M : Subgroup G} {χ : M →* ℂ} {j : View → Galois ℚ →* M}

theorem envelope_kernel (env : Envelope V P M χ j)
    (hskew : Pᵀ = -P) (hnd : P.det ≠ 0)
    (c : View) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (himg : ∀ a b d e : ℤ, ∀ g : G,
      g.val = !![(1 + (ℓ : ℤ) * a : ℂ), ((ℓ : ℤ) * b : ℂ);
                 ((ℓ : ℤ) * d : ℂ), (1 + (ℓ : ℤ) * e : ℂ)] → g ∈ Set.range (V c)) :
    ∀ g, g ∈ charKer χ ↔ g.val.det = 1 := by
  have hM : M = ⊤ := by
    apply overQ_eq_top_of_congruence_lattice env.rational hℓ
    intro a b d e g hg
    obtain ⟨σ, rfl⟩ := himg a b d e g hg
    rw [← env.extends_rep c]
    exact (j c σ).property
  have hχ (x : M) : χ x = x.val.val.det :=
    multiplier_eq_det hskew hnd (env.simil x)
  intro g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hχ x).symm.trans (MonoidHom.mem_ker.mp hx)
  · intro hg
    let x : M := ⟨g, by rw [hM]; exact Subgroup.mem_top g⟩
    exact ⟨x, MonoidHom.mem_ker.mpr ((hχ x).trans hg), rfl⟩

/-- One auxiliary view suffices: its residue characteristic deletes just a
single rational place from an otherwise cofinite trace comparison. -/
theorem away_view (F : Frame ℚ) (c : View) :
    ∀ᶠ v in cofinite, c.ℓ ≠ F.p v := by
  obtain ⟨hi, hr⟩ := rational_norm F
  have hf := (Set.finite_singleton c.ℓ.val).preimage hi.injOn
  apply hf.subset
  intro v hv
  have he : c.ℓ = F.p v := not_not.mp hv
  have hq : (F.q v).Prime := by
    change F.q v ∈ {p : ℕ | p.Prime}
    rw [← hr]
    exact Set.mem_range_self v
  change F.q v = c.ℓ.val
  rw [he]
  exact ((Nat.prime_dvd_prime_iff_eq (F.p v).property hq).mp (F.p_dvd v)).symm

/-- Conditional application of the rank-two Sato–Tate interface. All
arithmetic and measure inputs are explicit, including the two F387 laws. -/
theorem elliptic_of_rank_two (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (dist : Law.Goal canonical)
    {ok : (canonical ℚ).V → Prop}
    (law : HasLaw (canonical ℚ) V ok P)
    (hskew : Pᵀ = -P) (hnd : P.det ≠ 0)
    (c : View) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (himg : ∀ a b d e : ℤ, ∀ g : G,
      g.val = !![(1 + (ℓ : ℤ) * a : ℂ), ((ℓ : ℤ) * b : ℂ);
                 ((ℓ : ℤ) * d : ℂ), (1 + (ℓ : ℤ) * e : ℂ)] → g ∈ Set.range (V c))
    (htr : ∀ᶠ v in cofinite, (V c ((canonical ℚ).frob v)).val.trace.re =
      (ModularityConjecture.WeierstrassCurve.ap E ((canonical ℚ).q v) : ℝ))
    (U : Subgroup G) [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1)
    (hm : ∀ a b : ℝ, a ≤ b →
      ((haarProb U).map (fun u : U => u.val.val.trace.re / 2)).real (Set.Icc a b) =
        SatoTateConjecture.satoTateMeasure a b)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  obtain ⟨hgood, _, M, χ, j, env, _, hall⟩ := law
  have hdet := envelope_kernel env hskew hnd c hℓ himg
  have hmax : IsMaxCompact (charKer χ) U := isMaxCompact_SU2_of_pred hdet hU
  obtain ⟨u, hu⟩ := hall U hmax
  letI := c.alg
  have hd := dist.distributed c.ℓ (j c) _ _ (hu.regular c)
  refine elliptic_of_distributed E hd (classHalf U) ?_ (by rw [map_classHalf U]; exact hm) hab
  filter_upwards [hgood, away_view (canonical ℚ) c, htr] with v hv hne ht
  have hp : ((canonical ℚ).q v).Prime := by
    change (canonical ℚ).q v ∈ {p : ℕ | p.Prime}
    rw [← (rational_norm (canonical ℚ)).2]
    exact Set.mem_range_self v
  have hc := hu.common c v hv hne
  have hρ : (j c ((canonical ℚ).frob v)).val = V c ((canonical ℚ).frob v) :=
    DFunLike.congr_fun (env.extends_rep c) _
  rw [hρ] at hc
  simpa only [Function.comp_apply, ht, SatoTateConjecture.normalisedAp] using
    classAt_half hp.pos hc

end SatoTateElliptic.F387
