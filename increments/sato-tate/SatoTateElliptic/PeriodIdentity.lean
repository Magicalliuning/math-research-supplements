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

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

/-!
# Recognition of a Weierstrass function from periods and a cubic differential equation

The double pole fixes the scale. Evenness removes the possible simple pole
in the difference, and periodicity makes the resulting entire function
constant. The missing quadratic term in the cubic forces this constant to
vanish. The remaining two terms give the lattice invariants.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.PeriodIdentity

open Filter Topology Module
open scoped Classical

theorem period_pair_of_lattice (M : Submodule ℤ ℂ) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ L : PeriodPair, L.lattice = M := by
  have : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  have : Module.Free ℤ M := ZLattice.module_free ℝ M
  let b := finBasisOfFinrankEq ℤ M (show finrank ℤ M = 2 by
    rw [ZLattice.rank ℝ M, Complex.finrank_real_complex])
  let e := b.ofZLatticeBasis ℝ M
  have he : ![e 0, e 1] = (e : Fin 2 → ℂ) := by
    funext i
    fin_cases i <;> rfl
  let L : PeriodPair := ⟨e 0, e 1, by rw [he]; exact e.linearIndependent⟩
  refine ⟨L, ?_⟩
  have hm : Set.range e = {e 0, e 1} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  change Submodule.span ℤ {e 0, e 1} = M
  rw [← hm]
  exact b.ofZLatticeBasis_span ℝ M

private theorem nonperiod (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z hz hn
  exact fun h => hz ⟨h, hn⟩

theorem wp_leading (L : PeriodPair) :
    Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) := by
  have h : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1) 0 :=
    ((continuousAt_id.pow 2).mul (L.analyticAt_weierstrassPExcept 0).continuousAt).add
      continuousAt_const
  have ht := h.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  rw [ContinuousWithinAt] at ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  simpa [hn] using (L.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem _) z).symm

private theorem remove_even (f : ℂ → ℂ)
    (he : ∀ z, f (-z) = f z)
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z)
    (hl : Tendsto (fun z => z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    ∃ c, Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
  let H (z : ℂ) := z ^ 2 * f z
  have h0 : H 0 = 0 := by simp [H]
  have hdH : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H z :=
    hd.mono fun _ h => (differentiableAt_id.pow 2).mul h
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdH
    (continuousAt_iff_punctured_nhds.mpr (by rw [h0]; exact hl))
  have hz : deriv H 0 = 0 := by
    have h' : HasDerivAt (fun x : ℂ => -x) (-1) 0 := (hasDerivAt_id' _).neg
    have hcomp := (show HasDerivAt H (deriv H 0) (-(0:ℂ)) by
      rw [neg_zero]; exact ha.differentiableAt.hasDerivAt).comp 0 h'
    have hfun : (H ∘ (fun x : ℂ => -x)) = H := by
      funext x
      simp [H, he]
    rw [hfun] at hcomp
    have heq := hcomp.unique ha.differentiableAt.hasDerivAt
    linear_combination -heq / 2
  have hdD : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (dslope H 0) z := by
    filter_upwards [hdH, self_mem_nhdsWithin] with z h hn
    exact (differentiableAt_dslope_of_ne (show z ≠ 0 from hn)).mpr h
  have haD := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdD
    (continuousAt_dslope_same.mpr ha.differentiableAt)
  have hc := continuousAt_dslope_same.mpr haD.differentiableAt
  refine ⟨_, (continuousAt_iff_punctured_nhds.mp hc).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hn
  have hn' : z ≠ 0 := hn
  have hD0 : dslope H 0 0 = 0 := by rw [dslope_same, hz]
  have h1 := sub_smul_dslope_of_zero h0 z
  have h2 := sub_smul_dslope_of_zero hD0 z
  simp only [sub_zero, smul_eq_mul] at h1 h2
  apply mul_left_cancel₀ (pow_ne_zero 2 hn')
  rw [sq, mul_assoc, h2, h1]
  simp [H, sq]

theorem periodic_difference (L : PeriodPair) (f : ℂ → ℂ)
    (he : ∀ z, f (-z) = f z)
    (hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z)
    (hd : ∀ z, z ∉ L.lattice → DifferentiableAt ℂ f z)
    (hl : Tendsto (fun z => z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    ∃ c, ∀ z, z ∉ L.lattice → f z = c := by
  obtain ⟨c, hc⟩ := remove_even f he ((nonperiod L).mono hd) hl
  let F (z : ℂ) := if z ∈ L.lattice then c else f z
  have hpF (z w) (h : w ∈ L.lattice) : F (z + w) = F z := by
    have hm : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right h
    simp only [F, hm, hp z w h]
  have hdF (z : ℂ) (h : z ∉ L.lattice) : DifferentiableAt ℂ F z := by
    apply (hd z h).congr_of_eventuallyEq
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h] with w hw
    exact ite_eq_right (show w ∉ L.lattice from hw)
  have hzero : DifferentiableAt ℂ F 0 := by
    apply AnalyticAt.differentiableAt
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ((nonperiod L).mono hdF) (continuousAt_iff_punctured_nhds.mpr ?_)
    rw [show F 0 = c by simp [F]]
    exact hc.congr' ((nonperiod L).mono fun z hz => (ite_eq_right hz).symm)
  have hall : Differentiable ℂ F := by
    intro z
    by_cases h : z ∈ L.lattice
    · have ha : DifferentiableAt ℂ F (z - z) := by rw [sub_self]; exact hzero
      have hh : DifferentiableAt ℂ (fun w => w - z) z := by fun_prop
      have hb := ha.comp (f := fun w : ℂ => w - z) z hh
      have heq : F ∘ (fun w => w - z) = F := by
        funext w
        exact hpF w (-z) (neg_mem h)
      exact heq ▸ hb
    · exact hdF z h
  refine ⟨F 0, fun z hz => ?_⟩
  have heq := hall.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice F hall.continuous hpF).isBounded z 0
  exact (show F z = f z from ite_eq_right hz).symm.trans heq


private theorem coefficients (L : PeriodPair) {a b c : ℂ}
    (h : ∀ z, z ∉ L.lattice →
      a * L.weierstrassP z ^ 2 + b * L.weierstrassP z + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hs : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ)
      ((continuous_id'.pow 2).tendsto (0 : ℂ)))
  have h₁ := wp_leading L
  have ha : a = 0 := by
    have ht := (((h₁.pow 2).const_mul a).add ((hs.mul h₁).const_mul b)).add
      ((hs.pow 2).const_mul c)
    have he : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (a * 1 ^ 2 + b * (0 * 1) + c * 0 ^ 2)) := by
      refine ht.congr' ?_
      filter_upwards [nonperiod L] with z hz
      linear_combination z ^ 4 * h z hz
    simpa using tendsto_nhds_unique he tendsto_const_nhds
  subst a
  have hb : b = 0 := by
    have ht := (h₁.const_mul b).add (hs.const_mul c)
    have he : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (b * 1 + c * 0)) := by
      refine ht.congr' ?_
      filter_upwards [nonperiod L] with z hz
      linear_combination z ^ 2 * h z hz
    simpa using tendsto_nhds_unique he tendsto_const_nhds
  subst b
  have hc := h _ L.ω₁_div_two_notMem_lattice
  simpa using hc

/-- Identify both lattice invariants from a normalized meromorphic coordinate. -/
theorem recognize (L : PeriodPair) (X : ℂ → ℂ) (a b : ℂ)
    (he : ∀ z, X (-z) = X z)
    (hp : ∀ z w, w ∈ L.lattice → X (z + w) = X z)
    (hd : ∀ z, z ∉ L.lattice → DifferentiableAt ℂ X z)
    (hl : Tendsto (fun z => z ^ 2 * X z) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hc : ∀ z, z ∉ L.lattice → deriv X z ^ 2 = 4 * X z ^ 3 - a * X z - b) :
    L.g₂ = a ∧ L.g₃ = b := by
  let f := fun z => X z - L.weierstrassP z
  have h1 : ∀ z, f (-z) = f z := by intro z; simp only [f, he, L.weierstrassP_neg]
  have h2 : ∀ z w, w ∈ L.lattice → f (z + w) = f z := by
    intro z w hw
    exact congrArg₂ (· - ·) (hp z w hw) (L.weierstrassP_add_coe z ⟨w, hw⟩)
  have h3 : ∀ z, z ∉ L.lattice → DifferentiableAt ℂ f z :=
    fun z hz => (hd z hz).sub (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have h4 : Tendsto (fun z => z ^ 2 * f z) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [f, mul_sub, sub_self] using hl.sub (wp_leading L)
  obtain ⟨c, hdiff⟩ := periodic_difference L f h1 h2 h3 h4
  have hpoly (z : ℂ) (hz : z ∉ L.lattice) :
      12 * c * L.weierstrassP z ^ 2 + (12 * c ^ 2 - a + L.g₂) * L.weierstrassP z +
        (4 * c ^ 3 - a * c - b + L.g₃) = 0 := by
    have hX : X =ᶠ[𝓝 z] fun z => c + L.weierstrassP z := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with y hy
      exact sub_eq_iff_eq_add.mp (hdiff y hy)
    have hX' : deriv X z = L.derivWeierstrassP z := by
      rw [hX.deriv_eq, deriv_const_add, L.deriv_weierstrassP]
    have hcur := hc z hz
    rw [hX', hX.eq_of_nhds] at hcur
    linear_combination L.derivWeierstrassP_sq z hz - hcur
  obtain ⟨h0, ha, hb⟩ := coefficients L hpoly
  have hc0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  subst c
  constructor
  · linear_combination ha
  · linear_combination hb

end SatoTateElliptic.PeriodIdentity
