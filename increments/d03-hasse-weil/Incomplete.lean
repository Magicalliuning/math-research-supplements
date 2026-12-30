import Good

/-!
# Meromorphic continuation needs only good Frobenius polynomials

The global input is the actual proposition HasseWeilWithTrueFactors.
There is no hypothesis about local representations at the bad places.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial Complex FontaineMazurTheory

/-- Delete finitely many Euler factors from a nonzero convergent product. -/
theorem delete_finite {ι : Type*} (T : Finset ι) (r : ι → ℂ) {y : ℂ}
    (h : HasProd (fun i => (r i)⁻¹) y) (hy : y ≠ 0) :
    HasProd (fun i : {i // i ∉ T} => (r i.val)⁻¹) (y * ∏ i ∈ T, r i) := by
  classical
  have hne (i : ι) : r i ≠ 0 := by
    intro e
    exact hy (h.unique (hasProd_zero_of_exists_eq_zero ⟨i, by simp [e]⟩))
  have ht : HasProd ((T : Set ι).mulIndicator r) (∏ i ∈ T, r i) :=
    hasProd_subtype_iff_mulIndicator.mp (T.hasProd r)
  change HasProd ((fun i => (r i)⁻¹) ∘ ((↑) : {i // i ∉ T} → ι)) _
  apply hasProd_subtype_iff_mulIndicator.mpr
  refine (h.mul ht).congr_fun fun i => ?_
  let U : Set ι := {x | x ∉ T}
  change U.mulIndicator (fun j => (r j)⁻¹) i = (r i)⁻¹ * (T : Set ι).mulIndicator r i
  by_cases hi : i ∈ T
  · have hn : i ∉ U := fun h => h hi
    rw [Set.mulIndicator_of_notMem hn, Set.mulIndicator_of_mem (show i ∈ (T : Set ι) from hi),
      inv_mul_cancel₀ (hne i)]
  · rw [Set.mulIndicator_of_mem (show i ∈ U from hi),
      Set.mulIndicator_of_notMem (show i ∉ (T : Set ι) from hi), mul_one]

/-- Strip the auxiliary polynomial and gamma factors from a nonzero product. -/
theorem bare_product (p N : ℝ) (hp : 1 < p) (hn : 0 < N) (μ : Multiset ℕ)
    (β : Multiset ℂ) (hb : ∀ a ∈ β, ‖a‖ ≤ 1) (ξ : ℂ → ℂ)
    (hξ : Differentiable ℂ ξ) (hz : ∀ s : ℂ, ξ s = 0 → s.re = 1/2)
    {ι : Type*} (r : ι → ℂ → ℂ)
    (he : ∀ s : ℂ, 1 < s.re → ∃ y : ℂ, HasProd (fun i => (r i (s + 1/2))⁻¹) y ∧
      ξ s = (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod *
        (β.map fun a => (1 - a * (p : ℂ) ^ (-s))⁻¹).prod * y) :
    ∃ Y : ℂ → ℂ, Differentiable ℂ Y ∧ ∀ z : ℂ, 3/2 < z.re →
      HasProd (fun i => (r i z)⁻¹) (Y z) ∧ Y z ≠ 0 := by
  obtain ⟨B, hB⟩ := beta_polynomial p hp β hb
  let u (z : ℂ) := exp (-z * (Real.log p : ℂ))
  let f (z : ℂ) := ∏' i, (r i z)⁻¹
  have hcomp (s : ℂ) (hs : 1 < s.re) :
      B.eval (u (s + 1/2)) * ξ s =
        (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod *
          ((1 : ℂ[X]).eval (u (s + 1/2)) * f (s + 1/2)) := by
    obtain ⟨y, hy, e⟩ := he s hs
    have hf : f (s + 1/2) = y := hy.tprod_eq
    rw [hf, eval_one, one_mul, e]
    unfold u
    linear_combination
      ((N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod * y) *
        hB s hs
  obtain ⟨A, hA, _, ha⟩ := strip_completion f u 1 B N hn μ ξ hξ hz hcomp
  have db : Differentiable ℂ (fun z => B.eval (u z)) :=
    B.differentiable.comp ((differentiable_id.neg.mul_const (Real.log p : ℂ)).cexp)
  refine ⟨fun z => B.eval (u z) * A z, db.mul hA, fun z h => ?_⟩
  let s := z - 1/2
  have hs : 1 < s.re := by
    simp only [s, sub_re, div_ofNat_re, one_re]
    linarith
  obtain ⟨y, hy, e⟩ := he s hs
  rw [show s + 1/2 = z from sub_add_cancel _ _] at hy
  have eq := ha z h
  rw [eval_one, one_mul, show f z = y from hy.tprod_eq] at eq
  dsimp only
  rw [← eq]
  refine ⟨hy, fun h0 => ?_⟩
  rw [h0, mul_zero] at e
  linarith [hz s e]

theorem root_product_diff (q : ℕ) (hq : q ≠ 0) (M : Multiset ℂ) :
    Differentiable ℂ (fun z : ℂ => (M.map fun a => 1 - a * (q : ℂ) ^ (-z)).prod) := by
  induction M using Multiset.induction with
  | empty => simp [differentiable_const]
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((differentiable_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hq : (q : ℂ) ≠ 0))).const_mul a).const_sub 1).mul ih

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Place" => HeightOneSpectrum (𝓞 F)
variable {w : HeightOneSpectrum (𝓞 F) → ℂ → ℂ}

/-- No comparison at any exceptional place is necessary here. -/
theorem GoodData.incomplete (d : GoodData F ℓ w) (hw : HasseWeilWithTrueFactors) :
    ∃ (T : Finset Place) (G : ℂ → ℂ), Differentiable ℂ G ∧
      ∀ z : ℂ, 3/2 < z.re → HasProd (fun v : {v // v ∉ T} => (w v.val z)⁻¹) (G z) := by
  classical
  obtain ⟨Q, β, μ, N, m, ε, ξ, hQ, hb, _, hN, _, hξ, hprod, _, hz, hodd, _⟩ :=
    hw F ℚ ℓ (algebraMap ℚ (PadicAlgCl ℓ)) d.ι 1 2 d.ρ d.S d.P d.cont d.unram d.integral
      (by simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using d.pure)
  have hm := hodd (⟨0, rfl⟩ : Odd 1)
  subst m
  let r (v : Place) (z : ℂ) := if (ℓ : 𝓞 F) ∈ v.asIdeal then (1 : ℂ)
    else (((Q v).map d.ι).roots.map fun a => 1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod
  have rd (v : Place) : Differentiable ℂ (r v) := by
    by_cases h : (ℓ : 𝓞 F) ∈ v.asIdeal
    · simpa only [r, ite_eq_left h] using (differentiable_const (𝕜 := ℂ) (E := ℂ) (1 : ℂ))
    · simpa only [r, ite_eq_right h] using root_product_diff _ (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
        ((Q v).map d.ι).roots
  have hp : 1 < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hbare : ∃ Y : ℂ → ℂ, Differentiable ℂ Y ∧ ∀ z : ℂ, 3/2 < z.re →
      HasProd (fun v => (r v z)⁻¹) (Y z) ∧ Y z ≠ 0 := by
    apply bare_product ℓ N hp (Nat.cast_pos.mpr hN) μ β hb.2 ξ hξ hz r
    intro s hs
    obtain ⟨y, hy, he⟩ := hprod s hs
    refine ⟨y, ?_, by simpa only [pow_zero, one_mul, Complex.ofReal_natCast] using he⟩
    let V : Set Place := {v | (ℓ : 𝓞 F) ∉ v.asIdeal}
    let a (v : Place) := (((Q v).map d.ι).roots.map fun b =>
      (1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(((1 : ℕ) : ℂ) / 2) - s))⁻¹).prod
    have ht : HasProd (V.mulIndicator a) y := hasProd_subtype_iff_mulIndicator.mp hy
    refine ht.congr_fun fun v => ?_
    by_cases hv : (ℓ : 𝓞 F) ∈ v.asIdeal
    · simp [r, hv, V, Set.mulIndicator]
    · have e : -(((1 : ℕ) : ℂ)/2) - s = -(s + 1/2) := by push_cast; ring
      rw [Set.mulIndicator_of_mem (show v ∈ V from hv)]
      unfold r a
      rw [ite_eq_right hv, Multiset.prod_map_inv, e]
  obtain ⟨Y, dY, hY⟩ := hbare
  have ht : {v : Place | (ℓ : 𝓞 F) ∈ v.asIdeal}.Finite := by
    simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (by
      simpa using (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : 𝓞 F) ≠ 0))
  let T := d.S ∪ ht.toFinset
  have dt : Differentiable ℂ (fun z => ∏ v ∈ T, r v z) :=
    .fun_finsetProd fun v _ => rd v
  refine ⟨T, fun z => Y z * ∏ v ∈ T, r v z, dY.mul dt, fun z h => ?_⟩
  obtain ⟨hy, ny⟩ := hY z h
  refine (delete_finite T (fun v => r v z) hy ny).congr_fun fun v => ?_
  have hh := v.property
  simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at hh
  rw [d.factor_at_good v.val hh.1 (Q v.val) (hQ v.val) z]
  unfold r
  rw [ite_eq_right hh.2, Multiset.prod_map_inv]

/-- One pure system and the convergent Euler product suffice for the
meromorphic question. No restriction on the roots at the omitted places. -/
theorem meromorphic_of_good {W : WeierstrassCurve F}
    (hw : HasseWeilWithTrueFactors) (d : GoodData F ℓ w)
    (dw : ∀ v, Differentiable ℂ (w v))
    (he : ∀ z : ℂ, 3/2 < z.re → HasProd (fun v => (w v z)⁻¹) (W.LSeries z)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  obtain ⟨T, G, dg, h⟩ := d.incomplete hw
  have dt : Differentiable ℂ (fun z => ∏ v ∈ T, w v z) :=
    .fun_finsetProd fun v _ => dw v
  refine ⟨fun z => (∏ v ∈ T, w v z)⁻¹ * G z,
    fun z => (dt.analyticAt z).meromorphicAt.inv.mul (dg.analyticAt z).meromorphicAt, ?_⟩
  intro z hz
  have hprod := ((T.hasProd (fun v => (w v z)⁻¹)).mul_compl (h z hz)).unique (he z hz)
  rw [Finset.prod_inv_distrib] at hprod
  exact hprod

end TwoPrime

#print axioms TwoPrime.delete_finite
#print axioms TwoPrime.bare_product
#print axioms TwoPrime.GoodData.incomplete
#print axioms TwoPrime.meromorphic_of_good
