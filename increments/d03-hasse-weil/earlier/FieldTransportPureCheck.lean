module

public import Mathlib

/-!
# Transport of `WeierstrassCurve.LSeries` across number field isomorphisms

Assuming equality of matching local polynomials, a ring isomorphism between
number fields preserves the L-function and the L-series. The statements below
make this hypothesis explicit as `hloc`.
-/

@[expose] public section

namespace HasseWeilBridge

open NumberField IsDedekindDomain WeierstrassCurve ArithmeticFunction Filter IsLocalRing

section EquivPlaces

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (e : K ≃+* L)

/-- The equivalence of height-one primes induced by a ring equivalence `e : K ≃+* L`. -/
noncomputable def equivSpectrum :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) where
  toFun p :=
    { asIdeal := p.asIdeal.map (RingOfIntegers.mapRingEquiv e).toRingHom
      isPrime := Ideal.map_isPrime_of_equiv (RingOfIntegers.mapRingEquiv e)
      ne_bot := by
        intro h
        apply p.ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : RingOfIntegers.mapRingEquiv e x ∈ (⊥ : Ideal (𝓞 L)) :=
          h ▸ Ideal.mem_map_of_mem _ hx
        rw [Ideal.mem_bot] at hx' ⊢
        exact (RingOfIntegers.mapRingEquiv e).injective (hx'.trans (map_zero _).symm) }
  invFun q :=
    { asIdeal := q.asIdeal.map (RingOfIntegers.mapRingEquiv e.symm).toRingHom
      isPrime := Ideal.map_isPrime_of_equiv (RingOfIntegers.mapRingEquiv e.symm)
      ne_bot := by
        intro h
        apply q.ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : RingOfIntegers.mapRingEquiv e.symm x ∈ (⊥ : Ideal (𝓞 K)) :=
          h ▸ Ideal.mem_map_of_mem _ hx
        rw [Ideal.mem_bot] at hx' ⊢
        exact (RingOfIntegers.mapRingEquiv e.symm).injective (hx'.trans (map_zero _).symm) }
  left_inv p := by
    ext x
    change x ∈ (p.asIdeal.map (RingOfIntegers.mapRingEquiv e).toRingHom).map
      (RingOfIntegers.mapRingEquiv e.symm).toRingHom ↔ x ∈ p.asIdeal
    rw [Ideal.map_map]
    have hcomp : (RingOfIntegers.mapRingEquiv e.symm).toRingHom.comp
        (RingOfIntegers.mapRingEquiv e).toRingHom = RingHom.id (𝓞 K) := by
      ext a
      exact e.symm_apply_apply a.1
    rw [hcomp, Ideal.map_id]
  right_inv q := by
    ext x
    change x ∈ (q.asIdeal.map (RingOfIntegers.mapRingEquiv e.symm).toRingHom).map
      (RingOfIntegers.mapRingEquiv e).toRingHom ↔ x ∈ q.asIdeal
    rw [Ideal.map_map]
    have hcomp : (RingOfIntegers.mapRingEquiv e).toRingHom.comp
        (RingOfIntegers.mapRingEquiv e.symm).toRingHom = RingHom.id (𝓞 L) := by
      ext a
      exact e.apply_symm_apply a.1
    rw [hcomp, Ideal.map_id]

omit [NumberField K] [NumberField L] in
private lemma mem_pow_equivSpectrum_iff (p : HeightOneSpectrum (𝓞 K)) (n : ℕ) (a : 𝓞 K) :
    RingOfIntegers.mapRingEquiv e a ∈ (equivSpectrum e p).asIdeal ^ n ↔ a ∈ p.asIdeal ^ n := by
  change RingOfIntegers.mapRingEquiv e a ∈
      (p.asIdeal.map (RingOfIntegers.mapRingEquiv e).toRingHom) ^ n ↔ a ∈ p.asIdeal ^ n
  rw [← Ideal.map_pow]
  exact ⟨fun h => by
    obtain ⟨b, hb, hab⟩ := (Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective).mp h
    exact (RingOfIntegers.mapRingEquiv e).injective hab ▸ hb,
    fun h => Ideal.mem_map_of_mem _ h⟩

private lemma intValuation_equivSpectrum (p : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    (equivSpectrum e p).intValuation (RingOfIntegers.mapRingEquiv e a) = p.intValuation a := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha' : RingOfIntegers.mapRingEquiv e a ≠ 0 := by
    intro h
    exact ha ((RingOfIntegers.mapRingEquiv e).injective (h.trans (map_zero _).symm))
  have hle : ∀ n : ℕ, (equivSpectrum e p).intValuation (RingOfIntegers.mapRingEquiv e a) ≤
      WithZero.exp (-(n : ℤ)) ↔ p.intValuation a ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      mem_pow_equivSpectrum_iff]
  obtain ⟨m', hm'⟩ := WithZero.ne_zero_iff_exists.mp (HeightOneSpectrum.intValuation_ne_zero p a ha)
  obtain ⟨k', hk'⟩ := WithZero.ne_zero_iff_exists.mp
    (HeightOneSpectrum.intValuation_ne_zero (equivSpectrum e p) (RingOfIntegers.mapRingEquiv e a) ha')
  let m : ℤ := Multiplicative.toAdd m'
  let k : ℤ := Multiplicative.toAdd k'
  have hm : p.intValuation a = WithZero.exp m := hm'.symm
  have hk : (equivSpectrum e p).intValuation (RingOfIntegers.mapRingEquiv e a) = WithZero.exp k := hk'.symm
  have hm0 : m ≤ 0 := by
    have h1 : p.intValuation a ≤ 1 := HeightOneSpectrum.intValuation_le_one p a
    rw [hm, ← WithZero.exp_zero] at h1
    exact WithZero.exp_le_exp.mp h1
  have hk0 : k ≤ 0 := by
    have h1 : (equivSpectrum e p).intValuation (RingOfIntegers.mapRingEquiv e a) ≤ 1 :=
      HeightOneSpectrum.intValuation_le_one _ _
    rw [hk, ← WithZero.exp_zero] at h1
    exact WithZero.exp_le_exp.mp h1
  have hmk : k = m := by
    apply le_antisymm
    · have := (hle (-m).toNat).mpr (by
        rw [hm, Int.toNat_of_nonneg (neg_nonneg.mpr hm0), neg_neg])
      rw [hk, Int.toNat_of_nonneg (neg_nonneg.mpr hm0), neg_neg] at this
      exact WithZero.exp_le_exp.mp this
    · have := (hle (-k).toNat).mp (by
        rw [hk, Int.toNat_of_nonneg (neg_nonneg.mpr hk0), neg_neg])
      rw [hm, Int.toNat_of_nonneg (neg_nonneg.mpr hk0), neg_neg] at this
      exact WithZero.exp_le_exp.mp this
  rw [hm, hk, hmk]

theorem valuation_equivSpectrum (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    (equivSpectrum e p).valuation L (e x) = p.valuation K x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hmap (c : 𝓞 K) : e (algebraMap (𝓞 K) K c) = algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv e c) := rfl
  rw [map_div₀, hmap a, hmap b, map_div₀, map_div₀,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_equivSpectrum, intValuation_equivSpectrum]

/-- Ring equivalence between the local valuation rings `(p.valuation K).integer` and
`((equivSpectrum e p).valuation L).integer`. -/
noncomputable def equivValuationInteger (p : HeightOneSpectrum (𝓞 K)) :
    (p.valuation K).integer ≃+* ((equivSpectrum e p).valuation L).integer where
  toFun x := ⟨e x.1, by rw [Valuation.mem_integer_iff, valuation_equivSpectrum]; exact x.2⟩
  invFun y := ⟨e.symm y.1, by
    have h := y.2
    rw [Valuation.mem_integer_iff, ← e.apply_symm_apply y.1, valuation_equivSpectrum] at h
    exact h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

/-- For any number field `F : Type*` and finite prime `v`, the residue field of
`v.adicCompletionIntegers F` is isomorphic to `𝓞 F ⧸ v.asIdeal`. -/
theorem exists_quotient_equiv_residueField_adicCompletionIntegers
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Nonempty ((𝓞 F ⧸ v.asIdeal) ≃+* ResidueField (v.adicCompletionIntegers F)) := by
  have hK (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
    v.valuedAdicCompletion_eq_valuation' x
  let g : 𝓞 F →+* v.adicCompletionIntegers F :=
    ((algebraMap F (v.adicCompletion F)).comp (algebraMap (𝓞 F) F)).codRestrict _
      fun a => by
        change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) ≤ 1
        rw [hK]
        exact v.valuation_le_one a
  have hsmall : ∀ a ∈ v.asIdeal, g a ∈ maximalIdeal (v.adicCompletionIntegers F) := by
    intro a ha
    refine (Valuation.mem_maximalIdeal_iff _ _).2 ?_
    change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1
    rw [hK]
    exact (v.valuation_lt_one_iff_mem a).2 ha
  have hker : v.asIdeal = RingHom.ker ((residue (v.adicCompletionIntegers F)).comp g) :=
    v.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun a ha => (residue_eq_zero_iff _).2 (hsmall a ha)
  have honto : Function.Surjective ((residue (v.adicCompletionIntegers F)).comp g) := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap F).exists_dist_lt x.1 one_pos
    rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at hk
    have hk_le : v.valuation F k ≤ 1 := by
      have := Valued.v.map_sub_le x.2 hk.le
      rwa [sub_sub_cancel, hK] at this
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk_le 1
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply]
    apply sub_eq_zero.1
    rw [← map_sub, residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).2 ?_
    change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) - x.1) < 1
    have hsplit : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) - x.1 =
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - k) +
          (algebraMap F (v.adicCompletion F) k - x.1) := by
      rw [map_sub]; ring
    rw [hsplit]
    have h1 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - k)) < 1 := by
      rw [hK]; exact ha
    have h2 : Valued.v (algebraMap F (v.adicCompletion F) k - x.1) < 1 := by
      rw [← Valuation.map_neg, neg_sub]; exact hk
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h1 h2)
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective honto)⟩

theorem card_residueField_adicCompletionIntegers_eq_absNorm
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (ResidueField (v.adicCompletionIntegers F)) = Ideal.absNorm v.asIdeal := by
  obtain ⟨eqv⟩ := exists_quotient_equiv_residueField_adicCompletionIntegers v
  rw [← Nat.card_congr eqv.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem card_residueField_adicCompletionIntegers_equivSpectrum (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (ResidueField ((equivSpectrum e p).adicCompletionIntegers L)) =
      Nat.card (ResidueField (p.adicCompletionIntegers K)) := by
  obtain ⟨eqK⟩ := exists_quotient_equiv_residueField_adicCompletionIntegers p
  obtain ⟨eqL⟩ := exists_quotient_equiv_residueField_adicCompletionIntegers (equivSpectrum e p)
  rw [← Nat.card_congr eqL.toEquiv, ← Nat.card_congr eqK.toEquiv]
  exact Nat.card_congr (Ideal.quotientEquiv p.asIdeal (equivSpectrum e p).asIdeal
    (RingOfIntegers.mapRingEquiv e) rfl).symm.toEquiv

theorem localEulerFactor_equivSpectrum (p : HeightOneSpectrum (𝓞 K))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hloc : ((E.map e.toRingHom).baseChange ((equivSpectrum e p).adicCompletion L)).localPolynomial ((equivSpectrum e p).adicCompletionIntegers L) = (E.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K)) :
    ((E.map e.toRingHom).baseChange ((equivSpectrum e p).adicCompletion L)).localEulerFactor
        ((equivSpectrum e p).adicCompletionIntegers L) =
      (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) := by
  simp only [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries,
    hloc, card_residueField_adicCompletionIntegers_equivSpectrum]

/-- Reindexing an `ArithmeticFunction.eulerProduct` along an equivalence `σ : α ≃ β` preserves
the Euler product whenever the local factors converge to `1` pointwise along `cofinite`. -/
theorem eulerProduct_comp_equiv {α β R : Type*} [CommSemiring R] (σ : α ≃ β)
    (f : β → ArithmeticFunction R)
    (hf : ∀ n, ∀ᶠ b in cofinite, f b n = (1 : ArithmeticFunction R) n) :
    eulerProduct (f ∘ σ) = eulerProduct f := by
  classical
  have hg : ∀ n, ∀ᶠ a in cofinite, (f ∘ σ) a n = (1 : ArithmeticFunction R) n := fun n => by
    rw [Filter.eventually_cofinite]
    exact (Filter.eventually_cofinite.mp (hf n)).preimage σ.injective.injOn
  ext n
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp (tendsTo_eulerProduct_of_tendsTo f hf n)
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (tendsTo_eulerProduct_of_tendsTo (f ∘ σ) hg n)
  let t : Finset α := t₁ ∪ s₁.map σ.symm.toEmbedding
  let s : Finset β := t.map σ.toEmbedding
  have ht : t₁ ⊆ t := Finset.subset_union_left
  have hs : s₁ ⊆ s := by
    intro b hb
    rw [Finset.mem_map]
    exact ⟨σ.symm b, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩), σ.apply_symm_apply b⟩
  have hprod : (∏ b ∈ s, f b) = (∏ a ∈ t, (f ∘ σ) a) := by
    simp [s, Finset.prod_map]
  rw [← ht₁ t ht, ← hs₁ s hs, hprod]

private lemma finite_absNorm_le {F : Type*} [Field F] [NumberField F] (B : ℕ) :
    {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ B}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ B} ⊆
      ⋃ m ∈ Finset.Icc 1 B, {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ Ideal.span {(m : 𝓞 F)}} := by
    intro v hv
    have hpos : 1 ≤ Ideal.absNorm v.asIdeal := le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hpos, hv⟩) ?_
    change v.asIdeal ∣ Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 F)}
    rw [Ideal.dvd_span_singleton]
    exact Ideal.absNorm_mem v.asIdeal
  refine Set.Finite.subset ((Finset.Icc 1 B).finite_toSet.biUnion fun m hm => ?_) hsub
  have hm0 : (m : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1)
  exact Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using hm0)

private lemma localPowerSeries_constantCoeff {R F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  rw [WeierstrassCurve.localPowerSeries]
  have hconst : (W.localPolynomial R).coeff 0 = 1 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp
  have hconst_ps : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hconst]
  have hmul := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) (1 : ℤˣ)
    (by simp [hconst_ps])
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, hconst_ps, one_mul, map_one] at hc
  exact hc

theorem lFunction_map_ringEquiv (E : WeierstrassCurve K) [E.IsElliptic]
    (hloc : ∀ p, ((E.map e.toRingHom).baseChange ((equivSpectrum e p).adicCompletion L)).localPolynomial ((equivSpectrum e p).adicCompletionIntegers L) = (E.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K)) :
    (E.map e.toRingHom).LFunction = E.LFunction := by
  classical
  unfold WeierstrassCurve.LFunction
  have hconv : ∀ n, ∀ᶠ q : HeightOneSpectrum (𝓞 L) in cofinite,
      ((E.map e.toRingHom).baseChange (q.adicCompletion L)).localEulerFactor
        (q.adicCompletionIntegers L) n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rw [Filter.eventually_cofinite]
    refine (finite_absNorm_le (F := L) n).subset ?_
    intro q hq
    change Ideal.absNorm q.asIdeal ≤ n
    by_contra hgt
    push Not at hgt
    apply hq
    have hcard : Nat.card (ResidueField (q.adicCompletionIntegers L)) = Ideal.absNorm q.asIdeal :=
      card_residueField_adicCompletionIntegers_eq_absNorm q
    have h1lt : 1 < Nat.card (ResidueField (q.adicCompletionIntegers L)) :=
      hcard ▸ NumberField.HeightOneSpectrum.one_lt_absNorm q
    rcases n with _ | _ | n
    · simp [WeierstrassCurve.localEulerFactor]
    · simp [WeierstrassCurve.localEulerFactor, localPowerSeries_constantCoeff]
    · rw [WeierstrassCurve.localEulerFactor, ofPowerSeries_apply h1lt,
        ArithmeticFunction.one_apply_ne (by omega)]
      rw [Function.extend_apply', Pi.zero_apply]
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · have hle : Nat.card (ResidueField (q.adicCompletionIntegers L)) ≤
            Nat.card (ResidueField (q.adicCompletionIntegers L)) ^ (k + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero k) _
        omega
  rw [← eulerProduct_comp_equiv (equivSpectrum e) _ hconv]
  congr 1
  funext p
  exact localEulerFactor_equivSpectrum e p E (hloc p)

theorem lSeries_map_ringEquiv (E : WeierstrassCurve K) [E.IsElliptic]
    (hloc : ∀ p, ((E.map e.toRingHom).baseChange ((equivSpectrum e p).adicCompletion L)).localPolynomial ((equivSpectrum e p).adicCompletionIntegers L) = (E.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K)) :
    (E.map e.toRingHom).LSeries = E.LSeries := by
  funext s
  unfold WeierstrassCurve.LSeries
  rw [lFunction_map_ringEquiv e E hloc]

end EquivPlaces

end HasseWeilBridge

#print axioms HasseWeilBridge.equivSpectrum
#print axioms HasseWeilBridge.valuation_equivSpectrum
#print axioms HasseWeilBridge.card_residueField_adicCompletionIntegers_eq_absNorm
#print axioms HasseWeilBridge.lSeries_map_ringEquiv
