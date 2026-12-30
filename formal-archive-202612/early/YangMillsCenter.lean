import YangMillsWilsonTransfer

namespace YangMillsCenter
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def factor (z : g.image) (i : Axis) (c : ZMod l.val) (e : Site l × Axis) : g.image :=
  if e.2 = i ∧ e.1 i = c then z else 1

def twist (z : g.image) (i : Axis) (c : ZMod l.val) :
    Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrRight fun e => MeasurableEquiv.mulLeft (factor z i c e)

private theorem cancel_middle {G : Type*} [Group G] (z a b : G) (hz : Commute z a) :
    z * (a * (z⁻¹ * b)) = a * b := by rw [← mul_assoc, hz.eq]; simp [mul_assoc]

private theorem first_pair {G : Type*} [Group G] (z a b c d : G) (hz : Commute z (a*b*c⁻¹)) :
    (z*a) * (b * ((z*c)⁻¹ * d⁻¹)) = a * (b * (c⁻¹ * d⁻¹)) := by
  simpa only [mul_inv_rev, mul_assoc] using cancel_middle z (a*b*c⁻¹) d⁻¹ hz

private theorem second_pair {G : Type*} [Group G] (z a b c d : G) (hz : Commute z (b*c⁻¹*d⁻¹)) :
    a * ((z*b) * (c⁻¹ * (z*d)⁻¹)) = a * (b * (c⁻¹ * d⁻¹)) := by
  apply congrArg (a * ·)
  simpa only [mul_inv_rev, mul_assoc, mul_one] using cancel_middle z (b*c⁻¹*d⁻¹) 1 hz

theorem plaquette_commuting (z : g.image) (i : Axis)
    (c : ZMod l.val) (U : Configuration g l) (hz : ∀ e, Commute z (U e)) (x : Site l) (j k : Axis) (h : j < k) :
    plaquette (twist z i c U) x j k = plaquette U x j k := by
  change plaquette (fun e => factor z i c e * U e) x j k = _
  by_cases hj : j = i
  · subst j
    have hk := (ne_of_lt h).symm
    by_cases hx : x i = c
    · simpa [plaquette, factor, hk, Ne.symm hk, hx] using
        first_pair z (U (x,i)) (U (x + Pi.single i 1,k)) (U (x + Pi.single k 1,i)) (U (x,k))
          (((hz _).mul_right (hz _)).mul_right (hz _).inv_right)
    · simp [plaquette, factor, hk, Ne.symm hk, hx]
  · by_cases hk : k = i
    · subst k
      by_cases hx : x i = c
      · simpa [plaquette, factor, hj, Ne.symm hj, hx] using
          second_pair z (U (x,j)) (U (x + Pi.single j 1,i)) (U (x + Pi.single i 1,j)) (U (x,i))
            (((hz _).mul_right (hz _).inv_right).mul_right (hz _).inv_right)
      · simp [plaquette, factor, hj, Ne.symm hj, hx]
    · simp [plaquette, factor, hj, hk]

theorem plaquette_twist (z : g.image) (hz : ∀ a, Commute z a) (i : Axis)
    (c : ZMod l.val) (U : Configuration g l) (x : Site l) (j k : Axis) (h : j < k) :
    plaquette (twist z i c U) x j k = plaquette U x j k :=
  plaquette_commuting z i c U (fun e => hz (U e)) x j k h

theorem energy_twist (z : g.image) (hz : ∀ a, Commute z a) (i : Axis) (c : ZMod l.val)
    (U : Configuration g l) : wilsonEnergy (twist z i c U) = wilsonEnergy U := by
  unfold wilsonEnergy
  exact Finset.sum_congr rfl fun p _ => by rw [plaquette_twist z hz i c U _ _ _ p.2.property]

private def stepGauge (z : g.image) (i : Axis) (c : ZMod l.val) (x : Site l) : g.image :=
  if x i = c+1 then z else 1

theorem move_cut (z : g.image) (i : Axis) (c : ZMod l.val)
    (U : Configuration g l) (hz : ∀ e, Commute z (U e)) :
    (fun e : Site l × Axis => stepGauge z i c e.1 * twist z i c U e *
      (stepGauge z i c (e.1 + Pi.single e.2 1))⁻¹) = twist z i (c+1) U := by
  funext e
  let a := stepGauge z i c e.1
  let b := stepGauge z i c (e.1 + Pi.single e.2 1)
  have hb : Commute b (U e) := by dsimp [b, stepGauge]; split <;> simp [hz]
  change a * (factor z i c e * U e) * b⁻¹ = factor z i (c+1) e * U e
  calc
    _ = (a * factor z i c e) * (U e * b⁻¹) := by simp [mul_assoc]
    _ = (a * factor z i c e * b⁻¹) * U e := by rw [hb.inv_left.eq.symm]; simp [mul_assoc]
    _ = _ := by
      congr 1
      rcases e with ⟨x,j⟩
      dsimp [a, b, stepGauge, factor]
      by_cases hj : j = i
      · subst j
        simp only [true_and, Pi.single_eq_same, add_left_inj]
        split_ifs <;> group
      · by_cases h₁ : x i = c+1 <;> simp [hj, Ne.symm hj, h₁]

theorem insertion_cut_independent (C : WilsonFamily g) (R : WilsonRegularity C)
    (N p : ℕ) (v : C.Token) (x : Site (C.period p * C.denominator N))
    (z : g.image) (i : Axis) (b : ZMod (C.period p * C.denominator N).val)
    (U : Configuration g (C.period p * C.denominator N)) (hz : ∀ e, Commute z (U e)) :
    C.insertion N p v x (twist z i b U) = C.insertion N p v x (twist z i 0 U) := by
  have h (n : ℕ) : C.insertion N p v x (twist z i (n : ZMod _) U) =
      C.insertion N p v x (twist z i 0 U) := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← move_cut z i _ U hz, R.invariant]
      exact ih
  have hh := h b.val
  rw [ZMod.natCast_zmod_val] at hh
  exact hh

/-- The mesh threshold for a token is uniform in physical volume, translation,
cut, axis and central element. -/
theorem insertion_commuting (C : WilsonFamily g) (R : WilsonRegularity C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p (x : Site (C.period p * C.denominator N))
      (z : g.image) (i : Axis) (c : ZMod (C.period p * C.denominator N).val)
      (U : Configuration g (C.period p * C.denominator N)),
      (∀ e, Commute z (U e)) → C.insertion N p v x (twist z i c U) = C.insertion N p v x U := by
  classical
  obtain ⟨stencil, hst⟩ := R.localSupport v
  filter_upwards [eventually_ge_atTop (stencil.card + 1)] with N hN
  intro p x z i c U hz
  let l := C.period p * C.denominator N
  let sites : Finset (Site l) := stencil.image fun q =>
    (fun j => (q j : ZMod l.val)) + x
  let coords := sites.image (fun y : Site l => y i)
  have hL : stencil.card < l.val := calc
    stencil.card < N := by omega
    _ ≤ (C.denominator N).val := C.denominatorStrict.id_le N
    _ ≤ l.val := Nat.le_mul_of_pos_left _ (C.period p).property
  have hcard : coords.card < l.val :=
    lt_of_le_of_lt (Finset.card_image_le.trans Finset.card_image_le) hL
  obtain ⟨b,hb⟩ : ∃ b : ZMod l.val, b ∉ coords := by
    by_contra! hall
    have heq : coords = Finset.univ := Finset.eq_univ_of_forall hall
    simp [heq, ZMod.card] at hcard
  rw [insertion_cut_independent C R N p v x z i c U hz,
    ← insertion_cut_independent C R N p v x z i b U hz]
  apply hst
  intro e he _
  have hne : e.1 i ≠ b := by
    intro h
    apply hb
    rw [← h]
    exact Finset.mem_image_of_mem _ he
  change factor z i b e * U e = U e
  simp [factor, hne]

theorem insertion_neutral (C : WilsonFamily g) (R : WilsonRegularity C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p (x : Site (C.period p * C.denominator N))
      (z : g.image), (∀ a, Commute z a) → ∀ i (c : ZMod (C.period p * C.denominator N).val)
      (U : Configuration g (C.period p * C.denominator N)),
      C.insertion N p v x (twist z i c U) = C.insertion N p v x U := by
  filter_upwards [insertion_commuting C R v] with N h
  exact fun p x z hz i c U => h p x z i c U (fun e => hz (U e))

/-- A finite stack of cuts with holonomies in a single abelian subgroup.
This includes noncentral holonomies and repeated axes. -/
def stack (A : Subgroup g.image) : List (A × Axis × ZMod l.val) → Configuration g l
  | [] => fun _ => 1
  | (z,i,c) :: rest => twist z.1 i c (stack A rest)

private theorem stack_mem (A : Subgroup g.image) (cuts : List (A × Axis × ZMod l.val))
    (e : Site l × Axis) : stack A cuts e ∈ A := by
  induction cuts with
  | nil => exact A.one_mem
  | cons t cuts ih =>
    change factor t.1.val t.2.1 t.2.2 e * stack A cuts e ∈ A
    refine A.mul_mem ?_ ih
    unfold factor
    split
    · exact t.1.property
    · exact A.one_mem

theorem stack_face (A : Subgroup g.image) (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
    (cuts : List (A × Axis × ZMod l.val)) (x : Site l) (j k : Axis) (hj : j < k) :
    plaquette (stack A cuts) x j k = 1 := by
  induction cuts with
  | nil => simp [stack, plaquette]
  | cons t cuts ih =>
    exact (plaquette_commuting t.1.val t.2.1 t.2.2 (stack A cuts)
      (fun e => hA _ t.1.property _ (stack_mem A cuts e)) x j k hj).trans ih

theorem commuting_cuts_invisible (C : WilsonFamily g) (R : WilsonRegularity C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p (x : Site (C.period p * C.denominator N)) (A : Subgroup g.image),
      (∀ a ∈ A, ∀ b ∈ A, Commute a b) →
      ∀ cuts : List (A × Axis × ZMod (C.period p * C.denominator N).val),
        C.insertion N p v x (stack A cuts) = C.insertion N p v x (fun _ => 1) := by
  filter_upwards [insertion_commuting C R v] with N h
  intro p x A hA cuts
  induction cuts with
  | nil => rfl
  | cons t cuts ih =>
    exact (h p x t.1.val t.2.1 t.2.2 (stack A cuts)
      (fun e => hA _ t.1.property _ (stack_mem A cuts e))).trans ih

theorem word_neutral (C : WilsonFamily g) (R : WilsonRegularity C)
    {n : ℕ} (v : Fin n → C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p (x : Fin n → Site (C.period p * C.denominator N))
      (z : g.image), (∀ a, Commute z a) → ∀ i (c : ZMod (C.period p * C.denominator N).val)
      (U : Configuration g (C.period p * C.denominator N)),
      (∏ j, C.insertion N p (v j) (x j) (twist z i c U)) =
        ∏ j, C.insertion N p (v j) (x j) U := by
  filter_upwards [Filter.eventually_all.mpr fun j => insertion_neutral C R (v j)] with N h
  intro p x z hz i c U
  exact Finset.prod_congr rfl fun j _ => h j p (x j) z hz i c U

private theorem prior_preserving (C : WilsonFamily g) (z : g.image)
    (i : Axis) (c : ZMod l.val) :
    MeasurePreserving (twist z i c) (Measure.pi (fun _ : Site l × Axis => C.haar))
      (Measure.pi (fun _ : Site l × Axis => C.haar)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  exact measurePreserving_pi (α := fun _ : Site l × Axis => g.image)
    (β := fun _ : Site l × Axis => g.image) _ _
    (fun e => measurePreserving_mul_left C.haar (factor z i c e))

theorem law_preserving (C : WilsonFamily g) (β : ℝ) (z : g.image)
    (hz : ∀ a, Commute z a) (i : Axis) (c : ZMod l.val) :
    MeasurePreserving (twist z i c) (wilsonLaw g l β C.haar) (wilsonLaw g l β C.haar) := by
  let f := twist z i c
  let μ := Measure.pi (fun _ : Site l × Axis => C.haar)
  let d (U : Configuration g l) := ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
    ∫ V, Real.exp (-β * wilsonEnergy V) ∂μ)
  have hd (U) : d (f U) = d U := by simp only [d, f, energy_twist z hz]
  refine ⟨f.measurable, ?_⟩
  change (μ.withDensity d).map f = μ.withDensity d
  ext s hs
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (f.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (f.measurable hs), ← lintegral_indicator hs]
  have he (U) : (f ⁻¹' s).indicator d U = s.indicator d (f U) := by
    by_cases h : f U ∈ s <;> simp [h, hd, Set.indicator, Set.mem_preimage]
  simp_rw [he]
  exact ((prior_preserving C z i c).lintegral_map_equiv (s.indicator d) f).symm

/-- A charged observable has zero mixed moment with any fixed finite word of
original Wilson insertions, at every spacing beyond a word-dependent threshold. -/
theorem charged_mixed_zero (C : WilsonFamily g) (R : WilsonRegularity C)
    {n : ℕ} (v : Fin n → C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p (x : Fin n → Site (C.period p * C.denominator N))
      (z : g.image), (∀ a, Commute z a) → ∀ i (c : ZMod (C.period p * C.denominator N).val)
      (Q : Configuration g (C.period p * C.denominator N) → ℂ) (χ : ℂ), χ ≠ 1 →
      (∀ U, Q (twist z i c U) = χ * Q U) →
      (∫ U, Q U * ∏ j, C.insertion N p (v j) (x j) U
        ∂wilsonLaw g _ (C.beta N p) C.haar) = 0 := by
  filter_upwards [word_neutral C R v] with N hw
  intro p x z hz i c Q χ hχ hQ
  let W U := ∏ j, C.insertion N p (v j) (x j) U
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  let I := ∫ U, Q U * W U ∂μ
  have h : χ * I = I := calc
    χ * I = ∫ U, χ * (Q U * W U) ∂μ := (integral_const_mul _ _).symm
    _ = ∫ U, Q (twist z i c U) * W (twist z i c U) ∂μ := by
      congr 1
      funext U
      rw [hQ, show W (twist z i c U) = W U from hw p x z hz i c U, mul_assoc]
    _ = I := (law_preserving C (C.beta N p) z hz i c).integral_comp' (fun U => Q U * W U)
  exact (mul_eq_zero.mp (show (χ-1)*I = 0 by rw [sub_mul, h, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hχ)


/-- Every tagged word of this specific reconstruction has a Wilson representative
whose mixed, separated-test smear with a charged insertion vanishes eventually
on every volume. No phase-resolved charged limit is assumed. -/
theorem charged_smear_for_tags {C : WilsonFamily g} (R : WilsonRegularity C)
    (T : Hierarchy C) (hT : T.Reconstructed) {n : ℕ} (a : Fin n → T.Tag) :
    ∃ v : Fin n → C.Token, T.project ∘ v = a ∧
      ∀ᶠ N : ℕ in atTop, ∀ p (t : WilsonFamily.SeparatedTest n) (z : g.image),
      (∀ u, Commute z u) → ∀ i (c : ZMod (C.period p * C.denominator N).val)
        (Q : Configuration g (C.period p * C.denominator N) → ℂ) (χ : ℂ), χ ≠ 1 →
      (∀ U, Q (twist z i c U) = χ * Q U) →
      (C.mesh N : ℂ) ^ (4*n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun j => C.place N p (x j)) *
          (∫ U, Q U * ∏ j, C.insertion N p (v j) (x j) U
            ∂wilsonLaw g _ (C.beta N p) C.haar) = 0 := by
  classical
  choose v hv using fun j => hT.represents (a j)
  refine ⟨v, funext hv, ?_⟩
  filter_upwards [charged_mixed_zero C R v] with N h
  intro p t z hz i c Q χ hχ hQ
  simp only [h p _ z hz i c Q χ hχ hQ, mul_zero, Finset.sum_const_zero]

/-- Tree-level twisted SU(2) frequency from arXiv:2612.00849 (v1), converted
from lattice to physical energy using this Wilson family's mesh and period.
This scalar compares scales; it asserts no identity between Wilson measures. -/
def fluxFrequency (C : WilsonFamily g) (N p : ℕ) : ℝ :=
  2 * Real.arsinh (Real.sin (Real.pi / ((C.period p).val * (C.denominator N).val : ℝ))) / C.mesh N

theorem fluxFrequency_upper (C : WilsonFamily g) (N p : ℕ) :
    fluxFrequency C N p ≤ 2 * Real.pi / (C.period p).val := by
  let L : ℝ := (C.period p).val
  let d : ℝ := (C.denominator N).val
  have hL : 0 < L := by dsimp [L]; exact_mod_cast (C.period p).property
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (C.denominator N).property
  let x := Real.pi / (L*d)
  have hx : 0 ≤ x := div_nonneg Real.pi_pos.le (mul_pos hL hd).le
  have ha : Real.arsinh (Real.sin x) ≤ x := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact (Real.sin_le hx).trans (Real.self_le_sinh_iff.mpr hx)
  change 2 * Real.arsinh (Real.sin x) / d⁻¹ ≤ 2 * Real.pi / L
  rw [div_inv_eq_mul]
  calc
    _ ≤ 2*x*d := by gcongr
    _ = _ := by dsimp [x]; field_simp

theorem fluxFrequency_eventually_small (C : WilsonFamily g) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ p : ℕ in atTop, ∀ N, fluxFrequency C N p < m := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*Real.pi/m)
  filter_upwards [eventually_ge_atTop K] with p hp
  intro N
  have hL : (0:ℝ) < (C.period p).val := by exact_mod_cast (C.period p).property
  have hkL : (K:ℝ) ≤ (C.period p).val := by exact_mod_cast hp.trans (C.periodStrict.id_le p)
  apply (fluxFrequency_upper C N p).trans_lt
  rw [div_lt_iff₀ hL]
  simpa only [mul_comm] using (div_lt_iff₀ hm).mp (hK.trans_le hkL)

end
end YangMillsCenter
