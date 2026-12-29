import LogRoundedHull

/-! Eliminating the energy weight `c₀` completely: a single fixed unit weight
on `d * r^2 - ∑ a_j^2` plus unit-weight integer hyperplane cuts suffices,
using the logarithmic neighborhood radius `Nat.clog 2 (d + 1) + 1`,
nonnegative coordinates `0 ≤ a j ≤ r`, and arbitrarily small boundary ratio. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d n : ℕ}

/-- Parameter-free integer lattice test: no `c₀`, no cut weights, radius
`Nat.clog 2 (d + 1) + 1`, nonnegative coordinates, and bounded boundary ratio. -/
def PureLatticeCheck (d n : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q →
  ∃ Q : ℕ, q ≤ Q ∧
  ∀ A : Finset (Site d), A.Nonempty → Rounded A →
    Q * (nearLog A).card ≤ (Q + 1) * A.card →
  ∀ r : ℤ, (∀ a ∈ nearLog A, ∀ j, 0 ≤ a j ∧ a j ≤ r) →
  ∀ cuts : List (Site d × ℤ),
    ∃ b : Fin n → Site d, (∀ i, b i ∈ nearLog A) ∧
      (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
        (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
          n * ∑ a ∈ nearLog A, (r + s * a j + 1)) ∧
      (A.card : ℤ) * ∑ i,
          (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
        n * ∑ a ∈ nearLog A,
          (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)

theorem pureLattice_of_energyCutLog (h : EnergyCutCheckLog d n) : PureLatticeCheck d n := by
  intro q hq
  obtain ⟨Q, hQ, htest⟩ := h q hq
  refine ⟨Q, hQ, fun A ha hround hdens r hr cuts => ?_⟩
  simpa only [Nat.cast_one, one_mul] using htest A ha hround hdens r hr 1 Nat.one_pos cuts

private def ratPrice (R : ℤ) (q : ℕ) (L : List (Site d × ℤ)) (y : Vec d) : ℝ :=
  ((d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (y j) ^ 2) +
    (L.map fun t => |(∑ j : Fin d, ((t.1 j : ℝ) / (q : ℝ)) * y j) - ((t.2 : ℝ) / (q : ℝ) ^ 2)|).sum

private lemma ratPrice_cont (R : ℤ) (q : ℕ) (L : List (Site d × ℤ)) :
    Continuous (ratPrice R q L) := by
  unfold ratPrice
  refine Continuous.add (by fun_prop) ?_
  induction L with
  | nil => exact continuous_const
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Continuous.add (by fun_prop) ih

/-- Key exact scaling identity with `c₀ = 1`: along the subsequence
`m = q * (k + 1) - 1` (so `scale m = q * (k + 1)`), scaling `(p, r)` to
`((k + 1) * p, (k + 1)^2 * r)` recovers rational cuts `(p / q, r / q^2)`
with zero discretization error and no energy weight `c₀`. -/
private lemma ratPrice_scale (R : ℤ) {q : ℕ} (hq : 0 < q) (k : ℕ)
    (L : List (Site d × ℤ)) (a : Site d) :
    let m := q * (k + 1) - 1
    let cuts := L.map fun t => (fun j => ((k : ℤ) + 1) * t.1 j, ((k : ℤ) + 1) ^ 2 * t.2)
    ((((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
      (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) =
    (scale m) ^ 2 * ratPrice R q L (pos m a) := by
  intro m cuts
  have hqm : q * (k + 1) ≥ 1 := Nat.mul_pos hq (Nat.succ_pos k)
  have hsc : scale m = (q : ℝ) * ((k : ℝ) + 1) := by
    unfold scale
    have : m + 1 = q * (k + 1) := Nat.sub_add_cancel hqm
    have : (m : ℝ) + 1 = ((q * (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
  have hs : 0 < scale m := scale_pos m
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hcut (M : List (Site d × ℤ)) :
      (((M.map fun t => (fun j => ((k : ℤ) + 1) * t.1 j, ((k : ℤ) + 1) ^ 2 * t.2)).map
        fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) =
      (scale m) ^ 2 * (M.map fun t =>
        |(∑ j : Fin d, ((t.1 j : ℝ) / (q : ℝ)) * pos m a j) - ((t.2 : ℝ) / (q : ℝ) ^ 2)|).sum := by
    induction M with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, Int.cast_add, ih,
        List.map_cons, List.sum_cons, mul_add]
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_add, Int.cast_natCast, Int.cast_one, pos, Pi.smul_apply, smul_eq_mul, cast]
      have hfac :
          (∑ j : Fin d, ((k : ℝ) + 1) * (hd.1 j : ℝ) * (a j : ℝ)) -
            ((k : ℝ) + 1) ^ 2 * (hd.2 : ℝ) =
          scale m ^ 2 * ((∑ j : Fin d, ((hd.1 j : ℝ) / (q : ℝ)) * ((scale m)⁻¹ * (a j : ℝ))) -
            ((hd.2 : ℝ) / (q : ℝ) ^ 2)) := by
        rw [mul_sub, Finset.mul_sum]
        refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
        · rw [hsc]; field_simp [hqr.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
        · rw [hsc]; field_simp [hqr.ne']
      rw [hfac, abs_mul, abs_of_pos (pow_pos hs 2)]
  rw [Int.cast_add]
  unfold ratPrice
  rw [mul_add]
  refine congrArg₂ _ ?_ (by simpa only [cuts, List.map_map] using hcut L)
  have hsum :
      (∑ j : Fin d, (pos m a j) ^ 2) = ((scale m) ^ 2)⁻¹ * ∑ j : Fin d, (a j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pos, Pi.smul_apply, smul_eq_mul, cast, mul_pow, inv_pow]
  rw [hsum]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_sum, bound_cast]
  field_simp [hs.ne']

private lemma ratPrice_tuple {K : Set (Vec d)} (hk : Body K) (h : PureLatticeCheck d n)
    {R : ℤ} (hR : ∀ m, ∀ a ∈ outerLog hk m, ∀ j, 0 ≤ a j ∧ a j ≤ bound R m)
    {q : ℕ} (hq : 0 < q) (L : List (Site d × ℤ)) :
    ∃ x : Fin n → Vec d, (∀ i, x i ∈ K) ∧ (∑ i, x i) = (n : ℝ) • Pointwise.centroid K ∧
      ∑ i, ratPrice R q L (x i) ≤ (n : ℝ) * ∫ y, ratPrice R q L y ∂uniform volume K := by
  obtain ⟨Q, _, hQ⟩ := h 1 Nat.one_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (density_eventually_log hk Q)
  let G := ratPrice R q L
  have hG : Continuous G := ratPrice_cont R q L
  let slackP (m : ℕ) : ℝ :=
    (n : ℝ) * (weight d m * (outerLog hk m).card + volume.real K) * (scale m)⁻¹
  have hslack_zero : Tendsto slackP atTop (𝓝 0) := by
    have ht := (((mass_limit_log hk).add_const (volume.real K)).const_mul (n : ℝ)).mul inv_zero
    rw [mul_zero] at ht; exact ht
  let seq (k : ℕ) : ℕ := q * (M₀ + k + 1) - 1
  have hseq_ge (k : ℕ) : M₀ ≤ seq k := by
    have h1 : 1 * (M₀ + k + 1) ≤ q * (M₀ + k + 1) := Nat.mul_le_mul_right _ hq
    dsimp only [seq]; omega
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_atTop.mpr fun N => eventually_atTop.mpr ⟨N, fun k hk' => by
      have h1 : 1 * (M₀ + k + 1) ≤ q * (M₀ + k + 1) := Nat.mul_le_mul_right _ hq
      dsimp only [seq]; omega⟩
  have hword (k : ℕ) :
      let m := seq k
      ∃ z : Fin n → Vec d,
        (∀ i, ∃ a ∈ outerLog hk m, z i = pos m a) ∧
        volume.real K * ∑ i, G (z i) ≤ (n : ℝ) * quadLog hk m G ∧
        ∀ j s, s = 1 ∨ s = -1 →
          volume.real K * ∑ i, affine R j s (z i) ≤
            (n : ℝ) * quadLog hk m (affine R j s) + slackP m := by
    intro m
    let cuts := L.map fun t => (fun j => ((M₀ + k : ℤ) + 1) * t.1 j, ((M₀ + k : ℤ) + 1) ^ 2 * t.2)
    obtain ⟨b, hb, hc, hf⟩ := hQ (sites hk m) (sites_nonempty hk m) (sites_round hk m)
      (hM₀ m (hseq_ge k)) (bound R m) (hR m) cuts
    have hR_abs (a : Site d) (ha : a ∈ outerLog hk m) (j : Fin d) : |a j| ≤ bound R m :=
      abs_le.mpr ⟨by linarith [(hR m a ha j).1, (hR m a ha j).2], (hR m a ha j).2⟩
    refine ⟨fun i => pos m (b i), fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
    · have hs : 0 < (scale m) ^ 2 := pow_pos (scale_pos m) 2
      have hrew (a : Site d) := ratPrice_scale R hq (M₀ + k) L a
      have hfr : ((sites hk m).card : ℝ) * ∑ i,
            ((((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℤ) : ℝ) ≤
          (n : ℝ) * ∑ a ∈ outerLog hk m,
            ((((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) := by
        exact_mod_cast hf
      have hrew' (a : Site d) :
          ((((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) =
          (scale m) ^ 2 * G (pos m a) := by
        simpa [m, seq, cuts, G, Nat.cast_add] using hrew a
      simp only [hrew', ← Finset.mul_sum] at hfr
      have hdiv : ((sites hk m).card : ℝ) * ∑ i, G (pos m (b i)) ≤
          (n : ℝ) * ∑ a ∈ outerLog hk m, G (pos m a) :=
        le_of_mul_le_mul_left (show (scale m) ^ 2 * (((sites hk m).card : ℝ) * ∑ i, G (pos m (b i))) ≤
          (scale m) ^ 2 * ((n : ℝ) * ∑ a ∈ outerLog hk m, G (pos m a)) by linarith) hs
      have hnn : 0 ≤ ∑ i, G (pos m (b i)) := Finset.sum_nonneg fun i _ => by
        have hst : 0 ≤ ((((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℤ) : ℝ) := by
          have hE := energyPrice_nonneg (hR_abs _ (hb i))
          have hL : 0 ≤ (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
          exact_mod_cast add_nonneg hE hL
        rw [hrew'] at hst
        exact nonneg_of_mul_nonneg_right hst hs
      calc
        volume.real K * ∑ i, G (pos m (b i))
          ≤ (weight d m * (sites hk m).card) * ∑ i, G (pos m (b i)) :=
            mul_le_mul_of_nonneg_right (inner_mass hk m) hnn
        _ = weight d m * (((sites hk m).card : ℝ) * ∑ i, G (pos m (b i))) := by ring
        _ ≤ weight d m * ((n : ℝ) * ∑ a ∈ outerLog hk m, G (pos m a)) :=
            mul_le_mul_of_nonneg_left hdiv (weight_pos d m).le
        _ = (n : ℝ) * quadLog hk m G := by unfold quadLog; ring
    · intro j s hs
      let t := (scale m)⁻¹
      have ht : 0 < t := inv_pos.mpr (scale_pos m)
      let p : Site d → ℤ := fun a => bound R m + s * a j
      have he : ((sites hk m).card : ℝ) * ∑ i, (p (b i) : ℝ) ≤
          (n : ℝ) * ∑ a ∈ outerLog hk m, ((p a + 1 : ℤ) : ℝ) := by
        exact_mod_cast hc j s hs
      have hp : 0 ≤ ∑ i, (p (b i) : ℝ) := Finset.sum_nonneg fun i _ => by
        have hu := abs_le.mp (hR_abs _ (hb i) j)
        have hi : 0 ≤ p (b i) := by
          unfold p; rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
        exact_mod_cast hi
      have hx' : ∑ i, affine R j s (pos m (b i)) ≤ t * ∑ i, (p (b i) : ℝ) + (n : ℝ) * t := by
        have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          show affine R j s (pos m (b i)) ≤ t * (p (b i) : ℝ) + t by
            rw [affine_scaled]; exact le_add_of_nonneg_right ht.le
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hx
      have hy := Finset.sum_le_sum (s := outerLog hk m) fun a _ =>
        show t * ((p a + 1 : ℤ) : ℝ) ≤ affine R j s (pos m a) + t by
          rw [affine_scaled, Int.cast_add, Int.cast_one, mul_add, mul_one]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hy
      have hw := (weight_pos d m).le
      calc
        volume.real K * ∑ i, affine R j s (pos m (b i))
          ≤ volume.real K * (t * ∑ i, (p (b i) : ℝ) + (n : ℝ) * t) :=
            mul_le_mul_of_nonneg_left hx' measureReal_nonneg
        _ = volume.real K * (t * ∑ i, (p (b i) : ℝ)) + volume.real K * ((n : ℝ) * t) := by ring
        _ ≤ (weight d m * (sites hk m).card) * (t * ∑ i, (p (b i) : ℝ)) + volume.real K * ((n : ℝ) * t) :=
            add_le_add (mul_le_mul_of_nonneg_right (inner_mass hk m) (mul_nonneg ht.le hp)) le_rfl
        _ = (weight d m * t) * ((sites hk m).card * ∑ i, (p (b i) : ℝ)) + volume.real K * ((n : ℝ) * t) := by ring
        _ ≤ (weight d m * t) * ((n : ℝ) * ∑ a ∈ outerLog hk m, ((p a + 1 : ℤ) : ℝ)) + volume.real K * ((n : ℝ) * t) :=
            add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hw ht.le)) le_rfl
        _ = ((n : ℝ) * weight d m) * (t * ∑ a ∈ outerLog hk m, ((p a + 1 : ℤ) : ℝ)) + volume.real K * ((n : ℝ) * t) := by ring
        _ ≤ ((n : ℝ) * weight d m) * ((∑ a ∈ outerLog hk m, affine R j s (pos m a)) + (outerLog hk m).card * t) + volume.real K * ((n : ℝ) * t) :=
            add_le_add (mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg n) hw)) le_rfl
        _ = (n : ℝ) * quadLog hk m (affine R j s) + slackP m := by
            unfold t quadLog slackP; ring
  choose z hz hl he using hword
  have hmem (k : ℕ) (i : Fin n) : z k i ∈ patchLog K := by
    obtain ⟨a, ha, hy⟩ := hz k i; rw [hy]; exact outerLog_patch hk _ ha
  obtain ⟨x, _, φ, hφ, ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin n => hk.1.cthickening)).isSeqCompact (x := z) hmem
  have hψ : Tendsto (fun k => seq (φ k)) atTop atTop := hseq_top.comp hφ.tendsto_atTop
  refine ⟨x, fun i => outerLog_limit hk (fun k => hz (φ k) i) hψ
    (((continuous_apply i).tendsto x).comp ht), ?_, ?_⟩
  · funext j
    have hs (s : ℤ) (hs : s = 1 ∨ s = -1) :
        (n : ℝ) * R + (s : ℝ) * (∑ i, x i j) ≤
          (n : ℝ) * ((R : ℝ) + (s : ℝ) * Pointwise.centroid K j) := by
      have hc' : Continuous (fun y : Fin n → Vec d => ∑ i, affine R j s (y i)) :=
        continuous_finsetSum _ fun i _ => (show Continuous (affine R j s) by unfold affine; fun_prop).comp (continuous_apply i)
      have hr := (((quadrature_log hk (show Continuous (affine R j s) by unfold affine; fun_prop)).const_mul (n : ℝ)).add hslack_zero).comp hψ
      rw [add_zero] at hr
      have hh : volume.real K * ∑ i, affine R j s (x i) ≤ (n : ℝ) * ∫ y in K, affine R j s y :=
        le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K)) hr
          (Eventually.of_forall fun k => he (φ k) j s hs)
      have hv : 0 < volume.real K := ENNReal.toReal_pos (Pointwise.body_positive hk).ne' hk.1.measure_lt_top.ne
      have ha : ∑ i, affine R j s (x i) ≤ (n : ℝ) * ∫ y, affine R j s y ∂uniform volume K := by
        rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
          mul_left_comm (n : ℝ), le_inv_mul_iff₀ hv]
        exact hh
      rw [affine_integral hk] at ha
      simpa only [affine, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using ha
    have h₁ := hs 1 (Or.inl rfl)
    have h₂ := hs (-1) (Or.inr rfl)
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at h₁ h₂
    linarith only [h₁, h₂]
  · have hc' : Continuous (fun y : Fin n → Vec d => ∑ i, G (y i)) :=
      continuous_finsetSum _ fun i _ => hG.comp (continuous_apply i)
    have hh : volume.real K * ∑ i, G (x i) ≤ (n : ℝ) * ∫ y in K, G y :=
      le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K))
        (((quadrature_log hk hG).const_mul (n : ℝ)).comp hψ)
        (Eventually.of_forall fun k => hl (φ k))
    have hv : 0 < volume.real K := ENNReal.toReal_pos (Pointwise.body_positive hk).ne' hk.1.measure_lt_top.ne
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
      mul_left_comm (n : ℝ), le_inv_mul_iff₀ hv]
    exact hh

private lemma int_floor_div_pow (a : ℝ) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun q : ℕ => (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p) atTop (𝓝 a) := by
  have hinv : Tendsto (fun q : ℕ => (((q + 1 : ℕ) : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => ((q : ℝ) + 1)⁻¹) atTop (𝓝 0) := inv_zero
    simpa only [Nat.cast_add, Nat.cast_one, inv_pow, zero_pow hp.ne'] using h1.pow p
  have hlow (q : ℕ) : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤
      (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p := by
    have hs : 0 < ((q + 1 : ℕ) : ℝ) ^ p := by positivity
    have h1 := (Int.lt_floor_add_one (((q + 1 : ℕ) : ℝ) ^ p * a)).le
    have h2 : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ = (((q + 1 : ℕ) : ℝ) ^ p * a - 1) / ((q + 1 : ℕ) : ℝ) ^ p := by
      field_simp [hs.ne']
    rw [h2, div_le_div_iff_of_pos_right hs]; linarith
  have hup (q : ℕ) : (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p ≤ a :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) ^ p)).mpr
      (by rw [mul_comm]; exact Int.floor_le _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv) tendsto_const_nhds hlow hup

private lemma int_floor_div_pow_abs (a : ℝ) (p : ℕ) (q : ℕ) :
    |(⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p| ≤ |a| + 1 := by
  have hs : 0 < ((q + 1 : ℕ) : ℝ) ^ p := by positivity
  have hi : (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact one_le_pow₀ (by push_cast; linarith)
  rw [abs_le]
  constructor
  · have h1 := (Int.lt_floor_add_one (((q + 1 : ℕ) : ℝ) ^ p * a)).le
    have h2 : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤
        (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p := by
      have he : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ = (((q + 1 : ℕ) : ℝ) ^ p * a - 1) / ((q + 1 : ℕ) : ℝ) ^ p := by
        field_simp [hs.ne']
      rw [he, div_le_div_iff_of_pos_right hs]; linarith
    linarith [neg_abs_le a]
  · have h2 : (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p ≤ a :=
      (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [le_abs_self a]

/-- From `PureLatticeCheck` (unit energy weight `c₀ = 1` and unit cut weights),
recover `Width.TestPrices` via rational approximation `(⌊q u⌋ / q, ⌊q^2 t⌋ / q^2)`
followed by `λ = w₀ + 1 / (k + 1) → w₀`. -/
private lemma testPrices_of_pureLattice (h : PureLatticeCheck d n)
    {C : Set (V d)} (hc : IsConvexBody C) : Width.TestPrices n C := by
  let e : V d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hk0 : Body (e '' C) := (show Body C from hc).image e
  obtain ⟨S, R, _, hks, hR, hKs_box⟩ := shift_box_log hk0
  let sh : Vec d := fun _ => (S : ℝ)
  let Ks : Set (Vec d) := (fun y => sh + y) '' (e '' C)
  let z0 : V d := e.symm sh
  let Cs : Set (V d) := (fun x => z0 + x) '' C
  have hCs : IsConvexBody Cs := Body.translate (show Body C from hc) z0
  have hCs_img : e '' Cs = Ks := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp [z0, map_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨z0 + x, ⟨x, hx, rfl⟩, by simp [z0, map_add]⟩
  have hKbound (y : Vec d) (hy : y ∈ Ks) (j : Fin d) : |y j| ≤ (R : ℝ) :=
    abs_le.mpr ⟨by linarith [(hKs_box y hy j).1, (hKs_box y hy j).2], (hKs_box y hy j).2⟩
  have hEbound (z : Vec d) (hz : z ∈ Ks) :
      |(d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2| ≤
        (d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2 := by
    have hle : ∑ k : Fin d, (z k) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
      have hh : ∑ k : Fin d, (z k) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [← sq_abs (z k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hKbound z hz k) 2
      simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hh
    have h2 : 0 ≤ ∑ k : Fin d, (z k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  -- Step 1: exact tuple on Ks for (d R^2 - ‖y‖^2) + ∑ j |u_j · y - t_j|
  have unit_tuple {I : Type} [Fintype I] (u : I → Vec d) (t : I → ℝ) :
      let target (y : Vec d) : ℝ :=
        ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
          ∑ j : I, |(∑ k : Fin d, u j k * y k) - t j|
      ∃ y : Fin n → Vec d, (∀ i, y i ∈ Ks) ∧ (∑ i, y i) = (n : ℝ) • Pointwise.centroid Ks ∧
        ∑ i, target (y i) ≤ (n : ℝ) * ∫ z, target z ∂uniform volume Ks := by
    intro target
    have htc : Continuous target := by unfold target; fun_prop
    let L (q : ℕ) : List (Site d × ℤ) :=
      (Finset.univ : Finset I).toList.map fun j =>
        (fun k => ⌊((q + 1 : ℕ) : ℝ) * u j k⌋, ⌊((q + 1 : ℕ) : ℝ) ^ 2 * t j⌋)
    have hEq (q : ℕ) (z : Vec d) :
        ratPrice R (q + 1) (L q) z =
        ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) +
          ∑ j : I, |(∑ k : Fin d, ((⌊((q + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((q + 1 : ℕ) : ℝ)) * z k) -
            ((⌊((q + 1 : ℕ) : ℝ) ^ 2 * t j⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ 2)| := by
      unfold ratPrice L
      rw [List.map_map]
      congr 1
      change ((Finset.univ : Finset I).toList.map fun j =>
        |(∑ k : Fin d, ((⌊((q + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((q + 1 : ℕ) : ℝ)) * z k) -
          ((⌊((q + 1 : ℕ) : ℝ) ^ 2 * t j⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ 2)|).sum = _
      exact Finset.sum_map_toList _ _
    have htend {y : ℕ → Vec d} {y₀ : Vec d} {φ : ℕ → ℕ}
        (hφ : Tendsto φ atTop atTop) (hy : Tendsto y atTop (𝓝 y₀)) :
        Tendsto (fun m => ratPrice R (φ m + 1) (L (φ m)) (y m)) atTop (𝓝 (target y₀)) := by
      simp only [hEq]
      refine Tendsto.add
        (((show Continuous (fun z : Vec d => (d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) by fun_prop).tendsto y₀).comp hy)
        (tendsto_finsetSum Finset.univ fun j _ => Tendsto.abs (Tendsto.sub ?_
          ((int_floor_div_pow (t j) 2 (by decide)).comp hφ)))
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      have h1 : Tendsto (fun m => (⌊((φ m + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((φ m + 1 : ℕ) : ℝ))
          atTop (𝓝 (u j k)) := by
        exact ((int_floor_div_pow (u j k) 1 Nat.one_pos).comp hφ).congr fun m => by
          simp only [Function.comp_apply, pow_one]
      exact h1.mul (((continuous_apply k).tendsto y₀).comp hy)
    have hwords (q : ℕ) := ratPrice_tuple hks h hR (Nat.succ_pos q) (L q)
    choose y hy hs hl using hwords
    obtain ⟨y₀, _, φ, hφ, ht⟩ :=
      (isCompact_pi_infinite (fun _ : Fin n => hks.1)).isSeqCompact (x := y) hy
    have hy₀_mem (i : Fin n) : y₀ i ∈ Ks :=
      hks.1.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
        (Eventually.of_forall fun m => hy (φ m) i)
    have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • Pointwise.centroid Ks :=
      tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y₀).comp ht)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
    have hint : Tendsto (fun m => ∫ z, ratPrice R (φ m + 1) (L (φ m)) z ∂uniform volume Ks) atTop
        (𝓝 (∫ z, target z ∂uniform volume Ks)) := by
      have := hks.prob volume
      let B : ℝ := ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
        ∑ j : I, ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1))
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun m => (ratPrice_cont R _ _).aestronglyMeasurable) (integrable_const B) ?_ ?_
      · intro m
        filter_upwards [hks.support volume] with z hz
        rw [hEq, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add (hEbound z hz) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ (int_floor_div_pow_abs (t j) 2 (φ m)))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have h1 : |(⌊((φ m + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((φ m + 1 : ℕ) : ℝ)| ≤ |u j k| + 1 := by
          simpa only [pow_one] using int_floor_div_pow_abs (u j k) 1 (φ m)
        exact mul_le_mul h1 (hKbound z hz k) (abs_nonneg _) (by positivity)
      · exact Eventually.of_forall fun z => htend (y := fun _ => z) hφ.tendsto_atTop tendsto_const_nhds
    have hlim_lhs := tendsto_finsetSum Finset.univ fun i _ =>
      htend hφ.tendsto_atTop (((continuous_apply i).tendsto y₀).comp ht)
    exact ⟨y₀, hy₀_mem, hy₀_sum,
      le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ))
        (Eventually.of_forall fun m => hl (φ m))⟩
  -- Step 2: TestPrices on Cs via λ_m = w₀ + 1 / (m + 1) → w₀
  have hCs_prices : Width.TestPrices n Cs := by
    intro I _ q w hw
    let w₀ : ℝ := ∑ j : I, match q j with | none => w j | some _ => 0
    have hw₀ : 0 ≤ w₀ := Finset.sum_nonneg fun j _ => by cases q j <;> simp [hw j]
    let w₁ (j : I) : ℝ := match q j with | none => 0 | some _ => w j
    have hw₁ (j : I) : 0 ≤ w₁ j := by unfold w₁; cases q j <;> simp [hw j]
    let u (j : I) : Vec d := match q j with
      | none => 0
      | some a => fun k => a.1 (e.symm (Pi.single k 1))
    let t (j : I) : ℝ := match q j with | none => 0 | some a => a.2
    let target (y : Vec d) : ℝ :=
      w₀ * ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
        ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * y k) - t j|
    have htarget_cont : Continuous target := by unfold target; fun_prop
    have hlin (a : Width.Cut d) (y : Vec d) :
        a.1 (e.symm y) = ∑ k : Fin d, a.1 (e.symm (Pi.single k 1)) * y k := by
      have hy : y = ∑ k : Fin d, y k • (Pi.single k (1 : ℝ) : Vec d) := by
        calc
          y = ∑ k : Fin d, (Pi.single k (y k) : Vec d) := (Finset.univ_sum_single y).symm
          _ = ∑ k : Fin d, y k • (Pi.single k (1 : ℝ) : Vec d) :=
            Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      conv_lhs => rw [hy]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    have htarget_eq (x : V d) :
        target (e x) = w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * Width.price (q j) x := by
      have hnorm : ∑ k : Fin d, (e x k) ^ 2 = Width.energy x := by
        rw [Width.energy, EuclideanSpace.real_norm_sq_eq]; rfl
      have hsplit : ∑ j : I, w j * Width.price (q j) x =
          -(w₀ * Width.energy x) + ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * e x k) - t j| := by
        unfold w₀ w₁ u t
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases hq : q j with
        | none => simp [Width.price, Width.energy]
        | some a =>
          simp only [Width.price, Width.width, zero_mul, neg_zero, zero_add]
          have he := hlin a (e x); rw [e.symm_apply_apply] at he; rw [he]
      unfold target; rw [hnorm, hsplit]; ring
    let lam (m : ℕ) : ℝ := w₀ + (scale m)⁻¹
    have hlam_pos (m : ℕ) : 0 < lam m := add_pos_of_nonneg_of_pos hw₀ (inv_pos.mpr (scale_pos m))
    have hlam_tend : Tendsto lam atTop (𝓝 w₀) := by
      simpa only [add_zero] using tendsto_const_nhds.add inv_zero
    let approx (m : ℕ) (z : Vec d) : ℝ :=
      lam m * ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) +
        ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * z k) - t j|
    have hwords (m : ℕ) : ∃ y : Fin n → Vec d,
        (∀ i, y i ∈ Ks) ∧ (∑ i, y i) = (n : ℝ) • Pointwise.centroid Ks ∧
        ∑ i, approx m (y i) ≤ (n : ℝ) * ∫ z, approx m z ∂uniform volume Ks := by
      let um (j : I) : Vec d := fun k => (w₁ j / lam m) * u j k
      let tm (j : I) : ℝ := (w₁ j / lam m) * t j
      obtain ⟨y, hy, hs, hl⟩ := unit_tuple um tm
      refine ⟨y, hy, hs, ?_⟩
      have hfac (z : Vec d) :
          approx m z = lam m * (((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) +
            ∑ j : I, |(∑ k : Fin d, um j k * z k) - tm j|) := by
        unfold approx; rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (∑ k : Fin d, um j k * z k) - tm j =
            (w₁ j / lam m) * ((∑ k : Fin d, u j k * z k) - t j) := by
          unfold um tm; rw [mul_sub, Finset.mul_sum]
          refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => by ring) rfl
        rw [h1, abs_mul, abs_of_nonneg (div_nonneg (hw₁ j) (hlam_pos m).le),
          ← mul_assoc, mul_div_cancel₀ _ (hlam_pos m).ne']
      simp only [hfac, ← Finset.mul_sum, integral_const_mul]
      rw [mul_left_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left hl (hlam_pos m).le
    choose y hy hs hl using hwords
    obtain ⟨y₀, _, φ, hφ, ht⟩ :=
      (isCompact_pi_infinite (fun _ : Fin n => hks.1)).isSeqCompact (x := y) hy
    have hy₀_mem (i : Fin n) : y₀ i ∈ Ks :=
      hks.1.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
        (Eventually.of_forall fun m => hy (φ m) i)
    have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • Pointwise.centroid Ks :=
      tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y₀).comp ht)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
    have hpt_tend {z : ℕ → Vec d} {z₀ : Vec d} (hz : Tendsto z atTop (𝓝 z₀)) :
        Tendsto (fun m => approx (φ m) (z m)) atTop (𝓝 (target z₀)) := by
      unfold approx target
      have hE := ((show Continuous (fun v : Vec d => (d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (v k) ^ 2) by fun_prop).tendsto z₀).comp hz
      have hT := ((show Continuous (fun v : Vec d => ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * v k) - t j|) by fun_prop).tendsto z₀).comp hz
      exact ((hlam_tend.comp hφ.tendsto_atTop).mul hE).add hT
    have hint : Tendsto (fun m => ∫ z, approx (φ m) z ∂uniform volume Ks) atTop
        (𝓝 (∫ z, target z ∂uniform volume Ks)) := by
      have := hks.prob volume
      let B : ℝ := (w₀ + 1) * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
        ∑ j : I, w₁ j * ((∑ k : Fin d, |u j k| * (R : ℝ)) + |t j|)
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun m => (show Continuous (approx (φ m)) by unfold approx; fun_prop).aestronglyMeasurable)
        (integrable_const B) ?_ ?_
      · intro m
        filter_upwards [hks.support volume] with z hz
        rw [Real.norm_eq_abs]; unfold approx
        have hlam_le : lam (φ m) ≤ w₀ + 1 :=
          add_le_add le_rfl (inv_le_one_of_one_le₀ (scale_one (φ m)))
        have ht1 : |lam (φ m) * ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2)| ≤
            (w₀ + 1) * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) := by
          rw [abs_mul, abs_of_pos (hlam_pos _)]
          exact mul_le_mul hlam_le (hEbound z hz) (abs_nonneg _) (by linarith)
        have ht2 : abs (∑ j : I, w₁ j * |(∑ k : Fin d, u j k * z k) - t j|) ≤
            ∑ j : I, w₁ j * ((∑ k : Fin d, |u j k| * (R : ℝ)) + |t j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw₁ j), abs_abs]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (hw₁ j)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hKbound z hz k) (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
      · exact Eventually.of_forall fun z => hpt_tend (z := fun _ => z) tendsto_const_nhds
    have hlim_lhs := tendsto_finsetSum Finset.univ fun i _ =>
      hpt_tend (((continuous_apply i).tendsto y₀).comp ht)
    have hfinal : ∑ i, target (y₀ i) ≤ (n : ℝ) * ∫ z, target z ∂uniform volume Ks :=
      le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ))
        (Eventually.of_forall fun m => hl (φ m))
    let x : Fin n → V d := fun i => e.symm (y₀ i)
    refine ⟨x, ⟨fun i => ?_, ?_⟩, ?_⟩
    · have hm : y₀ i ∈ e '' Cs := hCs_img.symm ▸ hy₀_mem i
      obtain ⟨w', hw', he⟩ := hm; dsimp only [x]; rw [← he, e.symm_apply_apply]; exact hw'
    · dsimp only [x]
      rw [← map_sum, hy₀_sum, ← hCs_img, Pointwise.centroid_image hCs e, map_smul,
        e.symm_apply_apply, Nat.cast_smul_eq_nsmul]
    · rw [← hCs_img, ← uniform_image (show Body Cs from hCs) volume volume e,
        integral_map e.continuous.measurable.aemeasurable htarget_cont.aestronglyMeasurable] at hfinal
      have hL : ∑ i, target (y₀ i) =
          (n : ℝ) * (w₀ * ((d : ℝ) * (R : ℝ) ^ 2)) + ∑ i, ∑ j : I, w j * Width.price (q j) (x i) := by
        have hi (i : Fin n) : target (y₀ i) =
            w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * Width.price (q j) (x i) := by
          simpa only [x, e.apply_symm_apply] using htarget_eq (x i)
        simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hI : (∫ z, target (e z) ∂uniform volume Cs) =
          w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn Cs := by
        have := uniformOn_probability hCs
        simp only [htarget_eq]
        rw [show uniform volume Cs = uniformOn Cs from rfl,
          integral_add (integrable_const _)
            (integrable_finsetSum _ fun j _ => (int_on_body hCs (Width.price_cont (q j))).const_mul _),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun j _ => (int_on_body hCs (Width.price_cont (q j))).const_mul _]
        congr 1; exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hL, hI, mul_add] at hfinal
      have hp : ∑ i, ∑ j : I, w j * Width.pay Cs (q j) (x i) =
          (∑ i, ∑ j : I, w j * Width.price (q j) (x i)) -
            (n : ℝ) * ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn Cs := by
        simp only [Width.pay, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  -- Step 3: Translate TestPrices n Cs back to C
  intro I _ q w hw
  let q' : I → Option (Width.Cut d) := fun j => (q j).map fun a => (a.1, a.2 + a.1 z0)
  obtain ⟨y, ⟨hy, hysum⟩, hpay⟩ := hCs_prices I q' w hw
  let x : Fin n → V d := fun i => y i - z0
  have hmem (i : Fin n) : x i ∈ C := by
    obtain ⟨w', hw', he⟩ := hy i; change y i - z0 ∈ C; rw [← he, add_sub_cancel_left]; exact hw'
  have hcent : ∫ z, z ∂uniformOn Cs = z0 + ∫ z, z ∂uniformOn C := by
    have := uniformOn_probability hc
    have hmap := integral_map (μ := uniformOn C) (φ := fun x : V d => z0 + x) (f := fun z : V d => z)
      (by fun_prop : Continuous fun x : V d => z0 + x).measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [← translate_law hc z0, hmap, integral_add (integrable_const _) (id_int hc),
      integral_const, probReal_univ, one_smul]
  have hsum : ∑ i, x i = n • ∫ z, z ∂uniformOn C := by
    have : ∑ i, x i = (∑ i, y i) - n • z0 := by simp [x, Finset.sum_sub_distrib]
    change ∑ i, y i = n • ∫ z, z ∂uniformOn Cs at hysum
    rw [this, hysum, hcent, nsmul_add, add_sub_cancel_left]
  refine ⟨x, ⟨hmem, hsum⟩, ?_⟩
  have hpay_eq : ∑ i, ∑ j : I, w j * Width.pay C (q j) (x i) =
      ∑ i, ∑ j : I, w j * Width.pay Cs (q' j) (y i) := by
    have hj (j : I) :
        (∑ i, Width.pay C (q j) (x i)) = ∑ i, Width.pay Cs (q' j) (y i) := by
      cases hq : q j with
      | none =>
        have hq' : q' j = none := by simp [q', hq]
        rw [hq']
        have hsq (w' : V d) : Width.energy (w' - z0) =
            Width.energy w' - 2 * @inner ℝ (V d) _ w' z0 + Width.energy z0 := by
          unfold Width.energy; rw [norm_sub_sq_real]
        have hint : (∫ z, Width.energy z ∂uniformOn C) =
            (∫ z, Width.energy z ∂uniformOn Cs) - 2 * @inner ℝ (V d) _ (∫ z, z ∂uniformOn Cs) z0 +
              Width.energy z0 := by
          have := uniformOn_probability hc
          have hEcont : Continuous (Width.energy (d := d)) := by unfold Width.energy; fun_prop
          have heq : (∫ z, Width.energy z ∂uniformOn Cs) =
              ∫ z, Width.energy (z + z0) ∂uniformOn C := by
            rw [← translate_law hc z0, integral_map (by fun_prop : Continuous fun x : V d => z0 + x).measurable.aemeasurable
              hEcont.aestronglyMeasurable]
            exact integral_congr_ae (Eventually.of_forall fun z => by simp [add_comm])
          have hadd : (∫ z, Width.energy (z + z0) ∂uniformOn C) =
              (∫ z, Width.energy z ∂uniformOn C) + 2 * @inner ℝ (V d) _ (∫ z, z ∂uniformOn C) z0 +
                Width.energy z0 := by
            have hi1 := int_on_body hc hEcont
            have hi2 : Integrable (fun z : V d => 2 * @inner ℝ (V d) _ z z0) (uniformOn C) :=
              (((innerSL ℝ z0).integrable_comp (id_int hc)).const_mul 2).congr
                (Eventually.of_forall fun z => by simp [real_inner_comm])
            calc
              (∫ z, Width.energy (z + z0) ∂uniformOn C)
                = ∫ z, (Width.energy z + 2 * @inner ℝ (V d) _ z z0 + Width.energy z0) ∂uniformOn C :=
                  integral_congr_ae (Eventually.of_forall fun z => by dsimp only; unfold Width.energy; rw [norm_add_sq_real])
              _ = _ := by
                rw [integral_add (f := fun z : V d => Width.energy z + 2 * @inner ℝ (V d) _ z z0)
                    (hi1.add hi2) (integrable_const _), integral_add hi1 hi2,
                  integral_const_mul, integral_const, probReal_univ, one_smul]
                congr 1; congr 1
                have hi := (innerSL ℝ z0).integral_comp_comm (id_int hc)
                simp only [innerSL_apply_apply] at hi
                simpa [real_inner_comm] using hi
          rw [heq, hadd, hcent, inner_add_left, real_inner_self_eq_norm_sq]
          unfold Width.energy; ring
        have hsum_in : ∑ i, @inner ℝ (V d) _ (y i) z0 =
            (n : ℝ) * @inner ℝ (V d) _ (∫ z, z ∂uniformOn Cs) z0 := by
          change ∑ i, y i = n • ∫ z, z ∂uniformOn Cs at hysum
          rw [← sum_inner, hysum, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
        simp only [Width.pay, Width.price, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, x, hsq, hint,
          integral_neg, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_in]
        ring
      | some a =>
        have hq' : q' j = some (a.1, a.2 + a.1 z0) := by simp [q', hq]
        rw [hq']
        have hpt (w' : V d) : |a.1 (w' - z0) - a.2| = |a.1 w' - (a.2 + a.1 z0)| := by
          rw [map_sub]; ring_nf
        have hint : (∫ z, |a.1 z - a.2| ∂uniformOn C) =
            ∫ z, |a.1 z - (a.2 + a.1 z0)| ∂uniformOn Cs := by
          rw [← translate_law hc z0, integral_map (by fun_prop : Continuous fun x : V d => z0 + x).measurable.aemeasurable
            (by fun_prop : Continuous fun z : V d => |a.1 z - (a.2 + a.1 z0)|).aestronglyMeasurable]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [map_add]; ring_nf
        simp only [Width.pay, Width.price, Width.width, x, hpt, hint]
    rw [Finset.sum_comm, show (∑ i, ∑ j : I, w j * Width.pay Cs (q' j) (y i)) =
      ∑ j : I, ∑ i, w j * Width.pay Cs (q' j) (y i) from Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hj j]
  linarith

theorem pureLattice_iff (d n : ℕ) (hn : 2 ≤ n) :
    PureLatticeCheck d n ↔ ∀ C : Set (V d), IsConvexBody C → CompletelyMixable n (uniformOn C) :=
  ⟨fun h C hc => (exact_iff C hc n).mp
    ((Width.prices_exact hc (by omega)).mp (testPrices_of_pureLattice h hc)),
   fun h => pureLattice_of_energyCutLog ((energyCutLog_iff d n hn).mpr h)⟩

theorem pureLattice_reduction : WangProblem ↔ ∀ d ≥ 2, PureLatticeCheck d (d + 1) := by
  rw [energyCutLog_reduction]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  rw [energyCutLog_iff d (d + 1) (by omega), pureLattice_iff d (d + 1) (by omega)]

theorem pureLattice_split (D : ℕ)
    (hhigh : ∀ d ≥ D, ∀ C : Set (V d), IsConvexBody C →
      CompletelyMixable (d + 1) (uniformOn C)) :
    WangProblem ↔ ∀ d : ℕ, 2 ≤ d → d < D → PureLatticeCheck d (d + 1) := by
  rw [energyCutLog_split D hhigh]
  refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun _ => ?_
  rw [energyCutLog_iff d (d + 1) (by omega), pureLattice_iff d (d + 1) (by omega)]

theorem pureLattice_planar_22 : PureLatticeCheck 2 22 :=
  (pureLattice_iff 2 22 (by decide)).mpr fun C hc => planar_22 C hc 22 le_rfl

theorem pureLattice_spatial_192 : PureLatticeCheck 3 192 :=
  (pureLattice_iff 3 192 (by decide)).mpr fun C hc => spatial_192 C hc 192 le_rfl

theorem pureLattice_four_1540 : PureLatticeCheck 4 1540 :=
  (pureLattice_iff 4 1540 (by decide)).mpr fun C hc => four_1540 C hc 1540 le_rfl

end Wang.Grid
