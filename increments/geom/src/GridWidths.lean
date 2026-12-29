import GridLimit
import CommonPrices
import ReserveChoice

/-! The finite integer test can be restricted to a single concave quadratic
energy price plus finitely many nonnegative integer hyperplane-deviation
cuts, keeping the same signed coordinate bounds. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal
namespace Wang.Grid

structure GridCut (d : ℕ) where
  normal : Site d
  offset : ℤ
  weight : ℕ

variable {d n : ℕ}

def energyPrice (r : ℤ) (a : Site d) : ℤ :=
  (d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2

def cutPrice (c : GridCut d) (a : Site d) : ℤ :=
  (c.weight : ℤ) * |(∑ j : Fin d, c.normal j * a j) - c.offset|

def structuredPrice (r : ℤ) (c₀ : ℕ) (cuts : List (GridCut d)) (a : Site d) : ℤ :=
  (c₀ : ℤ) * energyPrice r a + (cuts.map (fun c => cutPrice c a)).sum

lemma energyPrice_nonneg {r : ℤ} {a : Site d} (ha : ∀ j, |a j| ≤ r) :
    0 ≤ energyPrice r a := by
  by_cases hd : d = 0
  · subst hd; simp [energyPrice]
  have hle : ∑ j : Fin d, (a j) ^ 2 ≤ ∑ _ : Fin d, r ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs (a j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  unfold energyPrice
  linarith

lemma cutPrice_nonneg (c : GridCut d) (a : Site d) : 0 ≤ cutPrice c a :=
  mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

lemma structuredPrice_nonneg {r : ℤ} {a : Site d} (c₀ : ℕ) (cuts : List (GridCut d))
    (ha : ∀ j, |a j| ≤ r) : 0 ≤ structuredPrice r c₀ cuts a := by
  apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) (energyPrice_nonneg ha))
  refine List.sum_nonneg ?_
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact cutPrice_nonneg c a

/-- A structured integer lattice test: only one inverted squared norm and
finitely many absolute-value hyperplane deviations are priced. -/
def EnergyCutCheck (d n : ℕ) : Prop :=
  ∀ A : Finset (Site d), A.Nonempty → Rounded A →
  ∀ r : ℤ, (∀ a ∈ near A, ∀ j, |a j| ≤ r) →
  ∀ (c₀ : ℕ) (cuts : List (GridCut d)),
    ∃ b : Fin n → Site d, (∀ i, b i ∈ near A) ∧
      (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
        (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
          n * ∑ a ∈ near A, (r + s * a j + 1)) ∧
      (A.card : ℤ) * ∑ i, structuredPrice r c₀ cuts (b i) ≤
        n * ∑ a ∈ near A, structuredPrice r c₀ cuts a

theorem check_implies_energyCut (h : Check d n) : EnergyCutCheck d n := by
  intro A ha hround r hr c₀ cuts
  exact h A ha hround r hr (structuredPrice r c₀ cuts)
    (fun a ha' => structuredPrice_nonneg c₀ cuts (hr a ha'))

private def realEnergy (R : ℤ) (y : Vec d) : ℝ :=
  (d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (y j) ^ 2

private def realCut (p : ℕ) (v : Site d) (s : ℤ) (y : Vec d) : ℝ :=
  (p : ℝ) * |(∑ j : Fin d, (v j : ℝ) * y j) - (s : ℝ)|

private def realStruct (R : ℤ) (c₀ : ℕ) (L : List (ℕ × Site d × ℤ)) (y : Vec d) : ℝ :=
  (c₀ : ℝ) * realEnergy R y + (L.map (fun t => realCut t.1 t.2.1 t.2.2 y)).sum

private lemma realStruct_cont (R : ℤ) (c₀ : ℕ) (L : List (ℕ × Site d × ℤ)) :
    Continuous (realStruct R c₀ L) := by
  unfold realStruct realEnergy realCut
  refine Continuous.add (by fun_prop) ?_
  induction L with
  | nil => exact continuous_const
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    fun_prop

private lemma scale_cut_list (m : ℕ) (L : List (ℕ × Site d × ℤ)) (a : Site d) :
    ((L.map (fun t =>
      cutPrice ⟨t.2.1, ((m : ℤ) + 1) * t.2.2, t.1 * (m + 1)⟩ a)).sum : ℝ) =
    (scale m) ^ 2 * (L.map (fun t => realCut t.1 t.2.1 t.2.2 (pos m a))).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, ih, List.map_cons, List.sum_cons, mul_add]
    have hs : 0 < scale m := scale_pos m
    unfold cutPrice realCut pos
    simp only [Pi.smul_apply, smul_eq_mul, cast, Int.cast_mul, Int.cast_natCast,
      Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_add, Int.cast_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac :
        (∑ j : Fin d, (hd.2.1 j : ℝ) * (a j : ℝ)) - ((m : ℝ) + 1) * (hd.2.2 : ℝ) =
        scale m * ((∑ j : Fin d, (hd.2.1 j : ℝ) * ((scale m)⁻¹ * (a j : ℝ))) - (hd.2.2 : ℝ)) := by
      rw [mul_sub, Finset.mul_sum]
      refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
      field_simp [hs.ne']
    rw [hfac, abs_mul, abs_of_pos hs]
    unfold scale
    ring

private lemma structured_scale (R : ℤ) (c₀ : ℕ) (L : List (ℕ × Site d × ℤ))
    (m : ℕ) (a : Site d) :
    (structuredPrice (bound R m) c₀
      (L.map (fun t => ⟨t.2.1, ((m : ℤ) + 1) * t.2.2, t.1 * (m + 1)⟩)) a : ℝ) =
    (scale m) ^ 2 * realStruct R c₀ L (pos m a) := by
  have hs : 0 < scale m := scale_pos m
  unfold structuredPrice realStruct
  rw [Int.cast_add, mul_add, List.map_map]
  change _ + ((L.map (fun t =>
    cutPrice ⟨t.2.1, ((m : ℤ) + 1) * t.2.2, t.1 * (m + 1)⟩ a)).sum : ℝ) = _
  rw [scale_cut_list]
  congr 1
  unfold energyPrice realEnergy pos
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_sum,
    bound_cast, Pi.smul_apply, smul_eq_mul, cast]
  have hsum :
      (∑ j : Fin d, ((scale m)⁻¹ * (a j : ℝ)) ^ 2) =
      ((scale m) ^ 2)⁻¹ * ∑ j : Fin d, (a j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, inv_pow]
  rw [hsum]
  field_simp [hs.ne']

private lemma box_and_body {K : Set (Vec d)} (hk : Body K) :
    ∃ R : ℤ, 0 ≤ R ∧ (∀ m, ∀ a ∈ outer hk m, ∀ j, |a j| ≤ bound R m) ∧
      (∀ y ∈ K, ∀ j, |y j| ≤ (R : ℝ)) := by
  obtain ⟨R₀, hR₀⟩ := box hk
  let R : ℤ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hR (m : ℕ) (a : Site d) (ha : a ∈ outer hk m) (j : Fin d) : |a j| ≤ bound R m :=
    (hR₀ m a ha j).trans (by
      unfold bound
      exact mul_le_mul_of_nonneg_left (le_max_left R₀ 0) (by omega))
  refine ⟨R, hR0, hR, fun y hy j => ?_⟩
  have hle (m : ℕ) : |pos m (cell m y) j| ≤ (R : ℝ) := by
    have ha : cell m y ∈ outer hk m := subset_near _ ((sites_mem hk m).mpr ⟨y, hy, rfl⟩)
    have hh : |(cell m y j : ℝ)| ≤ (bound R m : ℝ) := by exact_mod_cast hR m _ ha j
    rw [bound_cast] at hh
    change |(scale m)⁻¹ * (cell m y j : ℝ)| ≤ (R : ℝ)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos m)), inv_mul_le_iff₀ (scale_pos m)]
    exact hh
  have ht : Tendsto (fun m => |pos m (cell m y) j|) atTop (𝓝 |y j|) :=
    ((continuous_abs.comp (continuous_apply j)).tendsto y).comp (pos_limit y)
  exact le_of_tendsto ht (Eventually.of_forall hle)

private lemma realStruct_tuple {K : Set (Vec d)} (hk : Body K) (h : EnergyCutCheck d n)
    {R : ℤ} (hR : ∀ m, ∀ a ∈ outer hk m, ∀ j, |a j| ≤ bound R m)
    (c₀ : ℕ) (L : List (ℕ × Site d × ℤ)) :
    ∃ x : Fin n → Vec d, (∀ i, x i ∈ K) ∧ (∑ i, x i) = (n : ℝ) • Pointwise.centroid K ∧
      ∑ i, realStruct R c₀ L (x i) ≤ (n : ℝ) * ∫ y, realStruct R c₀ L y ∂uniform volume K := by
  let G := realStruct R c₀ L
  have hG : Continuous G := realStruct_cont R c₀ L
  have hword (m : ℕ) : ∃ z : Fin n → Vec d,
      (∀ i, ∃ a ∈ outer hk m, z i = pos m a) ∧
      volume.real K * ∑ i, G (z i) ≤ (n : ℝ) * quad hk m G ∧
      ∀ j s, s = 1 ∨ s = -1 → low hk m z (affine R j s) := by
    let cuts := L.map (fun t =>
      (⟨t.2.1, ((m : ℤ) + 1) * t.2.2, t.1 * (m + 1)⟩ : GridCut d))
    obtain ⟨b, hb, hc, hf⟩ := h _ (sites_nonempty hk m) (sites_round hk m)
      (bound R m) (hR m) c₀ cuts
    refine ⟨fun i => pos m (b i), fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
    · have hs : 0 < (scale m) ^ 2 := pow_pos (scale_pos m) 2
      have hfr : ((sites hk m).card : ℝ) * ∑ i, (structuredPrice (bound R m) c₀ cuts (b i) : ℝ) ≤
          (n : ℝ) * ∑ a ∈ outer hk m, (structuredPrice (bound R m) c₀ cuts a : ℝ) := by
        exact_mod_cast hf
      have hrew (a : Site d) : (structuredPrice (bound R m) c₀ cuts a : ℝ) =
          (scale m) ^ 2 * G (pos m a) := structured_scale R c₀ L m a
      simp only [hrew, ← Finset.mul_sum] at hfr
      have hdiv : ((sites hk m).card : ℝ) * ∑ i, G (pos m (b i)) ≤
          (n : ℝ) * ∑ a ∈ outer hk m, G (pos m a) := by
        have : (scale m) ^ 2 * (((sites hk m).card : ℝ) * ∑ i, G (pos m (b i))) ≤
            (scale m) ^ 2 * ((n : ℝ) * ∑ a ∈ outer hk m, G (pos m a)) := by linarith
        exact le_of_mul_le_mul_left this hs
      have hnn : 0 ≤ ∑ i, G (pos m (b i)) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hst : 0 ≤ (structuredPrice (bound R m) c₀ cuts (b i) : ℝ) := by
          exact_mod_cast structuredPrice_nonneg c₀ cuts (hR m _ (hb i))
        rw [structured_scale] at hst
        exact nonneg_of_mul_nonneg_right hst hs
      have hw := (weight_pos d m).le
      calc
        volume.real K * ∑ i, G (pos m (b i))
          ≤ (weight d m * (sites hk m).card) * ∑ i, G (pos m (b i)) :=
            mul_le_mul_of_nonneg_right (inner_mass hk m) hnn
        _ = weight d m * (((sites hk m).card : ℝ) * ∑ i, G (pos m (b i))) := by ring
        _ ≤ weight d m * ((n : ℝ) * ∑ a ∈ outer hk m, G (pos m a)) :=
            mul_le_mul_of_nonneg_left hdiv hw
        _ = (n : ℝ) * quad hk m G := by unfold quad; ring
    · intro j s hs
      have ht := scale_pos m
      let p : Site d → ℤ := fun a => bound R m + s * a j
      apply low_transfer hk b p (fun a => p a + 1) (hc j s hs)
      · intro i
        have hu := abs_le.mp (hR m _ (hb i) j)
        unfold p
        rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
      · intro i
        rw [affine_scaled]
        exact le_add_of_nonneg_right (inv_pos.mpr ht).le
      · intro a _
        rw [affine_scaled, Int.cast_add, Int.cast_one, mul_add, mul_one]
  choose z hz hl he using hword
  have hb : IsCompact (patch K) := hk.1.cthickening
  have hm (m : ℕ) (i : Fin n) : z m i ∈ patch K := by
    obtain ⟨a, ha, hy⟩ := hz m i
    rw [hy]
    exact outer_patch hk m ha
  obtain ⟨x, _, φ, hφ, ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin n => hb)).isSeqCompact (x := z) hm
  refine ⟨x, fun i => ?_, ?_, ?_⟩
  · exact outer_limit hk (fun m => hz (φ m) i) hφ.tendsto_atTop
      (((continuous_apply i).tendsto x).comp ht)
  · funext j
    have hs (s : ℤ) (hs : s = 1 ∨ s = -1) :
        (n : ℝ) * R + (s : ℝ) * (∑ i, x i j) ≤
          (n : ℝ) * ((R : ℝ) + (s : ℝ) * Pointwise.centroid K j) := by
      have ha := low_limit hk (g := affine R j s) (by unfold affine; fun_prop)
        hφ.tendsto_atTop ht (fun m => he m j s hs)
      rw [affine_integral hk] at ha
      simpa only [affine, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using ha
    have h₁ := hs 1 (Or.inl rfl)
    have h₂ := hs (-1) (Or.inr rfl)
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at h₁ h₂
    linarith only [h₁, h₂]
  · have hc : Continuous (fun y : Fin n → Vec d => ∑ i, G (y i)) :=
      continuous_finsetSum _ fun i _ => hG.comp (continuous_apply i)
    have hh : volume.real K * ∑ i, G (x i) ≤ (n : ℝ) * ∫ y in K, G y :=
      le_of_tendsto_of_tendsto (((hc.tendsto x).comp ht).const_mul (volume.real K))
        (((quadrature hk hG).const_mul (n : ℝ)).comp hφ.tendsto_atTop)
        (Eventually.of_forall fun m => hl (φ m))
    have hv : 0 < volume.real K := ENNReal.toReal_pos (Pointwise.body_positive hk).ne'
      hk.1.measure_lt_top.ne
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
      mul_left_comm (n : ℝ), le_inv_mul_iff₀ hv]
    exact hh

private lemma int_floor_div_tendsto (a : ℝ) :
    Tendsto (fun m : ℕ => (⌊scale m * a⌋ : ℝ) / scale m) atTop (𝓝 a) := by
  have hlow : ∀ m : ℕ, a - (scale m)⁻¹ ≤ (⌊scale m * a⌋ : ℝ) / scale m := fun m => by
    have hs := scale_pos m
    have h1 := (Int.lt_floor_add_one (scale m * a)).le
    have h2 : a - (scale m)⁻¹ = (scale m * a - 1) / scale m := by field_simp [hs.ne']
    rw [h2, div_le_div_iff_of_pos_right hs]
    linarith
  have hup : ∀ m : ℕ, (⌊scale m * a⌋ : ℝ) / scale m ≤ a := fun m => by
    have hs := scale_pos m
    exact (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hl : Tendsto (fun m : ℕ => a - (scale m)⁻¹) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub inv_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

private lemma nat_floor_div_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => (⌊scale m * a⌋₊ : ℝ) / scale m) atTop (𝓝 a) := by
  have heq : (fun m : ℕ => (⌊scale m * a⌋₊ : ℝ) / scale m) =
      fun m : ℕ => (⌊scale m * a⌋ : ℝ) / scale m := by
    funext m
    congr 1
    have hnn : 0 ≤ scale m * a := mul_nonneg (scale_pos m).le ha
    have hz : (⌊scale m * a⌋₊ : ℤ) = ⌊scale m * a⌋ :=
      (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
        by exact_mod_cast Nat.lt_floor_add_one (scale m * a)⟩).symm
    exact_mod_cast hz
  exact heq ▸ int_floor_div_tendsto a

private lemma nat_floor_div_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ (⌊scale m * a⌋₊ : ℝ) / scale m ∧ (⌊scale m * a⌋₊ : ℝ) / scale m ≤ a := by
  have hs := scale_pos m
  refine ⟨div_nonneg (Nat.cast_nonneg _) hs.le, ?_⟩
  rw [div_le_iff₀ hs, mul_comm a (scale m)]
  exact Nat.floor_le (mul_nonneg hs.le ha)

private lemma int_floor_div_abs_le (a : ℝ) (m : ℕ) :
    |(⌊scale m * a⌋ : ℝ) / scale m| ≤ |a| + 1 := by
  have hs := scale_pos m
  have hi : (scale m)⁻¹ ≤ 1 := inv_le_one m
  rw [abs_le]
  constructor
  · have h1 := (Int.lt_floor_add_one (scale m * a)).le
    have h2 : a - (scale m)⁻¹ ≤ (⌊scale m * a⌋ : ℝ) / scale m := by
      have he : a - (scale m)⁻¹ = (scale m * a - 1) / scale m := by field_simp [hs.ne']
      rw [he, div_le_div_iff_of_pos_right hs]
      linarith
    linarith [neg_abs_le a]
  · have h2 : (⌊scale m * a⌋ : ℝ) / scale m ≤ a :=
      (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [le_abs_self a]

private lemma testPrices_of_energyCut (h : EnergyCutCheck d n)
    {C : Set (V d)} (hc : IsConvexBody C) : Width.TestPrices n C := by
  let e : V d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hk : Body (e '' C) := (show Body C from hc).image e
  obtain ⟨R, hR0, hR, hK⟩ := box_and_body hk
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
    w₀ * realEnergy R y + ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * y k) - t j|
  have htarget_cont : Continuous target := by
    unfold target realEnergy
    fun_prop
  have hlin (a : Width.Cut d) (y : Vec d) :
      a.1 (e.symm y) = ∑ k : Fin d, a.1 (e.symm (Pi.single k 1)) * y k := by
    have hy : y = ∑ k : Fin d, y k • (Pi.single k (1 : ℝ) : Vec d) := by
      calc
        y = ∑ k : Fin d, (Pi.single k (y k) : Vec d) := (Finset.univ_sum_single y).symm
        _ = ∑ k : Fin d, y k • (Pi.single k (1 : ℝ) : Vec d) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [hy]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have htarget_eq (x : V d) :
      target (e x) = w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * Width.price (q j) x := by
    have hnorm : ∑ k : Fin d, (e x k) ^ 2 = Width.energy x := by
      rw [Width.energy, EuclideanSpace.real_norm_sq_eq]
      rfl
    have hsplit : ∑ j : I, w j * Width.price (q j) x =
        -(w₀ * Width.energy x) + ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * e x k) - t j| := by
      unfold w₀ w₁ u t
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hq : q j with
      | none => simp [Width.price, Width.energy]
      | some a =>
        simp only [Width.price, Width.width, zero_mul, neg_zero, zero_add]
        have he := hlin a (e x)
        rw [e.symm_apply_apply] at he
        rw [he]
    unfold target realEnergy
    rw [hnorm, hsplit]
    ring
  let p₀ (m : ℕ) : ℕ := ⌊scale m * w₀⌋₊
  let p₁ (m : ℕ) (j : I) : ℕ := ⌊scale m * w₁ j⌋₊
  let v (m : ℕ) (j : I) : Site d := fun k => ⌊scale m * u j k⌋
  let s (m : ℕ) (j : I) : ℤ := ⌊scale m * t j⌋
  let L (m : ℕ) : List (ℕ × Site d × ℤ) :=
    (Finset.univ : Finset I).toList.map fun j => (p₁ m j, v m j, s m j)
  let approx (m : ℕ) (y : Vec d) : ℝ :=
    ((scale m) ^ 2)⁻¹ * realStruct R (p₀ m * (m + 1)) (L m) y
  have happrox_eq (m : ℕ) (y : Vec d) :
      approx m y = ((p₀ m : ℝ) / scale m) * realEnergy R y +
        ∑ j : I, ((p₁ m j : ℝ) / scale m) *
          |(∑ k : Fin d, ((v m j k : ℝ) / scale m) * y k) - ((s m j : ℝ) / scale m)| := by
    have hs : 0 < scale m := scale_pos m
    have hsm : ((m + 1 : ℕ) : ℝ) = scale m := by simp [scale]
    unfold approx realStruct L
    rw [List.map_map]
    change (scale m ^ 2)⁻¹ * (↑(p₀ m * (m + 1)) * realEnergy R y +
      ((Finset.univ : Finset I).toList.map
        (fun j => realCut (p₁ m j) (v m j) (s m j) y)).sum) = _
    rw [Finset.sum_map_toList]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [Nat.cast_mul, hsm]
      field_simp [hs.ne']
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold realCut
      have hfac :
          (∑ k : Fin d, (v m j k : ℝ) * y k) - (s m j : ℝ) =
          scale m * ((∑ k : Fin d, ((v m j k : ℝ) / scale m) * y k) - ((s m j : ℝ) / scale m)) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_; field_simp [hs.ne']
        · field_simp [hs.ne']
      rw [hfac, abs_mul, abs_of_pos hs]
      field_simp [hs.ne']
  have happrox_cont (m : ℕ) : Continuous (approx m) :=
    continuous_const.mul (realStruct_cont R _ _)
  have happrox_tendsto {y : ℕ → Vec d} {y₀ : Vec d} {φ : ℕ → ℕ}
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto y atTop (𝓝 y₀)) :
      Tendsto (fun m => approx (φ m) (y m)) atTop (𝓝 (target y₀)) := by
    simp only [happrox_eq]
    have hE : Tendsto (fun m => realEnergy R (y m)) atTop (𝓝 (realEnergy R y₀)) :=
      ((show Continuous (realEnergy R) by unfold realEnergy; fun_prop).tendsto y₀).comp hy
    have h1 := ((nat_floor_div_tendsto hw₀).comp hφ).mul hE
    have h2 : Tendsto (fun m => ∑ j : I, ((p₁ (φ m) j : ℝ) / scale (φ m)) *
        |(∑ k : Fin d, ((v (φ m) j k : ℝ) / scale (φ m)) * y m k) - ((s (φ m) j : ℝ) / scale (φ m))|)
        atTop (𝓝 (∑ j : I, w₁ j * |(∑ k : Fin d, u j k * y₀ k) - t j|)) := by
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      refine ((nat_floor_div_tendsto (hw₁ j)).comp hφ).mul ?_
      refine Tendsto.abs (Tendsto.sub ?_ ((int_floor_div_tendsto (t j)).comp hφ))
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      exact ((int_floor_div_tendsto (u j k)).comp hφ).mul (((continuous_apply k).tendsto y₀).comp hy)
    exact h1.add h2
  have hwords (m : ℕ) : ∃ y : Fin n → Vec d,
      (∀ i, y i ∈ e '' C) ∧ (∑ i, y i) = (n : ℝ) • Pointwise.centroid (e '' C) ∧
      ∑ i, approx m (y i) ≤ (n : ℝ) * ∫ z, approx m z ∂uniform volume (e '' C) := by
    obtain ⟨y, hy, hs, hl⟩ := realStruct_tuple hk h hR (p₀ m * (m + 1)) (L m)
    refine ⟨y, hy, hs, ?_⟩
    unfold approx
    simp only [← Finset.mul_sum, integral_const_mul]
    rw [mul_left_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (sq_nonneg _))
  choose y hy hs hl using hwords
  obtain ⟨y₀, _, φ, hφ, ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin n => hk.1)).isSeqCompact (x := y) hy
  have hy₀_mem (i : Fin n) : y₀ i ∈ e '' C :=
    hk.1.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
      (Eventually.of_forall fun m => hy (φ m) i)
  have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • Pointwise.centroid (e '' C) := by
    have hct : Continuous fun z : Fin n → Vec d => ∑ i, z i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    exact tendsto_nhds_unique ((hct.tendsto y₀).comp ht)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
  have hint : Tendsto (fun m => ∫ z, approx (φ m) z ∂uniform volume (e '' C)) atTop
      (𝓝 (∫ z, target z ∂uniform volume (e '' C))) := by
    have := hk.prob volume
    let B : ℝ := w₀ * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
      ∑ j : I, w₁ j * ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1))
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (happrox_cont _).aestronglyMeasurable) (integrable_const B) ?_ ?_
    · intro m
      filter_upwards [hk.support volume] with z hz
      rw [happrox_eq, Real.norm_eq_abs]
      have hzk (k : Fin d) : |z k| ≤ (R : ℝ) := hK z hz k
      have hsq : ∑ k : Fin d, (z k) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
        have hle : ∑ k : Fin d, (z k) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq_abs (z k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hzk k) 2
        simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hle
      have hE : |realEnergy R z| ≤ (d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2 := by
        unfold realEnergy
        have h1 : 0 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by positivity
        have h2 : 0 ≤ ∑ k : Fin d, (z k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
        linarith
      have hP0 := nat_floor_div_le hw₀ (φ m)
      have hterm1 : |((p₀ (φ m) : ℝ) / scale (φ m)) * realEnergy R z| ≤
          w₀ * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) := by
        rw [abs_mul, abs_of_nonneg hP0.1]
        exact mul_le_mul hP0.2 hE (abs_nonneg _) hw₀
      have hterm2 : abs (∑ j : I, ((p₁ (φ m) j : ℝ) / scale (φ m)) *
          |(∑ k : Fin d, ((v (φ m) j k : ℝ) / scale (φ m)) * z k) -
            ((s (φ m) j : ℝ) / scale (φ m))|) ≤
          ∑ j : I, w₁ j * ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have hPj := nat_floor_div_le (hw₁ j) (φ m)
        rw [abs_mul, abs_of_nonneg hPj.1, abs_abs]
        refine mul_le_mul hPj.2 ?_ (abs_nonneg _) (hw₁ j)
        refine (abs_sub _ _).trans (add_le_add ?_ (int_floor_div_abs_le (t j) (φ m)))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (int_floor_div_abs_le (u j k) (φ m)) (hzk k)
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · exact Eventually.of_forall fun z =>
        happrox_tendsto (y := fun _ => z) hφ.tendsto_atTop tendsto_const_nhds
  have hlim_lhs : Tendsto (fun m => ∑ i, approx (φ m) (y (φ m) i)) atTop
      (𝓝 (∑ i, target (y₀ i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      happrox_tendsto hφ.tendsto_atTop (((continuous_apply i).tendsto y₀).comp ht)
  have hfinal : ∑ i, target (y₀ i) ≤ (n : ℝ) * ∫ z, target z ∂uniform volume (e '' C) :=
    le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ))
      (Eventually.of_forall fun m => hl (φ m))
  let x : Fin n → V d := fun i => e.symm (y₀ i)
  refine ⟨x, ⟨fun i => ?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz, he⟩ := hy₀_mem i
    dsimp only [x]
    rw [← he, e.symm_apply_apply]
    exact hz
  · dsimp only [x]
    rw [← map_sum, hy₀_sum, Pointwise.centroid_image hc e, map_smul, e.symm_apply_apply,
      Nat.cast_smul_eq_nsmul]
  · rw [← uniform_image (show Body C from hc) volume volume e,
      integral_map e.continuous.measurable.aemeasurable htarget_cont.aestronglyMeasurable] at hfinal
    have hL : ∑ i, target (y₀ i) =
        (n : ℝ) * (w₀ * ((d : ℝ) * (R : ℝ) ^ 2)) + ∑ i, ∑ j : I, w j * Width.price (q j) (x i) := by
      have hi (i : Fin n) : target (y₀ i) =
          w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * Width.price (q j) (x i) := by
        simpa only [x, e.apply_symm_apply] using htarget_eq (x i)
      simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hI : (∫ z, target (e z) ∂uniform volume C) =
        w₀ * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn C := by
      have := uniformOn_probability hc
      simp only [htarget_eq]
      rw [show uniform volume C = uniformOn C from rfl,
        integral_add (integrable_const _)
          (integrable_finsetSum _ fun j _ => (int_on_body hc (Width.price_cont (q j))).const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun j _ => (int_on_body hc (Width.price_cont (q j))).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rw [hL, hI, mul_add] at hfinal
    have hsub : ∑ i, ∑ j : I, w j * Width.price (q j) (x i) ≤
        (n : ℝ) * ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn C := by linarith
    have hp : ∑ i, ∑ j : I, w j * Width.pay C (q j) (x i) =
        (∑ i, ∑ j : I, w j * Width.price (q j) (x i)) -
          (n : ℝ) * ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn C := by
      simp only [Width.pay, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

theorem energyCut_iff (d n : ℕ) (hn : 2 ≤ n) :
    EnergyCutCheck d n ↔ ∀ C : Set (V d), IsConvexBody C → CompletelyMixable n (uniformOn C) := by
  refine ⟨fun h C hc => (exact_iff C hc n).mp
    ((Width.prices_exact hc (by omega)).mp (testPrices_of_energyCut h hc)), ?_⟩
  intro h
  exact check_implies_energyCut ((check_iff d n hn).mpr h)

theorem check_iff_energyCut (d n : ℕ) (hn : 2 ≤ n) : Check d n ↔ EnergyCutCheck d n := by
  rw [check_iff d n hn, energyCut_iff d n hn]

theorem energyCut_reduction : WangProblem ↔ ∀ d ≥ 2, EnergyCutCheck d (d + 1) := by
  rw [integer_reduction]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  exact check_iff_energyCut d (d + 1) (by omega)

theorem energyCut_split (D : ℕ)
    (hhigh : ∀ d ≥ D, ∀ C : Set (V d), IsConvexBody C →
      CompletelyMixable (d + 1) (uniformOn C)) :
    WangProblem ↔ ∀ d : ℕ, 2 ≤ d → d < D → EnergyCutCheck d (d + 1) := by
  rw [split_at D hhigh]
  refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun _ => ?_
  constructor
  · intro h
    exact (energyCut_iff d (d + 1) (by omega)).mpr fun C hc => by
      have he := (residual_iff hc).mp (h C hc)
      rwa [show d - 1 + 2 = d + 1 by omega] at he
  · intro h C hc
    apply (residual_iff hc).mpr
    rw [show d - 1 + 2 = d + 1 by omega]
    exact (energyCut_iff d (d + 1) (by omega)).mp h C hc

theorem energyCut_planar_22 : EnergyCutCheck 2 22 :=
  (energyCut_iff 2 22 (by decide)).mpr fun C hc => planar_22 C hc 22 le_rfl

theorem energyCut_spatial_192 : EnergyCutCheck 3 192 :=
  (energyCut_iff 3 192 (by decide)).mpr fun C hc => spatial_192 C hc 192 le_rfl

theorem energyCut_four_1540 : EnergyCutCheck 4 1540 :=
  (energyCut_iff 4 1540 (by decide)).mpr fun C hc => four_1540 C hc 1540 le_rfl

end Wang.Grid
