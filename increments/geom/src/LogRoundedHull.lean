import GridWidths
import StripGeometry

/-! Logarithmic Carathéodory rounding for midpoint-rounded lattice sets,
plus a sharpened integer reduction using radius `Nat.clog 2 (d + 1) + 1`,
nonnegative coordinates, and arbitrarily small boundary-to-volume ratio. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d n : ℕ} {C : Set (Vec d)}

lemma dist_link_link {y₁ y₂ q₁ q₂ : Vec d} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (link y₁ y₂ t) (link q₁ q₂ t) ≤ (1 - t) * dist y₁ q₁ + t * dist y₂ q₂ := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hnn : 0 ≤ (1 - t) * dist y₁ q₁ + t * dist y₂ q₂ :=
    add_nonneg (mul_nonneg h1 dist_nonneg) (mul_nonneg ht.1 dist_nonneg)
  refine (dist_pi_le_iff hnn).mpr fun i => ?_
  have hd₁ : |y₁ i - q₁ i| ≤ dist y₁ q₁ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist y₁ q₁ i
  have hd₂ : |y₂ i - q₂ i| ≤ dist y₂ q₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist y₂ q₂ i
  rw [Real.dist_eq]
  change |((1 - t) * y₁ i + t * y₂ i) - ((1 - t) * q₁ i + t * q₂ i)| ≤ _
  rw [show ((1 - t) * y₁ i + t * y₂ i) - ((1 - t) * q₁ i + t * q₂ i) =
    (1 - t) * (y₁ i - q₁ i) + t * (y₂ i - q₂ i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hd₁ h1) (mul_le_mul_of_nonneg_left hd₂ ht.1)

lemma Mid.finset_convex_sum {ι : Type*} [DecidableEq ι]
    (hm : Mid C) (hc : IsCompact C) :
    ∀ (h : ℕ) (S : Finset ι), S.card ≤ 2 ^ h →
      ∀ (z : ι → Vec d), (∀ i ∈ S, z i ∈ C) →
      ∀ (w : ι → ℝ), (∀ i ∈ S, 0 ≤ w i) → (∑ i ∈ S, w i = 1) →
      ∃ p ∈ C, dist (∑ i ∈ S, w i • z i) p ≤ (h : ℝ) := by
  intro h
  induction h with
  | zero =>
    intro S hcard z hz w _ hs
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hs
      norm_num at hs
    have h1 : S.card = 1 := le_antisymm (by simpa using hcard) (Finset.card_pos.mpr hne)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hs ⊢
    exact ⟨z i, hz i (Finset.mem_singleton_self i), by simp [hs]⟩
  | succ h ih =>
    intro S hcard z hz w hn hs
    by_cases hle : S.card ≤ 2 ^ h
    · obtain ⟨p, hp, hd⟩ := ih S hle z hz w hn hs
      exact ⟨p, hp, hd.trans (by push_cast; linarith)⟩
    have hlt : 2 ^ h < S.card := Nat.lt_of_not_ge hle
    obtain ⟨L, hLS, hLcard⟩ := Finset.exists_subset_card_eq hlt.le
    let R := S \ L
    have hRcard : R.card ≤ 2 ^ h := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLS, hLcard]
      have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      omega
    have hdisj : Disjoint L R := disjoint_sdiff_self_right
    have hunion : L ∪ R = S := Finset.union_sdiff_of_subset hLS
    let sL : ℝ := ∑ i ∈ L, w i
    let sR : ℝ := ∑ i ∈ R, w i
    have hsL0 : 0 ≤ sL := Finset.sum_nonneg fun i hi => hn i (hLS hi)
    have hsR0 : 0 ≤ sR := Finset.sum_nonneg fun i hi => hn i (Finset.sdiff_subset hi)
    have hsum_split : sL + sR = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hs]
    have hvec_split : (∑ i ∈ S, w i • z i) =
        (∑ i ∈ L, w i • z i) + (∑ i ∈ R, w i • z i) := by
      rw [← hunion, Finset.sum_union hdisj]
    rcases hsL0.eq_or_lt with hL0 | hLpos
    · have hzero : ∀ i ∈ L, w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hn j (hLS hj)).mp hL0.symm i hi
      have hvec : (∑ i ∈ S, w i • z i) = ∑ i ∈ R, w i • z i := by
        rw [hvec_split, Finset.sum_eq_zero (fun i hi => by simp [hzero i hi]), zero_add]
      obtain ⟨p, hp, hd⟩ := ih R hRcard z (fun i hi => hz i (Finset.sdiff_subset hi))
        w (fun i hi => hn i (Finset.sdiff_subset hi)) (by linarith)
      exact ⟨p, hp, by rw [hvec]; exact hd.trans (by push_cast; linarith)⟩
    rcases hsR0.eq_or_lt with hR0 | hRpos
    · have hzero : ∀ i ∈ R, w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hn j (Finset.sdiff_subset hj)).mp hR0.symm i hi
      have hvec : (∑ i ∈ S, w i • z i) = ∑ i ∈ L, w i • z i := by
        rw [hvec_split, Finset.sum_eq_zero (s := R) (fun i hi => by simp [hzero i hi]), add_zero]
      obtain ⟨p, hp, hd⟩ := ih L hLcard.le z (fun i hi => hz i (hLS hi))
        w (fun i hi => hn i (hLS hi)) (by linarith)
      exact ⟨p, hp, by rw [hvec]; exact hd.trans (by push_cast; linarith)⟩
    let yL : Vec d := ∑ i ∈ L, (w i / sL) • z i
    let yR : Vec d := ∑ i ∈ R, (w i / sR) • z i
    obtain ⟨qL, hqL, hdL⟩ := ih L hLcard.le z (fun i hi => hz i (hLS hi))
      (fun i => w i / sL) (fun i hi => div_nonneg (hn i (hLS hi)) hsL0)
      (by rw [← Finset.sum_div]; exact div_self hLpos.ne')
    obtain ⟨qR, hqR, hdR⟩ := ih R hRcard z (fun i hi => hz i (Finset.sdiff_subset hi))
      (fun i => w i / sR) (fun i hi => div_nonneg (hn i (Finset.sdiff_subset hi)) hsR0)
      (by rw [← Finset.sum_div]; exact div_self hRpos.ne')
    have hsR_mem : sR ∈ Icc (0 : ℝ) 1 := ⟨hsR0, by linarith⟩
    obtain ⟨p, hp, hseg⟩ := hm.segment hc hqL hqR hsR_mem
    have hlink_eq : (∑ i ∈ S, w i • z i) = link yL yR sR := by
      rw [hvec_split, link, show 1 - sR = sL by linarith]
      congr 1
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hLpos.ne']
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hRpos.ne']
    refine ⟨p, hp, ?_⟩
    rw [hlink_eq]
    have hmid := dist_link_link (y₁ := yL) (y₂ := yR) (q₁ := qL) (q₂ := qR) hsR_mem
    calc
      dist (link yL yR sR) p
        ≤ dist (link yL yR sR) (link qL qR sR) + dist (link qL qR sR) p :=
          dist_triangle _ _ _
      _ ≤ ((1 - sR) * dist yL qL + sR * dist yR qR) + 1 := add_le_add hmid hseg
      _ ≤ ((1 - sR) * (h : ℝ) + sR * (h : ℝ)) + 1 :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hdL (sub_nonneg.mpr hsR_mem.2))
            (mul_le_mul_of_nonneg_left hdR hsR_mem.1)) le_rfl
      _ = ((h + 1 : ℕ) : ℝ) := by push_cast; ring

theorem rounded_hull_clog {A : Finset (Site d)} (h : Rounded A) (ha : A.Nonempty)
    {x : Vec d} (hx : x ∈ convexHull ℝ (Cloud A)) :
    ∃ a ∈ A, dist x (cast a) ≤ (Nat.clog 2 (d + 1) : ℝ) := by
  obtain ⟨b, hb⟩ := ha
  have hne : (Cloud A).Nonempty := ⟨cast b, mem_image_of_mem _ hb⟩
  obtain ⟨z, w, hz, hw, he⟩ := finite_hull (m := d + 1)
    (by rw [Module.finrank_pi, Fintype.card_fin]) hne hx
  have hcard : (Finset.univ : Finset (Fin (d + 1))).card ≤ 2 ^ Nat.clog 2 (d + 1) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) (d + 1)
  obtain ⟨p, ⟨a, ha', rfl⟩, hp⟩ := (cloud_mid h).finset_convex_sum
    (cloud_finite A).isCompact (Nat.clog 2 (d + 1)) Finset.univ hcard
    z (fun i _ => hz i) w (fun i _ => hw.1 i) hw.2
  exact ⟨a, ha', he ▸ hp⟩

def nearLog (A : Finset (Site d)) : Finset (Site d) :=
  let rad : ℤ := (Nat.clog 2 (d + 1) : ℤ) + 1
  A.biUnion fun a => Fintype.piFinset fun i => Finset.Icc (a i - rad) (a i + rad)

lemma nearLog_iff {A : Finset (Site d)} {z : Site d} :
    z ∈ nearLog A ↔ ∃ a ∈ A, ∀ i, |z i - a i| ≤ (Nat.clog 2 (d + 1) : ℤ) + 1 := by
  rw [nearLog, Finset.mem_biUnion]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, abs_le]
  omega

lemma subset_nearLog (A : Finset (Site d)) : A ⊆ nearLog A :=
  fun a ha => nearLog_iff.mpr ⟨a, ha, fun _ => by simp; positivity⟩

lemma nearLog_subset_near (A : Finset (Site d)) : nearLog A ⊆ near A := by
  intro z hz
  obtain ⟨a, ha, h⟩ := nearLog_iff.mp hz
  refine near_iff.mpr ⟨a, ha, fun i => (h i).trans ?_⟩
  have hclog : Nat.clog 2 (d + 1) ≤ d := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  omega

theorem hull_near_log {A : Finset (Site d)} (ha : A.Nonempty) (h : Rounded A) :
    hull A ⊆ unionCells (nearLog A) := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
  obtain ⟨a, ha', hd⟩ := rounded_hull_clog h ha hu
  let M : ℤ := Nat.clog 2 (d + 1)
  apply cell_mem.mpr
  refine nearLog_iff.mpr ⟨a, ha', fun i => ?_⟩
  have hi := (dist_le_pi_dist u (cast a) i).trans hd
  rw [Real.dist_eq, abs_le] at hi
  unfold cast at hi
  have lo : 0 ≤ v i := hv.1 i
  have up : v i ≤ 1 := hv.2 i
  have hlow_r : ((a i - M : ℤ) : ℝ) ≤ u i + v i := by
    push_cast [M]; linarith
  have hup_r : u i + v i ≤ ((a i + M + 1 : ℤ) : ℝ) := by
    push_cast [M]; linarith
  have hlow : a i - M ≤ ⌊u i + v i⌋ := Int.le_floor.mpr hlow_r
  have hup : ⌊u i + v i⌋ ≤ a i + M + 1 := by
    have : ⌊u i + v i⌋ < a i + M + 2 := Int.floor_lt.mpr (by push_cast [M]; linarith)
    omega
  change |⌊u i + v i⌋ - a i| ≤ M + 1
  rw [abs_le]
  omega

lemma hull_volumes_log {A : Finset (Site d)} (ha : A.Nonempty) (h : Rounded A) :
    (A.card : ℝ) ≤ volume.real (hull A) ∧ volume.real (hull A) ≤ (nearLog A).card := by
  rw [← cells_real, ← cells_real (nearLog A)]
  exact ⟨measureReal_mono (cells_subset A) (hull_compact A).measure_lt_top.ne,
    measureReal_mono (hull_near_log ha h) (cells_finite _)⟩

/-- Sharpened purely integer lattice test: logarithmic neighborhood radius
`Nat.clog 2 (d + 1) + 1`, nonnegative coordinates `0 ≤ a j ≤ r`, arbitrary
boundary-to-volume density `q * |nearLog A| ≤ (q + 1) * |A|`, one quadratic
energy price, and unit-weight integer hyperplane cuts. -/
def EnergyCutCheckLog (d n : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q →
  ∃ Q : ℕ, q ≤ Q ∧
  ∀ A : Finset (Site d), A.Nonempty → Rounded A →
    Q * (nearLog A).card ≤ (Q + 1) * A.card →
  ∀ r : ℤ, (∀ a ∈ nearLog A, ∀ j, 0 ≤ a j ∧ a j ≤ r) →
  ∀ c₀ : ℕ, 0 < c₀ →
  ∀ cuts : List (Site d × ℤ),
    ∃ b : Fin n → Site d, (∀ i, b i ∈ nearLog A) ∧
      (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
        (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
          n * ∑ a ∈ nearLog A, (r + s * a j + 1)) ∧
      (A.card : ℤ) * ∑ i,
          ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
        n * ∑ a ∈ nearLog A,
          ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)

private lemma upper_sum_log {A : Finset (Site d)} (ha : A.Nonempty) (h : Rounded A)
    (f : Site d → ℝ) (hf : ∀ a ∈ nearLog A, 0 ≤ f a) :
    A.card * (∫ x, f (index x) ∂uniform volume (hull A)) ≤ ∑ a ∈ nearLog A, f a := by
  have he : 0 ≤ᵐ[volume.restrict (unionCells (nearLog A))] fun x => f (index x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (cells_meas (nearLog A))] with x hx
    exact hf _ (cell_mem.mp hx)
  have hl := setIntegral_mono_set (cells_int _ f) he (Eventually.of_forall (hull_near_log ha h))
  rw [cell_sum] at hl
  have hh : 0 ≤ ∫ x in hull A, f (index x) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (hull_compact A).measurableSet] with x hx
    exact hf _ (cell_mem.mp (hull_near_log ha h hx))
  have hv : 0 < volume.real (hull A) :=
    (show 0 < (A.card : ℝ) by exact_mod_cast Finset.card_pos.mpr ha).trans_le
      (hull_volumes_log ha h).1
  rw [uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def, ← mul_assoc]
  apply le_trans _ hl
  exact mul_le_of_le_one_left hh (by
    rw [← div_eq_mul_inv, div_le_one hv]; exact (hull_volumes_log ha h).1)

private lemma uniform_cells_log {A : Finset (Site d)} (ha : A.Nonempty) (h : Rounded A)
    (f : Site d → ℝ) :
    Integrable (fun x => f (index x)) (uniform volume (hull A)) :=
  ((cells_int _ f).mono_set (hull_near_log ha h)).smul_measure
    (ENNReal.inv_ne_top.mpr (Pointwise.body_positive (hull_body ha)).ne')

private lemma coordinate_bound_log {A : Finset (Site d)} {r : ℤ} (ha : A.Nonempty) (h : Rounded A)
    (hr : ∀ a ∈ nearLog A, ∀ j, |a j| ≤ r) {X : Fin n → Vec d}
    (hx : ∑ i, X i = (n : ℝ) • Pointwise.centroid (hull A))
    (j : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (A.card : ℤ) * ∑ i, (r + s * index (X i) j) ≤
      n * ∑ a ∈ nearLog A, (r + s * a j + 1) := by
  let μ := uniform volume (hull A)
  have : IsProbabilityMeasure μ := (hull_body ha).prob volume
  let f : Site d → ℝ := fun a => (r : ℝ) + s * (a j : ℝ) + 1
  have hf : ∀ a ∈ nearLog A, 0 ≤ f a := by
    intro a ha'
    have hb : |(a j : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hr a ha' j
    unfold f
    rcases hs with rfl | rfl <;> push_cast <;> linarith [abs_le.mp hb]
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hi : Integrable (fun x => L x) μ :=
    L.integrable_comp (Pointwise.integral_id (hull_body ha))
  have hg : (∫ x, (r : ℝ) + s * L x + (1 - (s : ℝ)) / 2 ∂μ) ≤ ∫ x, f (index x) ∂μ := by
    apply integral_mono ((integrable_const _ |>.add (hi.const_mul _)).add (integrable_const _))
      (uniform_cells_log ha h f)
    intro x
    change (r : ℝ) + s * x j + (1 - (s : ℝ)) / 2 ≤ (r : ℝ) + s * (index x j : ℝ) + 1
    linarith [(coord_floor x j s hs).2]
  rw [integral_add (f := fun x => (r : ℝ) + s * L x)
      ((integrable_const _).add (hi.const_mul _)) (integrable_const _),
    integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at hg
  have he : (∑ i, X i j) = (n : ℝ) * ∫ x, L x ∂μ := by
    change (∑ i, L (X i)) = _
    rw [← map_sum, hx, Pointwise.centroid_integral (hull_body ha), map_smul, smul_eq_mul]
    rw [L.integral_comp_comm (Pointwise.integral_id (hull_body ha))]
  have hp : (∑ i, ((r : ℝ) + (s : ℝ) * (index (X i) j : ℝ))) ≤
      (n : ℝ) * ∫ x, f (index x) ∂μ := by
    calc
      _ ≤ ∑ i, ((r : ℝ) + s * X i j + (1 - (s : ℝ)) / 2) := Finset.sum_le_sum fun i _ => by
        linarith [(coord_floor (X i) j s hs).1]
      _ = (n : ℝ) * ((r : ℝ) + s * (∫ x, L x ∂μ) + (1 - (s : ℝ)) / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) A.card)
  rw [mul_left_comm (A.card : ℝ) (n : ℝ)] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (upper_sum_log ha h f hf) (Nat.cast_nonneg n))
  unfold f at hu
  exact_mod_cast hu

theorem energyCutLog_of_all (h : ∀ C : Set (V d), IsConvexBody C → CompletelyMixable n (uniformOn C)) :
    EnergyCutCheckLog d n := by
  have hall := (Pointwise.endpoint_iff d n).mpr h
  intro q _
  refine ⟨q, le_rfl, ?_⟩
  intro A ha hround _ r hr c₀ _ cuts
  have hr_abs : ∀ a ∈ nearLog A, ∀ j, |a j| ≤ r := fun a ha' j =>
    abs_le.mpr ⟨by linarith [(hr a ha' j).1, (hr a ha' j).2], (hr a ha' j).2⟩
  have hk := hull_body ha
  obtain ⟨Ω, m, P, X, hP, hx, hs⟩ := hall _ hk.1 hk.2.1 (Pointwise.body_positive hk)
  let f : Site d → ℤ := fun a =>
    (c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
      (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum
  let g : Site d → ℝ := fun a => (f a : ℝ)
  let G : Vec d → ℝ := fun x => g (index x)
  have hm : Measurable G := (measurable_of_countable g).comp index_meas
  have hi (i : Fin n) : Integrable (fun w => G (X i w)) P := by
    have ht : Integrable G (P.map (X i)) := by
      rw [(hx i).2.2]
      exact uniform_cells_log ha hround g
    exact ht.comp_measurable (hx i).1
  have he (i : Fin n) : (∫ w, G (X i w) ∂P) = ∫ x, G x ∂uniform volume (hull A) := by
    rw [← integral_map (hx i).1.aemeasurable hm.aestronglyMeasurable, (hx i).2.2]
    rfl
  obtain ⟨w, _, hl⟩ := sample_le (μ := P) (Eventually.of_forall fun _ => trivial)
    (integrable_finsetSum (s := Finset.univ) (f := fun i w => G (X i w)) (fun i _ => hi i))
  rw [integral_finsetSum _ (fun i _ => hi i)] at hl
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  refine ⟨fun i => index (X i w), fun i => cell_mem.mp (hull_near_log ha hround ((hx i).2.1 w)),
    coordinate_bound_log ha hround hr_abs (hs w), ?_⟩
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A.card)
  rw [mul_left_comm (A.card : ℝ) (n : ℝ)] at hu
  have hnn : ∀ a ∈ nearLog A, 0 ≤ g a := fun a ha' => by
    change 0 ≤ (f a : ℝ)
    have hE : 0 ≤ (d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2 :=
      energyPrice_nonneg (hr_abs a ha')
    have hL : 0 ≤ (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum :=
      List.sum_nonneg fun x hx' => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx'
        exact abs_nonneg _
    exact_mod_cast add_nonneg (mul_nonneg (Nat.cast_nonneg c₀) hE) hL
  have hb := hu.trans (mul_le_mul_of_nonneg_left (upper_sum_log ha hround g hnn) (Nat.cast_nonneg n))
  unfold G g f at hb
  exact_mod_cast hb

def outerLog {K : Set (Vec d)} (hk : Body K) (m : ℕ) : Finset (Site d) :=
  nearLog (sites hk m)

def patchLog (K : Set (Vec d)) : Set (Vec d) :=
  cthickening ((Nat.clog 2 (d + 1) : ℝ) + 3) K

lemma outerLog_close {K : Set (Vec d)} (hk : Body K) (m : ℕ) {a : Site d}
    (ha : a ∈ outerLog hk m) :
    ∃ y ∈ K, dist (pos m a) y ≤ (scale m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 2) := by
  obtain ⟨z, hz, he⟩ := nearLog_iff.mp ha
  obtain ⟨y, hy, rfl⟩ := (sites_mem hk m).mp hz
  have hdz : dist (cast a) (cast (cell m y)) ≤ (Nat.clog 2 (d + 1) : ℝ) + 1 :=
    (dist_pi_le_iff (by positivity)).mpr fun i => by
      rw [Real.dist_eq]; unfold cast; exact_mod_cast he i
  have ht : dist (pos m a) (pos m (cell m y)) ≤ (scale m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 1) := by
    rw [pos, pos, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le]
    exact mul_le_mul_of_nonneg_left hdz (inv_pos.mpr (scale_pos m)).le
  exact ⟨y, hy, (dist_triangle _ (pos m (cell m y)) _).trans
    ((add_le_add ht (pos_cell m y)).trans (by linarith))⟩

private lemma regionLog_close {K : Set (Vec d)} (hk : Body K) (m : ℕ) {x : Vec d}
    (hx : x ∈ region m (outerLog hk m)) :
    ∃ y ∈ K, dist x y ≤ (scale m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 3) := by
  obtain ⟨y, hy, he⟩ := outerLog_close hk m (a := cell m x) hx
  have hu := pos_cell m x
  rw [dist_comm] at hu
  exact ⟨y, hy, (dist_triangle _ (pos m (cell m x)) _).trans
    ((add_le_add hu he).trans (by linarith))⟩

lemma outerLog_patch {K : Set (Vec d)} (hk : Body K) (m : ℕ) {a : Site d}
    (ha : a ∈ outerLog hk m) : pos m a ∈ patchLog K := by
  obtain ⟨y, hy, he⟩ := outerLog_close hk m ha
  have hi : (scale m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one m)
  exact mem_cthickening_of_dist_le _ _ _ _ hy
    (he.trans ((mul_le_of_le_one_left (by positivity) hi).trans (by linarith)))

private lemma regionLog_patch {K : Set (Vec d)} (hk : Body K) (m : ℕ) :
    region m (outerLog hk m) ⊆ patchLog K := fun x hx => by
  obtain ⟨y, hy, he⟩ := regionLog_close hk m hx
  exact mem_cthickening_of_dist_le _ _ _ _ hy
    (he.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))))

private lemma regionLog_stable {K : Set (Vec d)} (hk : Body K) (x : Vec d) :
    ∀ᶠ m in atTop, x ∈ region m (outerLog hk m) ↔ x ∈ K := by
  by_cases hx : x ∈ K
  · exact Eventually.of_forall fun m => iff_of_true
      (subset_nearLog (sites hk m) ((sites_mem hk m).mpr ⟨x, hx, rfl⟩)) hx
  have hp : 0 < infDist x K :=
    (infDist_pos_iff_notMem_closure (hk.2.2.mono interior_subset)).mp
      (by rwa [hk.1.isClosed.closure_eq])
  have ht := inv_zero.mul_const ((Nat.clog 2 (d + 1) : ℝ) + 3)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const hp] with m hm
  refine iff_of_false (fun hh => ?_) hx
  obtain ⟨y, hy, he⟩ := regionLog_close hk m hh
  exact hm.not_ge ((infDist_le_dist_of_mem hy).trans he)

def quadLog {K : Set (Vec d)} (hk : Body K) (m : ℕ) (g : Vec d → ℝ) : ℝ :=
  weight d m * ∑ a ∈ outerLog hk m, g (pos m a)

lemma quadrature_log {K : Set (Vec d)} (hk : Body K) {g : Vec d → ℝ} (hg : Continuous g) :
    Tendsto (fun m => quadLog hk m g) atTop (𝓝 (∫ x in K, g x)) := by
  let G (m : ℕ) (x : Vec d) := g (pos m (cell m x))
  let F (m : ℕ) := (region m (outerLog hk m)).indicator (G m)
  have hc : IsCompact (patchLog K) := hk.1.cthickening
  obtain ⟨C, hC⟩ := hc.bddAbove_image hg.norm.continuousOn
  let b := (patchLog K).indicator (fun _ => max C 0)
  have hb : Integrable b :=
    (integrableOn_const (C := max C 0) hc.measure_lt_top.ne).integrable_indicator hc.measurableSet
  have hm (m : ℕ) : AEStronglyMeasurable (F m) volume :=
    ((measurable_of_countable (fun a => g (pos m a))).comp (cell_meas m)).aestronglyMeasurable.indicator
      (region_meas _ _)
  have hh (m : ℕ) : ∀ᵐ x ∂volume, ‖F m x‖ ≤ b x := Eventually.of_forall fun x => by
    by_cases hx : x ∈ region m (outerLog hk m)
    · unfold F b
      rw [indicator_of_mem hx, indicator_of_mem (regionLog_patch hk m hx)]
      exact (hC (mem_image_of_mem _ (outerLog_patch hk m (a := cell m x) hx))).trans (le_max_left _ _)
    · unfold F
      rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hl : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (K.indicator g x)) :=
    Eventually.of_forall fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        apply ((hg.tendsto x).comp (pos_limit x)).congr'
        filter_upwards [regionLog_stable hk x] with m hm
        dsimp only [F, G, Function.comp_apply]
        rw [indicator_of_mem (hm.mpr hx)]
      · rw [indicator_of_notMem hx]
        apply tendsto_const_nhds.congr'
        filter_upwards [regionLog_stable hk x] with m hm
        unfold F; rw [indicator_of_notMem (hm.not.mpr hx)]
  have he (m : ℕ) : (∫ x, F m x) = quadLog hk m g := by
    unfold F quadLog
    rw [integral_indicator (region_meas _ _)]
    exact region_sum _ _ (fun a => g (pos m a))
  simpa only [integral_indicator hk.1.measurableSet, he] using
    tendsto_integral_of_dominated_convergence b hm hb hh hl

lemma mass_limit_log {K : Set (Vec d)} (hk : Body K) :
    Tendsto (fun m => weight d m * (outerLog hk m).card) atTop (𝓝 (volume.real K)) := by
  simpa only [quadLog, setIntegral_const, smul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    using quadrature_log hk (continuous_const (y := (1 : ℝ)))

lemma density_eventually_log {K : Set (Vec d)} (hk : Body K) (Q : ℕ) :
    ∀ᶠ m in atTop, Q * (outerLog hk m).card ≤ (Q + 1) * (sites hk m).card := by
  have hv : 0 < volume.real K :=
    ENNReal.toReal_pos (Pointwise.body_positive hk).ne' hk.1.measure_lt_top.ne
  have ht : Tendsto (fun m => (Q : ℝ) * (weight d m * (outerLog hk m).card)) atTop
      (𝓝 ((Q : ℝ) * volume.real K)) := (mass_limit_log hk).const_mul (Q : ℝ)
  have hlt : (Q : ℝ) * volume.real K < ((Q + 1 : ℕ) : ℝ) * volume.real K := by
    push_cast; linarith
  filter_upwards [ht.eventually_lt_const hlt] with m hm
  have h2 : ((Q + 1 : ℕ) : ℝ) * volume.real K ≤
      ((Q + 1 : ℕ) : ℝ) * (weight d m * (sites hk m).card) :=
    mul_le_mul_of_nonneg_left (inner_mass hk m) (Nat.cast_nonneg _)
  have hcomb : weight d m * ((Q : ℝ) * (outerLog hk m).card) ≤
      weight d m * (((Q + 1 : ℕ) : ℝ) * (sites hk m).card) := by linarith
  have hdiv : (Q : ℝ) * (outerLog hk m).card ≤ ((Q + 1 : ℕ) : ℝ) * (sites hk m).card :=
    le_of_mul_le_mul_left hcomb (weight_pos d m)
  exact_mod_cast hdiv

lemma outerLog_limit {K : Set (Vec d)} (hk : Body K) {x : ℕ → Vec d} {y : Vec d}
    {φ : ℕ → ℕ} (hx : ∀ m, ∃ a ∈ outerLog hk (φ m), x m = pos (φ m) a)
    (hφ : Tendsto φ atTop atTop) (hy : Tendsto x atTop (𝓝 y)) : y ∈ K := by
  have he := ((continuous_infDist_pt K).tendsto y).comp hy
  have ht := (inv_zero.comp hφ).mul_const ((Nat.clog 2 (d + 1) : ℝ) + 2)
  rw [zero_mul] at ht
  have hl : infDist y K ≤ 0 := le_of_tendsto_of_tendsto he ht (Eventually.of_forall fun m => by
    obtain ⟨a, ha, h⟩ := hx m
    obtain ⟨z, hz, hz'⟩ := outerLog_close hk _ ha
    change infDist (x m) K ≤ _
    rw [h]; exact (infDist_le_dist_of_mem hz).trans hz')
  have hu := (mem_closure_iff_infDist_zero (hk.2.2.mono interior_subset)).mpr
    (hl.antisymm infDist_nonneg)
  rwa [hk.1.isClosed.closure_eq] at hu

lemma shift_box_log {K : Set (Vec d)} (hk : Body K) :
    ∃ (S R : ℤ), 0 ≤ R ∧
      let Ks : Set (Vec d) := (fun y => (fun _ : Fin d => (S : ℝ)) + y) '' K
      ∃ hks : Body Ks,
        (∀ m, ∀ a ∈ outerLog hks m, ∀ j, 0 ≤ a j ∧ a j ≤ bound R m) ∧
        (∀ y ∈ Ks, ∀ j, 0 ≤ y j ∧ y j ≤ (R : ℝ)) := by
  obtain ⟨r₀, hr₀⟩ := hk.1.isBounded.subset_closedBall 0
  let S : ℤ := max ⌈r₀⌉ 0 + (Nat.clog 2 (d + 1) : ℤ) + 3
  let R : ℤ := max ⌈r₀⌉ 0 + S + (Nat.clog 2 (d + 1) : ℤ) + 2
  have hR0 : 0 ≤ R := by
    have : 0 ≤ max ⌈r₀⌉ 0 := le_max_right _ _
    omega
  let t : Vec d := fun _ => (S : ℝ)
  let Ks : Set (Vec d) := (fun y => t + y) '' K
  have hks : Body Ks := by
    refine ⟨hk.1.image (continuous_const.add continuous_id), hk.2.1.translate t, ?_⟩
    change (interior ((Homeomorph.addLeft t) '' K)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hk.2.2.image _
  have hKs_lo (y : Vec d) (hy : y ∈ Ks) (j : Fin d) : (Nat.clog 2 (d + 1) : ℝ) + 3 ≤ y j := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' := (norm_le_pi_norm z j).trans (mem_closedBall_zero_iff.mp (hr₀ hz))
    rw [Real.norm_eq_abs, abs_le] at hz'
    have hcr : r₀ ≤ (max ⌈r₀⌉ 0 : ℤ) := (Int.le_ceil r₀).trans (by exact_mod_cast le_max_left ⌈r₀⌉ 0)
    change (Nat.clog 2 (d + 1) : ℝ) + 3 ≤ (S : ℝ) + z j
    have hSc : (S : ℝ) = ((max ⌈r₀⌉ 0 : ℤ) : ℝ) + (Nat.clog 2 (d + 1) : ℝ) + 3 := by
      dsimp only [S]; push_cast; rfl
    linarith
  have hKs_hi (y : Vec d) (hy : y ∈ Ks) (j : Fin d) : y j ≤ (max ⌈r₀⌉ 0 + S : ℤ) := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' := (norm_le_pi_norm z j).trans (mem_closedBall_zero_iff.mp (hr₀ hz))
    rw [Real.norm_eq_abs, abs_le] at hz'
    have hcr : r₀ ≤ (max ⌈r₀⌉ 0 : ℤ) := (Int.le_ceil r₀).trans (by exact_mod_cast le_max_left ⌈r₀⌉ 0)
    change (S : ℝ) + z j ≤ ((max ⌈r₀⌉ 0 + S : ℤ) : ℝ)
    rw [show ((max ⌈r₀⌉ 0 + S : ℤ) : ℝ) = ((max ⌈r₀⌉ 0 : ℤ) : ℝ) + (S : ℝ) from Int.cast_add _ _,
      add_comm (S : ℝ) (z j)]
    exact add_le_add_left (hz'.2.trans hcr) (S : ℝ)
  refine ⟨S, R, hR0, hks, ?_, fun y hy j =>
    ⟨by linarith [hKs_lo y hy j, (by positivity : (0 : ℝ) ≤ (Nat.clog 2 (d + 1) : ℝ) + 3)],
     by have := hKs_hi y hy j; push_cast [R] at *; linarith⟩⟩
  intro m a ha j
  obtain ⟨y, hy, hd⟩ := outerLog_close hks m ha
  have hj := (dist_le_pi_dist (pos m a) y j).trans hd
  rw [Real.dist_eq, abs_le] at hj
  have hi : (scale m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one m)
  have hsm : (scale m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 2) ≤ (Nat.clog 2 (d + 1) : ℝ) + 2 :=
    mul_le_of_le_one_left (by positivity) hi
  have hpos_lo : 0 ≤ pos m a j := by linarith [hKs_lo y hy j, hj.1, hsm]
  have hpos_hi : pos m a j ≤ (R : ℝ) := by
    have := hKs_hi y hy j; push_cast [R] at *; linarith [hj.2, hsm]
  refine ⟨?_, ?_⟩
  · change 0 ≤ (scale m)⁻¹ * (a j : ℝ) at hpos_lo
    have : 0 ≤ (a j : ℝ) := nonneg_of_mul_nonneg_right hpos_lo (inv_pos.mpr (scale_pos m))
    exact_mod_cast this
  · change (scale m)⁻¹ * (a j : ℝ) ≤ (R : ℝ) at hpos_hi
    rw [inv_mul_le_iff₀ (scale_pos m), ← bound_cast] at hpos_hi
    exact_mod_cast hpos_hi

private def rEn (R : ℤ) (y : Vec d) : ℝ :=
  (d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (y j) ^ 2

private def rSt (R : ℤ) (c₀ : ℕ) (L : List (Site d × ℤ)) (y : Vec d) : ℝ :=
  (c₀ : ℝ) * rEn R y + (L.map fun t => |(∑ j : Fin d, (t.1 j : ℝ) * y j) - (t.2 : ℝ)|).sum

private lemma rSt_cont (R : ℤ) (c₀ : ℕ) (L : List (Site d × ℤ)) : Continuous (rSt R c₀ L) := by
  unfold rSt rEn
  refine Continuous.add (by fun_prop) ?_
  induction L with
  | nil => exact continuous_const
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Continuous.add (by fun_prop) ih

private lemma rSt_scale (R : ℤ) (c₀ : ℕ) (L : List (Site d × ℤ)) (m : ℕ) (a : Site d) :
    (((c₀ : ℤ) * ((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
      ((L.map fun t => (fun j => ((m : ℤ) + 1) * t.1 j, ((m : ℤ) + 1) ^ 2 * t.2)).map
        fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) =
    (scale m) ^ 2 * rSt R c₀ L (pos m a) := by
  have hs : 0 < scale m := scale_pos m
  have hcut (M : List (Site d × ℤ)) :
      (((M.map fun t => (fun j => ((m : ℤ) + 1) * t.1 j, ((m : ℤ) + 1) ^ 2 * t.2)).map
        fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) =
      (scale m) ^ 2 * (M.map fun t => |(∑ j : Fin d, (t.1 j : ℝ) * pos m a j) - (t.2 : ℝ)|).sum := by
    induction M with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, Int.cast_add, ih,
        List.map_cons, List.sum_cons, mul_add]
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_add, Int.cast_natCast, Int.cast_one, pos, Pi.smul_apply, smul_eq_mul, cast]
      have hfac :
          (∑ j : Fin d, ((m : ℝ) + 1) * (hd.1 j : ℝ) * (a j : ℝ)) -
            ((m : ℝ) + 1) ^ 2 * (hd.2 : ℝ) =
          scale m ^ 2 * ((∑ j : Fin d, (hd.1 j : ℝ) * ((scale m)⁻¹ * (a j : ℝ))) - (hd.2 : ℝ)) := by
        rw [mul_sub, Finset.mul_sum]
        refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by unfold scale; ring)
        unfold scale; field_simp [hs.ne']
      rw [hfac, abs_mul, abs_of_pos (pow_pos hs 2)]
  rw [Int.cast_add, List.map_map]
  unfold rSt rEn
  rw [mul_add]
  refine congrArg₂ _ ?_ (by simpa only [List.map_map] using hcut L)
  have hsum :
      (∑ j : Fin d, (pos m a j) ^ 2) = ((scale m) ^ 2)⁻¹ * ∑ j : Fin d, (a j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pos, Pi.smul_apply, smul_eq_mul, cast, mul_pow, inv_pow]
  rw [hsum]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_sum, bound_cast]
  field_simp [hs.ne']

private lemma rSt_tuple {K : Set (Vec d)} (hk : Body K) (h : EnergyCutCheckLog d n)
    {R : ℤ} (hR : ∀ m, ∀ a ∈ outerLog hk m, ∀ j, 0 ≤ a j ∧ a j ≤ bound R m)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (L : List (Site d × ℤ)) :
    ∃ x : Fin n → Vec d, (∀ i, x i ∈ K) ∧ (∑ i, x i) = (n : ℝ) • Pointwise.centroid K ∧
      ∑ i, rSt R c₀ L (x i) ≤ (n : ℝ) * ∫ y, rSt R c₀ L y ∂uniform volume K := by
  obtain ⟨Q, _, hQ⟩ := h 1 Nat.one_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (density_eventually_log hk Q)
  let G := rSt R c₀ L
  have hG : Continuous G := rSt_cont R c₀ L
  let slackLog (m : ℕ) : ℝ :=
    (n : ℝ) * (weight d m * (outerLog hk m).card + volume.real K) * (scale m)⁻¹
  have hslack_zero : Tendsto slackLog atTop (𝓝 0) := by
    have ht := (((mass_limit_log hk).add_const (volume.real K)).const_mul (n : ℝ)).mul inv_zero
    rw [mul_zero] at ht; exact ht
  have hword (k : ℕ) : let m := M₀ + k
      ∃ z : Fin n → Vec d,
        (∀ i, ∃ a ∈ outerLog hk m, z i = pos m a) ∧
        volume.real K * ∑ i, G (z i) ≤ (n : ℝ) * quadLog hk m G ∧
        ∀ j s, s = 1 ∨ s = -1 →
          volume.real K * ∑ i, affine R j s (z i) ≤
            (n : ℝ) * quadLog hk m (affine R j s) + slackLog m := by
    intro m
    let cuts := L.map fun t => (fun j => ((m : ℤ) + 1) * t.1 j, ((m : ℤ) + 1) ^ 2 * t.2)
    obtain ⟨b, hb, hc, hf⟩ := hQ (sites hk m) (sites_nonempty hk m) (sites_round hk m)
      (hM₀ m (Nat.le_add_right _ _)) (bound R m) (hR m) c₀ hc₀ cuts
    have hR_abs (a : Site d) (ha : a ∈ outerLog hk m) (j : Fin d) : |a j| ≤ bound R m :=
      abs_le.mpr ⟨by linarith [(hR m a ha j).1, (hR m a ha j).2], (hR m a ha j).2⟩
    refine ⟨fun i => pos m (b i), fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
    · have hs : 0 < (scale m) ^ 2 := pow_pos (scale_pos m) 2
      have hfr : ((sites hk m).card : ℝ) * ∑ i,
            (((c₀ : ℤ) * ((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℤ) : ℝ) ≤
          (n : ℝ) * ∑ a ∈ outerLog hk m,
            (((c₀ : ℤ) * ((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) := by
        exact_mod_cast hf
      have hrew (a : Site d) :
          (((c₀ : ℤ) * ((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) =
          (scale m) ^ 2 * G (pos m a) := rSt_scale R c₀ L m a
      simp only [hrew, ← Finset.mul_sum] at hfr
      have hdiv : ((sites hk m).card : ℝ) * ∑ i, G (pos m (b i)) ≤
          (n : ℝ) * ∑ a ∈ outerLog hk m, G (pos m a) :=
        le_of_mul_le_mul_left (show (scale m) ^ 2 * (((sites hk m).card : ℝ) * ∑ i, G (pos m (b i))) ≤
          (scale m) ^ 2 * ((n : ℝ) * ∑ a ∈ outerLog hk m, G (pos m a)) by linarith) hs
      have hnn : 0 ≤ ∑ i, G (pos m (b i)) := Finset.sum_nonneg fun i _ => by
        have hst : 0 ≤ (((c₀ : ℤ) * ((d : ℤ) * (bound R m) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
            (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℤ) : ℝ) := by
          have hE := energyPrice_nonneg (hR_abs _ (hb i))
          have hL : 0 ≤ (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
          exact_mod_cast add_nonneg (mul_nonneg (Nat.cast_nonneg c₀) hE) hL
        rw [rSt_scale] at hst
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
        _ = (n : ℝ) * quadLog hk m (affine R j s) + slackLog m := by
            unfold t quadLog slackLog; ring
  choose z hz hl he using hword
  have hmem (k : ℕ) (i : Fin n) : z k i ∈ patchLog K := by
    obtain ⟨a, ha, hy⟩ := hz k i; rw [hy]; exact outerLog_patch hk _ ha
  obtain ⟨x, _, φ, hφ, ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin n => hk.1.cthickening)).isSeqCompact (x := z) hmem
  have hψ : Tendsto (fun k => M₀ + φ k) atTop atTop :=
    tendsto_atTop.mpr fun N => eventually_atTop.mpr ⟨N, fun k hk' =>
      le_trans hk' ((hφ.id_le k).trans (Nat.le_add_left _ _))⟩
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

private lemma int_floor_div_tendsto' (a : ℝ) :
    Tendsto (fun m : ℕ => (⌊scale m * a⌋ : ℝ) / scale m) atTop (𝓝 a) := by
  have hlow : ∀ m : ℕ, a - (scale m)⁻¹ ≤ (⌊scale m * a⌋ : ℝ) / scale m := fun m => by
    have hs := scale_pos m
    have h1 := (Int.lt_floor_add_one (scale m * a)).le
    have h2 : a - (scale m)⁻¹ = (scale m * a - 1) / scale m := by field_simp [hs.ne']
    rw [h2, div_le_div_iff_of_pos_right hs]; linarith
  have hup : ∀ m : ℕ, (⌊scale m * a⌋ : ℝ) / scale m ≤ a := fun m =>
    (div_le_iff₀ (scale_pos m)).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hl : Tendsto (fun m : ℕ => a - (scale m)⁻¹) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub inv_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

private lemma nat_floor_div_tendsto' {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => (⌊scale m * a⌋₊ : ℝ) / scale m) atTop (𝓝 a) := by
  have heq : (fun m : ℕ => (⌊scale m * a⌋₊ : ℝ) / scale m) =
      fun m : ℕ => (⌊scale m * a⌋ : ℝ) / scale m := by
    funext m; congr 1
    have hnn : 0 ≤ scale m * a := mul_nonneg (scale_pos m).le ha
    have hz : (⌊scale m * a⌋₊ : ℤ) = ⌊scale m * a⌋ :=
      (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
        by exact_mod_cast Nat.lt_floor_add_one (scale m * a)⟩).symm
    exact_mod_cast hz
  exact heq ▸ int_floor_div_tendsto' a

private lemma nat_floor_div_le' {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ (⌊scale m * a⌋₊ : ℝ) / scale m ∧ (⌊scale m * a⌋₊ : ℝ) / scale m ≤ a := by
  have hs := scale_pos m
  refine ⟨div_nonneg (Nat.cast_nonneg _) hs.le, ?_⟩
  rw [div_le_iff₀ hs, mul_comm a (scale m)]
  exact Nat.floor_le (mul_nonneg hs.le ha)

private lemma int_floor_div_abs_le' (a : ℝ) (m : ℕ) :
    |(⌊scale m * a⌋ : ℝ) / scale m| ≤ |a| + 1 := by
  have hs := scale_pos m
  have hi : (scale m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one m)
  rw [abs_le]
  constructor
  · have h1 := (Int.lt_floor_add_one (scale m * a)).le
    have h2 : a - (scale m)⁻¹ ≤ (⌊scale m * a⌋ : ℝ) / scale m := by
      have he : a - (scale m)⁻¹ = (scale m * a - 1) / scale m := by field_simp [hs.ne']
      rw [he, div_le_div_iff_of_pos_right hs]; linarith
    linarith [neg_abs_le a]
  · have h2 : (⌊scale m * a⌋ : ℝ) / scale m ≤ a :=
      (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [le_abs_self a]

private lemma testPrices_of_energyCutLog (h : EnergyCutCheckLog d n)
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
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp [z0, map_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨z0 + x, ⟨x, hx, rfl⟩, by simp [z0, map_add]⟩
  have hKbound (y : Vec d) (hy : y ∈ Ks) (j : Fin d) : |y j| ≤ (R : ℝ) :=
    abs_le.mpr ⟨by linarith [(hKs_box y hy j).1, (hKs_box y hy j).2], (hKs_box y hy j).2⟩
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
      w₀ * rEn R y + ∑ j : I, w₁ j * |(∑ k : Fin d, u j k * y k) - t j|
    have htarget_cont : Continuous target := by unfold target rEn; fun_prop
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
      unfold target rEn; rw [hnorm, hsplit]; ring
    let p₀ (m : ℕ) : ℕ := ⌊scale m * w₀⌋₊
    let p₁ (m : ℕ) (j : I) : ℕ := ⌊scale m * w₁ j⌋₊
    let v (m : ℕ) (j : I) : Site d := fun k => (p₁ m j : ℤ) * ⌊scale m * u j k⌋
    let s (m : ℕ) (j : I) : ℤ := (p₁ m j : ℤ) * ⌊scale m * t j⌋
    let L (m : ℕ) : List (Site d × ℤ) :=
      (Finset.univ : Finset I).toList.map fun j => (v m j, s m j)
    let approx (m : ℕ) (y : Vec d) : ℝ :=
      ((scale m) ^ 2)⁻¹ * rSt R (p₀ m * (m + 1) + 1) (L m) y
    have happrox_eq (m : ℕ) (y : Vec d) :
        approx m y = (((p₀ m : ℝ) / scale m) + ((scale m) ^ 2)⁻¹) * rEn R y +
          ∑ j : I, ((p₁ m j : ℝ) / scale m) *
            |(∑ k : Fin d, ((⌊scale m * u j k⌋ : ℝ) / scale m) * y k) -
              ((⌊scale m * t j⌋ : ℝ) / scale m)| := by
      have hs : 0 < scale m := scale_pos m
      have hsm : ((m + 1 : ℕ) : ℝ) = scale m := by simp [scale]
      unfold approx rSt L
      rw [List.map_map]
      change (scale m ^ 2)⁻¹ * (↑(p₀ m * (m + 1) + 1) * rEn R y +
        ((Finset.univ : Finset I).toList.map fun j =>
          |(∑ k : Fin d, (v m j k : ℝ) * y k) - (s m j : ℝ)|).sum) = _
      rw [Finset.sum_map_toList, mul_add, Finset.mul_sum]
      refine congrArg₂ _ ?_ ?_
      · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hsm]; field_simp [hs.ne']
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hfac :
            (∑ k : Fin d, (v m j k : ℝ) * y k) - (s m j : ℝ) =
            ((p₁ m j : ℝ) * scale m) *
              ((∑ k : Fin d, ((⌊scale m * u j k⌋ : ℝ) / scale m) * y k) -
                ((⌊scale m * t j⌋ : ℝ) / scale m)) := by
          unfold v s
          push_cast
          rw [mul_sub, Finset.mul_sum]
          refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (by field_simp [hs.ne'])
          field_simp [hs.ne']
        rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le)]
        field_simp [hs.ne']
    have happrox_tendsto {y : ℕ → Vec d} {y₀ : Vec d} {φ : ℕ → ℕ}
        (hφ : Tendsto φ atTop atTop) (hy : Tendsto y atTop (𝓝 y₀)) :
        Tendsto (fun m => approx (φ m) (y m)) atTop (𝓝 (target y₀)) := by
      simp only [happrox_eq]
      have hE := ((show Continuous (rEn R) by unfold rEn; fun_prop).tendsto y₀).comp hy
      have hc0 : Tendsto (fun m => ((p₀ (φ m) : ℝ) / scale (φ m)) + ((scale (φ m)) ^ 2)⁻¹)
          atTop (𝓝 w₀) := by
        have h1 : Tendsto (fun m => (p₀ (φ m) : ℝ) / scale (φ m)) atTop (𝓝 w₀) :=
          (nat_floor_div_tendsto' hw₀).comp hφ
        have h2 : Tendsto (fun m => ((scale (φ m)) ^ 2)⁻¹) atTop (𝓝 0) := by
          have := (inv_zero.comp hφ).pow 2
          simpa only [zero_pow (by decide : 2 ≠ 0), inv_pow, Function.comp_apply] using this
        simpa only [add_zero] using h1.add h2
      refine (hc0.mul hE).add (tendsto_finsetSum Finset.univ fun j _ => ?_)
      refine ((nat_floor_div_tendsto' (hw₁ j)).comp hφ).mul (Tendsto.abs (Tendsto.sub ?_
        ((int_floor_div_tendsto' (t j)).comp hφ)))
      exact tendsto_finsetSum Finset.univ fun k _ =>
        ((int_floor_div_tendsto' (u j k)).comp hφ).mul (((continuous_apply k).tendsto y₀).comp hy)
    have hwords (m : ℕ) : ∃ y : Fin n → Vec d,
        (∀ i, y i ∈ Ks) ∧ (∑ i, y i) = (n : ℝ) • Pointwise.centroid Ks ∧
        ∑ i, approx m (y i) ≤ (n : ℝ) * ∫ z, approx m z ∂uniform volume Ks := by
      obtain ⟨y, hy, hs, hl⟩ := rSt_tuple hks h hR (p₀ m * (m + 1) + 1) (Nat.succ_pos _) (L m)
      refine ⟨y, hy, hs, ?_⟩
      unfold approx; simp only [← Finset.mul_sum, integral_const_mul]
      rw [mul_left_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (sq_nonneg _))
    choose y hy hs hl using hwords
    obtain ⟨y₀, _, φ, hφ, ht⟩ :=
      (isCompact_pi_infinite (fun _ : Fin n => hks.1)).isSeqCompact (x := y) hy
    have hy₀_mem (i : Fin n) : y₀ i ∈ Ks :=
      hks.1.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
        (Eventually.of_forall fun m => hy (φ m) i)
    have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • Pointwise.centroid Ks :=
      tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y₀).comp ht)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
    have hint : Tendsto (fun m => ∫ z, approx (φ m) z ∂uniform volume Ks) atTop
        (𝓝 (∫ z, target z ∂uniform volume Ks)) := by
      have := hks.prob volume
      let B : ℝ := (w₀ + 1) * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
        ∑ j : I, w₁ j * ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1))
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun m => (continuous_const.mul (rSt_cont R _ _)).aestronglyMeasurable)
        (integrable_const B) ?_ ?_
      · intro m
        filter_upwards [hks.support volume] with z hz
        rw [happrox_eq, Real.norm_eq_abs]
        have hzk := hKbound z hz
        have hsq : ∑ k : Fin d, (z k) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
          have hle : ∑ k : Fin d, (z k) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k _ => by
              rw [← sq_abs (z k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hzk k) 2
          simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hle
        have hE : |rEn R z| ≤ (d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2 := by
          unfold rEn
          have h2 : 0 ≤ ∑ k : Fin d, (z k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
          rw [abs_of_nonneg (sub_nonneg.mpr hsq)]; linarith
        have hP0 := nat_floor_div_le' hw₀ (φ m)
        have hinv : ((scale (φ m)) ^ 2)⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; nlinarith [scale_one (φ m)]
        have hterm1 : |(((p₀ (φ m) : ℝ) / scale (φ m)) + ((scale (φ m)) ^ 2)⁻¹) * rEn R z| ≤
            (w₀ + 1) * ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) := by
          rw [abs_mul, abs_of_nonneg (add_nonneg hP0.1 (inv_nonneg.mpr (sq_nonneg _)))]
          exact mul_le_mul (add_le_add hP0.2 hinv) hE (abs_nonneg _) (by linarith)
        have hterm2 : abs (∑ j : I, ((p₁ (φ m) j : ℝ) / scale (φ m)) *
            |(∑ k : Fin d, ((⌊scale (φ m) * u j k⌋ : ℝ) / scale (φ m)) * z k) -
              ((⌊scale (φ m) * t j⌋ : ℝ) / scale (φ m))|) ≤
            ∑ j : I, w₁ j * ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hPj := nat_floor_div_le' (hw₁ j) (φ m)
          rw [abs_mul, abs_of_nonneg hPj.1, abs_abs]
          refine mul_le_mul hPj.2 ?_ (abs_nonneg _) (hw₁ j)
          refine (abs_sub _ _).trans (add_le_add ?_ (int_floor_div_abs_le' (t j) (φ m)))
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (int_floor_div_abs_le' (u j k) (φ m)) (hzk k)
            (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      · exact Eventually.of_forall fun z =>
          happrox_tendsto (y := fun _ => z) hφ.tendsto_atTop tendsto_const_nhds
    have hlim_lhs : Tendsto (fun m => ∑ i, approx (φ m) (y (φ m) i)) atTop
        (𝓝 (∑ i, target (y₀ i))) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        happrox_tendsto hφ.tendsto_atTop (((continuous_apply i).tendsto y₀).comp ht)
    have hfinal : ∑ i, target (y₀ i) ≤ (n : ℝ) * ∫ z, target z ∂uniform volume Ks :=
      le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ))
        (Eventually.of_forall fun m => hl (φ m))
    let x : Fin n → V d := fun i => e.symm (y₀ i)
    refine ⟨x, ⟨fun i => ?_, ?_⟩, ?_⟩
    · have hm : y₀ i ∈ e '' Cs := hCs_img.symm ▸ hy₀_mem i
      obtain ⟨w', hw', he⟩ := hm
      dsimp only [x]; rw [← he, e.symm_apply_apply]; exact hw'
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
        congr 1
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hL, hI, mul_add] at hfinal
      have hp : ∑ i, ∑ j : I, w j * Width.pay Cs (q j) (x i) =
          (∑ i, ∑ j : I, w j * Width.price (q j) (x i)) -
            (n : ℝ) * ∑ j : I, w j * ∫ z, Width.price (q j) z ∂uniformOn Cs := by
        simp only [Width.pay, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  -- Transfer TestPrices n Cs back to C by translating by -z0
  intro I _ q w hw
  let q' : I → Option (Width.Cut d) := fun j =>
    (q j).map fun a => (a.1, a.2 + a.1 z0)
  obtain ⟨y, ⟨hy, hysum⟩, hpay⟩ := hCs_prices I q' w hw
  let x : Fin n → V d := fun i => y i - z0
  have hmem (i : Fin n) : x i ∈ C := by
    obtain ⟨w', hw', he⟩ := hy i
    change y i - z0 ∈ C; rw [← he, add_sub_cancel_left]; exact hw'
  have hcent : ∫ z, z ∂uniformOn Cs = z0 + ∫ z, z ∂uniformOn C := by
    have := uniformOn_probability hc
    have hmap := integral_map (μ := uniformOn C) (φ := fun x : V d => z0 + x) (f := fun z : V d => z)
      (by fun_prop : Continuous fun x : V d => z0 + x).measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [← translate_law hc z0, hmap, integral_add (integrable_const _) (id_int hc),
      integral_const, probReal_univ, one_smul]
  have hsum : ∑ i, x i = n • ∫ z, z ∂uniformOn C := by
    have : ∑ i, x i = (∑ i, y i) - n • z0 := by
      simp [x, Finset.sum_sub_distrib]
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

theorem energyCutLog_iff (d n : ℕ) (hn : 2 ≤ n) :
    EnergyCutCheckLog d n ↔ ∀ C : Set (V d), IsConvexBody C → CompletelyMixable n (uniformOn C) :=
  ⟨fun h C hc => (exact_iff C hc n).mp
    ((Width.prices_exact hc (by omega)).mp (testPrices_of_energyCutLog h hc)),
   energyCutLog_of_all⟩

theorem energyCutLog_reduction : WangProblem ↔ ∀ d ≥ 2, EnergyCutCheckLog d (d + 1) := by
  rw [energyCut_reduction]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  rw [energyCut_iff d (d + 1) (by omega), energyCutLog_iff d (d + 1) (by omega)]

theorem energyCutLog_split (D : ℕ)
    (hhigh : ∀ d ≥ D, ∀ C : Set (V d), IsConvexBody C →
      CompletelyMixable (d + 1) (uniformOn C)) :
    WangProblem ↔ ∀ d : ℕ, 2 ≤ d → d < D → EnergyCutCheckLog d (d + 1) := by
  rw [energyCut_split D hhigh]
  refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun _ => ?_
  rw [energyCut_iff d (d + 1) (by omega), energyCutLog_iff d (d + 1) (by omega)]

theorem energyCutLog_planar_22 : EnergyCutCheckLog 2 22 :=
  (energyCutLog_iff 2 22 (by decide)).mpr fun C hc => planar_22 C hc 22 le_rfl

theorem energyCutLog_spatial_192 : EnergyCutCheckLog 3 192 :=
  (energyCutLog_iff 3 192 (by decide)).mpr fun C hc => spatial_192 C hc 192 le_rfl

theorem energyCutLog_four_1540 : EnergyCutCheckLog 4 1540 :=
  (energyCutLog_iff 4 1540 (by decide)).mpr fun C hc => four_1540 C hc 1540 le_rfl

end Wang.Grid
