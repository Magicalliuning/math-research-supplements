import K3WGM
import SixEdgeBern

/-!
Pure real-variable bounds for the three canonical 5-player 6-edge polynomials:
1. `c5c_0212_bound`: `C₅ + chord` with `(02+12, 02+12, OR, AND, AND)`
2. `c5c_and_bound`: `C₅ + chord` with all-AND
3. `bowtie_and_bound`: `Bowtie` with all-AND

Each lemma reduces `[0, 1]^6` to either `H * T ≤ 188 / 10000` (eliminated by `K3WGM.mul_le_188_lt`)
or dominance `H ≤ H' ∧ H * T ≤ H' * T'` by a `K₃ + K₂` profile (eliminated by `K3WGM.wgm_dom_floorPay_le`).
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SixEdgePoly

open K3WGM

noncomputable section

private lemma sqrt_mul_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (x * y) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr (by nlinarith [hx.1, hx.2, hy.1, hy.2])⟩

private lemma prod_sub_le_sq_sub_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - x) * (1 - y) ≤ (1 - Real.sqrt (x * y)) ^ 2 := by
  have hs : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have hxy : 2 * Real.sqrt (x * y) ≤ x + y := by
    have : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy,
        show 2 * Real.sqrt x * Real.sqrt y = 2 * Real.sqrt (x * y) by
          rw [mul_assoc, Real.sqrt_mul hx]] at this
    linarith
  nlinarith

private lemma sum_sub_mul_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) - 2 * x * y ≤ x * (1 - y) + y * (1 - x) := by
  have hxy : 2 * Real.sqrt (x * y) ≤ x + y := by
    have : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy,
        show 2 * Real.sqrt x * Real.sqrt y = 2 * Real.sqrt (x * y) by
          rw [mul_assoc, Real.sqrt_mul hx]] at this
    linarith
  linarith

private lemma quad_max_le {A B x : ℝ} (_hB : 0 ≤ B) :
    4 * B * (A * x - B * x ^ 2) ≤ A ^ 2 := by
  nlinarith [sq_nonneg (A - 2 * B * x)]

private lemma max_b_titu {b mK mL : ℝ} (_hb : b ∈ Set.Icc (0 : ℝ) 1)
    (_hK : 0 ≤ mK) (_hL : 0 ≤ mL) (hgt : 2 * mL < mK)
    (hbd : mK ^ 2 ≤ 4 * (mK - mL) * (188 / 10000)) :
    b * (1 - b) * mK + b ^ 2 * mL ≤ 188 / 10000 := by
  have hD : 0 < mK - mL := by linarith
  have hq := quad_max_le (A := mK) (B := mK - mL) (x := b) hD.le
  have heq : b * (1 - b) * mK + b ^ 2 * mL = mK * b - (mK - mL) * b ^ 2 := by ring
  rw [heq]
  have hmul : 4 * (mK - mL) * (mK * b - (mK - mL) * b ^ 2) ≤ 4 * (mK - mL) * (188 / 10000) :=
    hq.trans hbd
  exact le_of_mul_le_mul_left hmul (by positivity)

/-! ## Case 1: `C₅ + chord` with `(02+12, 02+12, OR, AND, AND)` -/

private lemma c5c_0212_small_a {q0 q5 t u H T : ℝ}
    (hq0 : q0 ∈ Set.Icc (0 : ℝ) 1) (hq5 : q5 ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ha : q0 * q5 < 1 / 12) (hT_nn : 0 ≤ T)
    (hkey_u : u ^ 2 * (1 - u) ≤ (1 : ℝ) / 11 * (1 + u))
    (hH_le : H ≤ u ^ 2 * (1 - q5) * (1 - t ^ 2 - 2 * q0 * t * (1 - t)))
    (hT_le_t : T ≤ t ^ 2 * (q0 * q5 + (1 - q0 * q5) * (1 - u) ^ 2)) :
    H * T ≤ 188 / 10000 := by
  set a := q0 * q5
  have ha_nn : 0 ≤ a := mul_nonneg hq0.1 hq5.1
  have ha_le1 : a ≤ 1 := by linarith only [ha]
  have hH_t_nn : 0 ≤ 1 - t ^ 2 - 2 * q0 * t * (1 - t) := by
    have ht1 : 0 ≤ 2 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
    have h1 : q0 * (2 * t * (1 - t)) ≤ 1 * (2 * t * (1 - t)) := mul_le_mul_of_nonneg_right hq0.2 ht1
    linarith only [h1, sq_nonneg (1 - t)]
  have hH_t_le : t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) ≤ 1 / 4 := by
    have h1 : 0 ≤ 2 * q0 * t * (1 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0.1) ht.1) (sub_nonneg.mpr ht.2)
    have h2 : t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) ≤ t ^ 2 * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (sq_nonneg t)
    linarith only [h2, sq_nonneg (t ^ 2 - 1 / 2)]
  have hua_nn : 0 ≤ u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) :=
    mul_nonneg (sq_nonneg u) (add_nonneg ha_nn (mul_nonneg (sub_nonneg.mpr ha_le1) (sq_nonneg _)))
  have hu_a_le : u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) ≤ 1 / 12 := by
    have h1u : 0 ≤ 1 - (1 - u) ^ 2 := by
      have : (1 - u) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1) 2; linarith only [this]
      linarith only [this]
    have h1 : a * (1 - (1 - u) ^ 2) ≤ (1 / 12) * (1 - (1 - u) ^ 2) := mul_le_mul_of_nonneg_right ha.le h1u
    have h2 : a + (1 - a) * (1 - u) ^ 2 ≤ 1 / 12 + (11 / 12) * (1 - u) ^ 2 := by linarith only [h1]
    have h3 : u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) ≤ u ^ 2 * (1 / 12 + (11 / 12) * (1 - u) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    have hdiff : (1 / 12 : ℝ) - u ^ 2 * (1 / 12 + (11 / 12) * (1 - u) ^ 2) =
        (1 - u) / 12 * ((1 + u) - 11 * u ^ 2 * (1 - u)) := by ring
    have h4 : 0 ≤ (1 - u) / 12 * ((1 + u) - 11 * u ^ 2 * (1 - u)) :=
      mul_nonneg (by linarith only [hu.2]) (by linarith only [hkey_u])
    linarith only [h3, hdiff, h4]
  have hprod_le : H * T ≤ (1 - q5) * (t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t))) *
      (u ^ 2 * (a + (1 - a) * (1 - u) ^ 2)) := by
    have h1 := mul_le_mul hH_le hT_le_t hT_nn
      (mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hq5.2)) hH_t_nn)
    exact h1.trans_eq (by ring)
  rcases le_or_gt ((1 : ℝ) / 5) q5 with hq5b | hq5b
  · have h1 : (1 - q5) * (t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t))) ≤ (4 / 5) * (1 / 4) :=
      mul_le_mul (by linarith only [hq5b]) hH_t_le (mul_nonneg (sq_nonneg t) hH_t_nn) (by norm_num)
    have h2 := mul_le_mul h1 hu_a_le hua_nn (by norm_num)
    linarith only [hprod_le, h2]
  · rcases le_or_gt ((1 : ℝ) / 5) q0 with hq0b | hq0b
    · have hht : t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) ≤ 21 / 100 := by
        have ht1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
        have ht2' : (2 / 5 : ℝ) * t * (1 - t) ≤ 2 * q0 * t * (1 - t) := by
          have := mul_le_mul_of_nonneg_right (by linarith only [hq0b] : (2 / 5 : ℝ) ≤ 2 * q0) ht1
          linarith only [this]
        have h1 : t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) ≤
            t ^ 2 * (1 - t ^ 2 - (2 / 5) * t * (1 - t)) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht2']) (sq_nonneg t)
        linarith only [h1, SixEdgeBern.p0212_hq0b ht.1 ht.2]
      have h1 : (1 - q5) * (t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t))) ≤ 1 * (21 / 100) :=
        mul_le_mul (by linarith only [hq5.1]) hht (mul_nonneg (sq_nonneg t) hH_t_nn) (by norm_num)
      have h2 := mul_le_mul h1 hu_a_le hua_nn (by norm_num)
      linarith only [hprod_le, h2]
    · have ha25 : a ≤ 1 / 25 := by
        have := mul_le_mul hq0b.le hq5b.le hq5.1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        linarith only [this]
      have hu25 : u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) ≤ 75 / 1000 := by
        have h1u : 0 ≤ 1 - (1 - u) ^ 2 := by
          have := pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1) 2; linarith only [this]
        have h1 : a * (1 - (1 - u) ^ 2) ≤ (1 / 25) * (1 - (1 - u) ^ 2) := mul_le_mul_of_nonneg_right ha25 h1u
        have h2 : a + (1 - a) * (1 - u) ^ 2 ≤ 1 / 25 + (24 / 25) * (1 - u) ^ 2 := by linarith only [h1]
        have h3 : u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) ≤ u ^ 2 * (1 / 25 + (24 / 25) * (1 - u) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
        linarith only [h3, SixEdgeBern.p0212_hu25 hu.1 hu.2]
      have h1 : (1 - q5) * (t ^ 2 * (1 - t ^ 2 - 2 * q0 * t * (1 - t))) ≤ 1 * (1 / 4) :=
        mul_le_mul (by linarith only [hq5.1]) hH_t_le (mul_nonneg (sq_nonneg t) hH_t_nn) (by norm_num)
      have h2 := mul_le_mul h1 hu25 hua_nn (by norm_num)
      linarith only [hprod_le, h2]

theorem c5c_0212_bound {p0 p1 p2 p3 p4 p5 : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) (hp4 : p4 ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1) :
    let q0 := 1 - p0; let q1 := 1 - p1; let q3 := 1 - p3; let q5 := 1 - p5
    let H := p2 * p4 * p5 * (1 - q1 * q3 - q0 * (q1 * (1 - q3) + q3 * (1 - q1)))
    let T := q1 * q3 * (q0 * q5 + (1 - q0 * q5) * (1 - p2) * (1 - p4))
    H * T ≤ 188 / 10000 ∨
    (H ≤ p5 * triT q0 q1 q3 ∧ H * T ≤ (p5 * triT q0 q1 q3) * ((1 - p5) * (q0 * q1 * q3))) := by
  intro q0 q1 q3 q5 H T
  have hq0 : q0 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp0.2, sub_le_self _ hp0.1⟩
  have hq1 : q1 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp1.2, sub_le_self _ hp1.1⟩
  have hq3 : q3 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp3.2, sub_le_self _ hp3.1⟩
  have hq5 : q5 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp5.2, sub_le_self _ hp5.1⟩
  have htri_eq : 1 - q1 * q3 - q0 * (q1 * (1 - q3) + q3 * (1 - q1)) = triT q0 q1 q3 := by
    unfold triT; ring
  have htri_nn : 0 ≤ triT q0 q1 q3 := triT_nonneg hq0 hq1 hq3
  set u := Real.sqrt (p2 * p4)
  set t := Real.sqrt (q1 * q3)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hp2 hp4
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hq1 hq3
  have hu2 : u ^ 2 = p2 * p4 := Real.sq_sqrt (mul_nonneg hp2.1 hp4.1)
  have ht2 : t ^ 2 = q1 * q3 := Real.sq_sqrt (mul_nonneg hq1.1 hq3.1)
  set a := q0 * q5
  have ha_nn : 0 ≤ a := mul_nonneg hq0.1 hq5.1
  have ha_le1 : a ≤ 1 := by nlinarith [hq0.1, hq0.2, hq5.1, hq5.2]
  have hkey_u : u ^ 2 * (1 - u) ≤ (1 : ℝ) / 11 * (1 + u) := by
    have h1 : 0 ≤ u := hu.1
    by_cases h35 : u ≤ 3 / 5
    · have hid : 11 * ((1 : ℝ) / 11 * (1 + u) - u ^ 2 * (1 - u)) =
          (u - 3 / 5) ^ 2 * (11 * u + 11 / 5) + (26 / 125 - 8 / 25 * u) := by ring
      have ha' : 0 ≤ (u - 3 / 5) ^ 2 * (11 * u + 11 / 5) := by positivity
      have hb' : 0 ≤ 26 / 125 - 8 / 25 * u := by linarith only [h35]
      linarith only [hid, ha', hb']
    · push Not at h35
      have hid : 11 * ((1 : ℝ) / 11 * (1 + u) - u ^ 2 * (1 - u)) =
          11 * (u - 3 / 5) ^ 3 + 44 / 5 * (u - 34 / 55) ^ 2 + 18 / 1375 := by ring
      have ha' : 0 ≤ 11 * (u - 3 / 5) ^ 3 := pow_nonneg (sub_nonneg.mpr h35.le) 3 |> mul_nonneg (by norm_num)
      have hb' : 0 ≤ 44 / 5 * (u - 34 / 55) ^ 2 := by positivity
      linarith only [hid, ha', hb']
  have hT_le_u : T ≤ q1 * q3 * (a + (1 - a) * (1 - u) ^ 2) := by
    show q1 * q3 * (a + (1 - a) * (1 - p2) * (1 - p4)) ≤ _
    have hsub : 0 ≤ 1 - a := sub_nonneg.mpr ha_le1
    have hq13 : 0 ≤ q1 * q3 := mul_nonneg hq1.1 hq3.1
    have hp := mul_le_mul_of_nonneg_left (prod_sub_le_sq_sub_sqrt hp2.1 hp4.1) hsub
    have hadd : a + (1 - a) * (1 - p2) * (1 - p4) ≤ a + (1 - a) * (1 - u) ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hadd hq13
  have hT_nn : 0 ≤ T := by
    show 0 ≤ q1 * q3 * (a + (1 - a) * (1 - p2) * (1 - p4))
    have h1 : 0 ≤ 1 - a := sub_nonneg.mpr ha_le1
    have h2 : 0 ≤ 1 - p2 := sub_nonneg.mpr hp2.2
    have h3 : 0 ≤ 1 - p4 := sub_nonneg.mpr hp4.2
    have h4 := hq1.1; have h5 := hq3.1
    positivity
  have hH_nn : 0 ≤ p5 * triT q0 q1 q3 := mul_nonneg hp5.1 htri_nn
  by_cases ha : 1 / 12 ≤ a
  · right
    have hH_le : H ≤ p5 * triT q0 q1 q3 := by
      show p2 * p4 * p5 * _ ≤ _
      rw [htri_eq]
      have h24 : p2 * p4 ≤ 1 := by nlinarith [hp2.1, hp2.2, hp4.1, hp4.2]
      calc p2 * p4 * p5 * triT q0 q1 q3 = (p2 * p4) * (p5 * triT q0 q1 q3) := by ring
        _ ≤ 1 * (p5 * triT q0 q1 q3) := mul_le_mul_of_nonneg_right h24 hH_nn
        _ = p5 * triT q0 q1 q3 := one_mul _
    refine ⟨hH_le, ?_⟩
    have hu_ineq : u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) ≤ a := by
      have hdiff : a - u ^ 2 * (a + (1 - a) * (1 - u) ^ 2) =
          (1 - u) * (a * (1 + u) - (1 - a) * (u ^ 2 * (1 - u))) := by ring
      have h1 : (1 - a) * (u ^ 2 * (1 - u)) ≤ (1 - a) * ((1 / 11) * (1 + u)) :=
        mul_le_mul_of_nonneg_left hkey_u (sub_nonneg.mpr ha_le1)
      have h2 : (1 - a) * (1 / 11) ≤ a := by linarith
      have h3 : (1 - a) * ((1 / 11) * (1 + u)) ≤ a * (1 + u) := by
        calc (1 - a) * ((1 / 11) * (1 + u)) = ((1 - a) * (1 / 11)) * (1 + u) := by ring
          _ ≤ a * (1 + u) := mul_le_mul_of_nonneg_right h2 (by linarith [hu.1])
      have hpos : 0 ≤ a * (1 + u) - (1 - a) * (u ^ 2 * (1 - u)) := by linarith
      have := mul_nonneg (sub_nonneg.mpr hu.2) hpos
      linarith
    have hq13_nn : 0 ≤ q1 * q3 := mul_nonneg hq1.1 hq3.1
    calc H * T
        ≤ (u ^ 2 * (p5 * triT q0 q1 q3)) * (q1 * q3 * (a + (1 - a) * (1 - u) ^ 2)) := by
          apply mul_le_mul
          · show p2 * p4 * p5 * _ ≤ _; rw [htri_eq, hu2]; linarith
          · exact hT_le_u
          · exact hT_nn
          · exact mul_nonneg (sq_nonneg u) hH_nn
      _ = (p5 * triT q0 q1 q3) * (q1 * q3) * (u ^ 2 * (a + (1 - a) * (1 - u) ^ 2)) := by ring
      _ ≤ (p5 * triT q0 q1 q3) * (q1 * q3) * a :=
          mul_le_mul_of_nonneg_left hu_ineq (mul_nonneg hH_nn hq13_nn)
      _ = (p5 * triT q0 q1 q3) * ((1 - p5) * (q0 * q1 * q3)) := by
          change _ = _ * (q5 * (q0 * q1 * q3)); ring
  · left
    push Not at ha
    have hH_le : H ≤ u ^ 2 * (1 - q5) * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) := by
      show p2 * p4 * p5 * _ ≤ _
      rw [htri_eq, ← hu2]
      have htri_sym : triT q0 q1 q3 ≤ 1 - t ^ 2 - 2 * q0 * t * (1 - t) := by
        unfold triT
        have h := sum_sub_mul_ge hq1.1 hq3.1
        have hsq : q1 * q3 = t ^ 2 := ht2.symm
        have hst : Real.sqrt (q1 * q3) = t := rfl
        rw [hst, show 2 * q1 * q3 = 2 * (q1 * q3) by ring, hsq] at h
        rw [hsq]
        have hm := mul_le_mul_of_nonneg_left h hq0.1
        linarith only [hm]
      have hp5_eq : p5 = 1 - q5 := by ring
      rw [← hp5_eq]
      exact mul_le_mul_of_nonneg_left htri_sym (mul_nonneg (sq_nonneg u) hp5.1)
    have hT_le_t : T ≤ t ^ 2 * (a + (1 - a) * (1 - u) ^ 2) := by rwa [← ht2] at hT_le_u
    exact c5c_0212_small_a hq0 hq5 ht hu ha hT_nn hkey_u hH_le hT_le_t

/-! ## Case 2: `C₅ + chord` with all-AND -/

/-- Exact tail formula for `C₅ + chord` all-AND. -/
def c5cAndT (p0 p1 p2 p3 p4 p5 : ℝ) : ℝ :=
  p5 * (1 - p2) * (1 - p4) * (1 - p1 * p3) +
  (1 - p5) * ((1 - p1) * (1 - p3) + p1 * (1 - p3) * (1 - p0 * p2) + (1 - p1) * p3 * (1 - p0 * p4))

private lemma c5c_f_mono {u β β_hi K : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hβ0 : 0 ≤ β) (hβhi : β ≤ β_hi) (hK : 0 ≤ K)
    (h4K : 1 - u < β_hi * u ^ 2 → 1 ≤ 4 * K * u)
    (hend : β_hi * u * (1 - u) ≤ K * (1 - u + β_hi * u ^ 2) ^ 2) :
    β * u * (1 - u) ≤ K * (1 - u + β * u ^ 2) ^ 2 := by
  by_cases hcmp : β_hi * u ^ 2 ≤ 1 - u
  · have hpos : 0 ≤ (β_hi - β) * ((1 - u) ^ 2 - u ^ 4 * β * β_hi) := by
      have h1 : 0 ≤ β_hi - β := by linarith
      have h2 : u ^ 4 * β * β_hi ≤ (1 - u) ^ 2 := by
        have hba : β * u ^ 2 ≤ 1 - u := by nlinarith [sq_nonneg u]
        have hbb : β_hi * u ^ 2 ≤ 1 - u := hcmp
        have hmul := mul_le_mul hba hbb (mul_nonneg (hβ0.trans hβhi) (sq_nonneg u)) (by linarith only [hu1])
        linarith
      exact mul_nonneg h1 (by linarith)
    have hid : β_hi * (1 - u + β * u ^ 2) ^ 2 - β * (1 - u + β_hi * u ^ 2) ^ 2 =
        (β_hi - β) * ((1 - u) ^ 2 - u ^ 4 * β * β_hi) := by ring
    have hβ_le : β * (1 - u + β_hi * u ^ 2) ^ 2 ≤ β_hi * (1 - u + β * u ^ 2) ^ 2 := by
      linarith only [hid, hpos]
    by_cases hβhi0 : β_hi = 0
    · have : β = 0 := by linarith only [hβ0, hβhi, hβhi0]
      simp [this]; positivity
    · have hβhi_p : 0 < β_hi := lt_of_le_of_ne (hβ0.trans hβhi) (Ne.symm hβhi0)
      have h1 := mul_le_mul_of_nonneg_right hend hβ0
      have h2 := mul_le_mul_of_nonneg_left hβ_le hK
      have h3 : β_hi * (β * u * (1 - u)) ≤ β_hi * (K * (1 - u + β * u ^ 2) ^ 2) := by
        linarith only [h1, h2]
      exact le_of_mul_le_mul_left h3 hβhi_p
  · push Not at hcmp
    have hu4 := h4K hcmp
    have ham : 4 * (1 - u) * (β * u ^ 2) ≤ (1 - u + β * u ^ 2) ^ 2 := by
      linarith [sq_nonneg ((1 - u) - β * u ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left ham hK
    have h2 : β * u * (1 - u) ≤ 4 * K * u * (β * u * (1 - u)) := by
      have : 0 ≤ β * u * (1 - u) := by have := sub_nonneg.mpr hu1; positivity
      nlinarith
    linarith

/-- Universal `G ≤ 1 / 16` bound for `C₅ + chord` all-AND. -/
private lemma c5c_G_le_16 {p2 p4 p5 w t : ℝ}
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (hp4 : p4 ∈ Set.Icc (0 : ℝ) 1)
    (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p5 * (1 - p5) * (p2 * p4 * t * (1 - t * (w * p2 + (1 - w) * p4))) +
      p5 ^ 2 * (p2 * (1 - p2) * p4 * (1 - p4) * t) ≤ 1 / 16 := by
  have hend (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      p5 * (1 - p5) * (x * y * t * (1 - t * x)) + p5 ^ 2 * (x * (1 - x) * y * (1 - y) * t) ≤ 1 / 16 := by
    have h1 : x * t * (1 - x * t) ≤ 1 / 4 := by linarith [sq_nonneg (x * t - 1 / 2)]
    have h2 : x * (1 - x) * t ≤ 1 / 4 := by
      have : x * (1 - x) ≤ 1 / 4 := by linarith [sq_nonneg (x - 1 / 2)]
      nlinarith [ht.1, ht.2]
    have ht1 : p5 * (1 - p5) * y * (x * t * (1 - x * t)) ≤ (1 / 4) * (p5 * (1 - p5) * y) := by
      have : 0 ≤ p5 * (1 - p5) * y := by have := hp5.1; have := sub_nonneg.mpr hp5.2; have := hy.1; positivity
      nlinarith
    have ht2 : p5 ^ 2 * y * (1 - y) * (x * (1 - x) * t) ≤ (1 / 4) * (p5 ^ 2 * y * (1 - y)) := by
      have : 0 ≤ p5 ^ 2 * y * (1 - y) := by have := hy.1; have := sub_nonneg.mpr hy.2; positivity
      nlinarith
    have h3 : p5 * (1 - p5) * y + p5 ^ 2 * y * (1 - y) = (y * p5) * (1 - y * p5) := by ring
    have h4 : (y * p5) * (1 - y * p5) ≤ 1 / 4 := by linarith [sq_nonneg (y * p5 - 1 / 2)]
    linarith
  have hw1 := hend p2 p4 hp2 hp4
  have hw0 := hend p4 p2 hp4 hp2
  have hconv : p5 * (1 - p5) * (p2 * p4 * t * (1 - t * (w * p2 + (1 - w) * p4))) +
      p5 ^ 2 * (p2 * (1 - p2) * p4 * (1 - p4) * t) =
      w * (p5 * (1 - p5) * (p2 * p4 * t * (1 - t * p2)) + p5 ^ 2 * (p2 * (1 - p2) * p4 * (1 - p4) * t)) +
      (1 - w) * (p5 * (1 - p5) * (p4 * p2 * t * (1 - t * p4)) + p5 ^ 2 * (p4 * (1 - p4) * p2 * (1 - p2) * t)) := by
    ring
  rw [hconv]
  have := mul_le_mul_of_nonneg_left hw1 hw.1
  have := mul_le_mul_of_nonneg_left hw0 (sub_nonneg.mpr hw.2)
  linarith

/-- Helper: kill `H * T ≤ 188 / 10000` using the `S1 / S2 / S3` Bernstein certificates for a `(w, tlo, fmax)` regime. -/
private lemma c5c_MN_kill {p2 p4 p5 w tlo t fmax K0 : ℝ}
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (hp4 : p4 ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (htlo : 0 < tlo) (htlo_t : tlo ≤ t) (ht1 : t ≤ 1) (hfmax : 0 ≤ fmax)
    (_hK0_nn : 0 ≤ K0) (hK0_le : K0 ≤ fmax)
    (hS1 : (1 / 2 : ℝ) / tlo ≤ w * p2 + (1 - w) * p4 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * tlo * (1 - tlo * (w * p2 + (1 - w) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * tlo * (1 - tlo * (w * p2 + (1 - w) * p4))) ^ 2)
    (hS2 : (1 / 2 : ℝ) ≤ w * p2 + (1 - w) * p4 → w * p2 + (1 - w) * p4 ≤ (1 / 2) / tlo →
      0 ≤ (188 / 2500 : ℝ) * (4 * fmax * (w * p2 + (1 - w) * p4) - 16 * (w * p2 + (1 - w) * p4) ^ 2 * ((1 / 4) * (1 - p2) * (1 - p4))) -
        fmax ^ 2 * p2 * p4)
    (hS3 : w * p2 + (1 - w) * p4 ≤ 1 / 2 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * (1 - (w * p2 + (1 - w) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * (1 - (w * p2 + (1 - w) * p4))) ^ 2) :
    let z := w * p2 + (1 - w) * p4
    p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * z)) +
      p5 ^ 2 * ((1 / 4) * p2 * (1 - p2) * p4 * (1 - p4)) ≤ 188 / 10000 := by
  intro z
  have hz0 : 0 ≤ z := add_nonneg (mul_nonneg hw.1 hp2.1) (mul_nonneg (sub_nonneg.mpr hw.2) hp4.1)
  have hz1 : z ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hp2.2 hw.1
    have h2 := mul_le_mul_of_nonneg_left hp4.2 (sub_nonneg.mpr hw.2)
    linarith only [h1, h2]
  have hp24 : 0 ≤ p2 * p4 := mul_nonneg hp2.1 hp4.1
  set n := (1 / 4 : ℝ) * (1 - p2) * (1 - p4)
  have hn0 : 0 ≤ n := by have := sub_nonneg.mpr hp2.2; have := sub_nonneg.mpr hp4.2; positivity
  have hN_le : p2 * p4 * n ≤ 1 / 64 := by
    have h1 : p2 * (1 - p2) ≤ 1 / 4 := by linarith only [sq_nonneg (p2 - 1 / 2)]
    have h2 : p4 * (1 - p4) ≤ 1 / 4 := by linarith only [sq_nonneg (p4 - 1 / 2)]
    have h12 := mul_le_mul h1 h2 (mul_nonneg hp4.1 (sub_nonneg.mpr hp4.2)) (by norm_num)
    have : p2 * p4 * n = (1 / 4) * (p2 * (1 - p2) * (p4 * (1 - p4))) := by unfold n; ring
    linarith only [h12, this]
  have hfinish (m : ℝ) (hm0 : 0 ≤ m)
      (hqt : K0 * t * (1 - t * z) ≤ m)
      (hpoly : p2 * p4 * m ^ 2 ≤ (188 / 2500) * (m - n)) :
      p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * z)) + p5 ^ 2 * (p2 * p4 * n) ≤ 188 / 10000 := by
    have h1 : p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * z)) ≤ p5 * (1 - p5) * (p2 * p4 * m) := by
      have := mul_le_mul_of_nonneg_left hqt (mul_nonneg (mul_nonneg hp5.1 (sub_nonneg.mpr hp5.2)) hp24)
      linarith only [this]
    have hstep : p5 * (1 - p5) * (p2 * p4 * m) + p5 ^ 2 * (p2 * p4 * n) ≤ 188 / 10000 := by
      by_cases hcmp : m ≤ 2 * n
      · have hle : p5 * (1 - p5) * m + p5 ^ 2 * n ≤ n := by
          have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg hp5.1 (sub_nonneg.mpr hp5.2))
          have h2' : 0 ≤ (1 - p5) ^ 2 * n := mul_nonneg (sq_nonneg _) hn0
          linarith only [h1', h2']
        have := mul_le_mul_of_nonneg_left hle hp24
        linarith only [this, hN_le]
      · push Not at hcmp
        by_cases hp240 : p2 * p4 = 0
        · simp [hp240]; norm_num
        have hp24p : 0 < p2 * p4 := hp24.lt_of_ne' hp240
        have hM_nn : 0 ≤ p2 * p4 * m := mul_nonneg hp24 hm0
        have hN_nn : 0 ≤ p2 * p4 * n := mul_nonneg hp24 hn0
        have hgt : 2 * (p2 * p4 * n) < p2 * p4 * m := by
          have := mul_lt_mul_of_pos_left hcmp hp24p; linarith only [this]
        have hbd : (p2 * p4 * m) ^ 2 ≤ 4 * (p2 * p4 * m - p2 * p4 * n) * (188 / 10000) := by
          have := mul_le_mul_of_nonneg_left hpoly hp24
          linarith only [this]
        exact max_b_titu hp5 hM_nn hN_nn hgt hbd
    linarith only [h1, hstep]
  have hgoal_eq : p5 ^ 2 * ((1 / 4) * p2 * (1 - p2) * p4 * (1 - p4)) = p5 ^ 2 * (p2 * p4 * n) := by
    unfold n; ring
  rw [hgoal_eq]
  have hz_nn_check : 0 ≤ t * (1 - t * z) := by
    have : t * z ≤ 1 := by
      have := mul_le_mul ht1 hz1 hz0 (by norm_num : (0 : ℝ) ≤ 1); linarith only [this]
    exact mul_nonneg (htlo.le.trans htlo_t) (by linarith only [this])
  by_cases h1 : (1 / 2 : ℝ) / tlo ≤ z
  · have hqt : t * (1 - t * z) ≤ tlo * (1 - tlo * z) := by
      have hdiff : tlo * (1 - tlo * z) - t * (1 - t * z) = (t - tlo) * (z * (t + tlo) - 1) := by ring
      have : 1 ≤ z * (t + tlo) := by
        have h2z : 1 / 2 ≤ z * tlo := by rwa [div_le_iff₀ htlo] at h1
        have h3z : z * tlo ≤ z * t := mul_le_mul_of_nonneg_left htlo_t hz0
        linarith only [h2z, h3z]
      linarith only [hdiff, mul_nonneg (sub_nonneg.mpr htlo_t) (sub_nonneg.mpr this)]
    have hm0 : 0 ≤ fmax * tlo * (1 - tlo * z) := by
      have : 0 ≤ tlo * (1 - tlo * z) := hz_nn_check.trans hqt
      nlinarith
    refine hfinish (fmax * tlo * (1 - tlo * z)) hm0 ?_ (by linarith [hS1 h1])
    calc K0 * t * (1 - t * z) = K0 * (t * (1 - t * z)) := by ring
      _ ≤ fmax * (tlo * (1 - tlo * z)) := mul_le_mul hK0_le hqt hz_nn_check hfmax
      _ = fmax * tlo * (1 - tlo * z) := by ring
  push Not at h1
  by_cases h2 : (1 / 2 : ℝ) ≤ z
  · have hzp : 0 < z := by linarith
    have hqt : t * (1 - t * z) ≤ 1 / (4 * z) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (2 * t * z - 1)]
    have hm0 : 0 ≤ fmax / (4 * z) := by positivity
    refine hfinish (fmax / (4 * z)) hm0 ?_ ?_
    · calc K0 * t * (1 - t * z) = K0 * (t * (1 - t * z)) := by ring
        _ ≤ fmax * (1 / (4 * z)) := mul_le_mul hK0_le hqt hz_nn_check hfmax
        _ = fmax / (4 * z) := by ring
    · have hs := hS2 h2 h1.le
      have hrew : (16 * z ^ 2) * ((188 / 2500 : ℝ) * (fmax / (4 * z) - n) - p2 * p4 * (fmax / (4 * z)) ^ 2) =
          (188 / 2500) * (4 * fmax * z - 16 * z ^ 2 * n) - fmax ^ 2 * p2 * p4 := by
        field_simp; ring
      have hnn : 0 ≤ (16 * z ^ 2) * ((188 / 2500 : ℝ) * (fmax / (4 * z) - n) - p2 * p4 * (fmax / (4 * z)) ^ 2) := by
        linarith
      have hdiv := nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 16 * z ^ 2)
      linarith
  · push Not at h2
    have hqt : t * (1 - t * z) ≤ 1 - z := by
      have hdiff : (1 - z) - t * (1 - t * z) = (1 - t) * (1 - z * (1 + t)) := by ring
      have : z * (1 + t) ≤ 1 := by nlinarith [hz0, ht1]
      linarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr this)]
    have hm0 : 0 ≤ fmax * (1 - z) := mul_nonneg hfmax (by linarith)
    refine hfinish (fmax * (1 - z)) hm0 ?_ (by linarith [hS3 h2.le])
    calc K0 * t * (1 - t * z) = K0 * (t * (1 - t * z)) := by ring
      _ ≤ fmax * (1 - z) := mul_le_mul hK0_le hqt hz_nn_check hfmax

/-- Wrap `c5c_MN_kill` cleanly when `w ∈ [wlo, whi]` and `t ∈ [tlo, 1]` using the two endpoint certificates. -/
private lemma c5c_kill_pair {p2 p4 p5 w wlo whi tlo t fmax K0 : ℝ}
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (hp4 : p4 ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1)
    (hwlo : 0 ≤ wlo) (hwwlo : wlo ≤ w) (hwwhi : w ≤ whi) (hwhi : whi ≤ 1)
    (htlo : 0 < tlo) (htlo_t : tlo ≤ t) (ht1 : t ≤ 1) (hfmax : 0 ≤ fmax)
    (_hK0_nn : 0 ≤ K0) (hK0_le : K0 ≤ fmax)
    (hL1 : (1 / 2 : ℝ) / tlo ≤ wlo * p2 + (1 - wlo) * p4 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * tlo * (1 - tlo * (wlo * p2 + (1 - wlo) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * tlo * (1 - tlo * (wlo * p2 + (1 - wlo) * p4))) ^ 2)
    (hL2 : (1 / 2 : ℝ) ≤ wlo * p2 + (1 - wlo) * p4 → wlo * p2 + (1 - wlo) * p4 ≤ (1 / 2) / tlo →
      0 ≤ (188 / 2500 : ℝ) * (4 * fmax * (wlo * p2 + (1 - wlo) * p4) - 16 * (wlo * p2 + (1 - wlo) * p4) ^ 2 * ((1 / 4) * (1 - p2) * (1 - p4))) -
        fmax ^ 2 * p2 * p4)
    (hL3 : wlo * p2 + (1 - wlo) * p4 ≤ 1 / 2 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * (1 - (wlo * p2 + (1 - wlo) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * (1 - (wlo * p2 + (1 - wlo) * p4))) ^ 2)
    (hR1 : (1 / 2 : ℝ) / tlo ≤ whi * p2 + (1 - whi) * p4 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * tlo * (1 - tlo * (whi * p2 + (1 - whi) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * tlo * (1 - tlo * (whi * p2 + (1 - whi) * p4))) ^ 2)
    (hR2 : (1 / 2 : ℝ) ≤ whi * p2 + (1 - whi) * p4 → whi * p2 + (1 - whi) * p4 ≤ (1 / 2) / tlo →
      0 ≤ (188 / 2500 : ℝ) * (4 * fmax * (whi * p2 + (1 - whi) * p4) - 16 * (whi * p2 + (1 - whi) * p4) ^ 2 * ((1 / 4) * (1 - p2) * (1 - p4))) -
        fmax ^ 2 * p2 * p4)
    (hR3 : whi * p2 + (1 - whi) * p4 ≤ 1 / 2 →
      0 ≤ (188 / 2500 : ℝ) * ((fmax * (1 - (whi * p2 + (1 - whi) * p4))) - (1 / 4) * (1 - p2) * (1 - p4)) -
        p2 * p4 * (fmax * (1 - (whi * p2 + (1 - whi) * p4))) ^ 2) :
    p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * (w * p2 + (1 - w) * p4))) +
      p5 ^ 2 * ((1 / 4) * p2 * (1 - p2) * p4 * (1 - p4)) ≤ 188 / 10000 := by
  have hfac_nn : 0 ≤ p5 * (1 - p5) * (K0 * p2 * p4 * t ^ 2) := by
    have := hp5.1; have := sub_nonneg.mpr hp5.2; have := hp2.1; have := hp4.1; positivity
  by_cases h24 : p2 ≤ p4
  · have hzl : whi * p2 + (1 - whi) * p4 ≤ w * p2 + (1 - w) * p4 := by nlinarith
    have hstep : p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * (w * p2 + (1 - w) * p4))) ≤
        p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * (whi * p2 + (1 - whi) * p4))) := by
      have := mul_le_mul_of_nonneg_left hzl hfac_nn
      linarith
    have hbd := c5c_MN_kill (w := whi) hp2 hp4 hp5
      ⟨hwlo.trans (hwwlo.trans hwwhi), hwhi⟩ htlo htlo_t ht1 hfmax _hK0_nn hK0_le
      hR1 hR2 hR3
    linarith only [hstep, hbd]
  · push Not at h24
    have hzl : wlo * p2 + (1 - wlo) * p4 ≤ w * p2 + (1 - w) * p4 := by nlinarith
    have hstep : p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * (w * p2 + (1 - w) * p4))) ≤
        p5 * (1 - p5) * (K0 * p2 * p4 * t * (1 - t * (wlo * p2 + (1 - wlo) * p4))) := by
      have := mul_le_mul_of_nonneg_left hzl hfac_nn
      linarith only [this]
    have hbd := c5c_MN_kill (w := wlo) hp2 hp4 hp5
      ⟨hwlo, hwwlo.trans (hwwhi.trans hwhi)⟩ htlo htlo_t ht1 hfmax _hK0_nn hK0_le
      hL1 hL2 hL3
    linarith only [hstep, hbd]

/-- Key `c ≤ 3/2` lower-bound lemma on `p₅`. -/
private lemma c5c_p5_lower {p5 u v c c_hi lo : ℝ}
    (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1) (hv0 : 0 < v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hc0 : 0 ≤ c) (hchi : c ≤ c_hi) (hchi_lo : 1 ≤ c_hi) (hchi_le : c_hi ≤ 3 / 2)
    (hlo : lo ∈ Set.Ioo (0 : ℝ) 1)
    (hquad : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      lo / (1 - lo) * (1 + c_hi) * x * (1 - x) ≤ x * (2 - x) + (1 - x) * (2 - c_hi))
    (hfail : (1 - p5) * ((u + v - u * v) - (1 - u) * (1 - v) * (if c ≤ 1 then c * u else u + (c - 1) * v)) <
      p5 * (1 - u) * (1 - v) * (u * v) * (1 + c)) :
    lo ≤ p5 := by
  by_contra! hlt
  have h1u : 0 ≤ 1 - u := by linarith
  have h1v : 0 ≤ 1 - v := by linarith
  have hu0 : 0 < u := hv0.trans_le hvu
  have hterm : u * (u + v - u * v) + v * (1 - u) * (2 - c_hi) ≤
      (u + v - u * v) - (1 - u) * (1 - v) * (if c ≤ 1 then c * u else u + (c - 1) * v) := by
    split_ifs with hc1
    · have h1 : (1 - u) * (1 - v) * (c * u) ≤ (1 - u) * (1 - v) * u := by
        have := mul_nonneg (mul_nonneg h1u h1v) hu0.le; nlinarith
      have heq : (u + v - u * v) - (1 - u) * (1 - v) * u =
          u * (u + v - u * v) + v * (1 - u) * 1 := by ring
      have h2 : v * (1 - u) * (2 - c_hi) ≤ v * (1 - u) * 1 := by
        have := mul_nonneg hv0.le h1u; nlinarith
      linarith
    · push Not at hc1
      have heq : (u + v - u * v) - (1 - u) * (1 - v) * (u + (c - 1) * v) =
          u * (u + v - u * v) + v * (1 - u) * (1 - (c - 1) * (1 - v)) := by ring
      have h2c : 2 - c_hi ≤ 1 - (c - 1) * (1 - v) := by
        have : (c - 1) * (1 - v) ≤ c_hi - 1 := by nlinarith [hv0, h1v, hchi, hc1]
        linarith
      rw [heq]; have := mul_le_mul_of_nonneg_left h2c (mul_nonneg hv0.le h1u); linarith
  have hL_ge : v * (u * (2 - u) + (1 - u) * (2 - c_hi)) ≤
      (u + v - u * v) - (1 - u) * (1 - v) * (if c ≤ 1 then c * u else u + (c - 1) * v) := by
    have hid : u * (u + v - u * v) - v * u * (2 - u) = u * (u - v) := by ring
    have hnn : 0 ≤ u * (u - v) := mul_nonneg hu0.le (sub_nonneg.mpr hvu)
    have h2 : 0 ≤ v * (1 - u) * (2 - c_hi) := by
      have : 0 ≤ 2 - c_hi := by linarith only [hchi_le]
      positivity
    linarith only [hterm, hid, hnn, h2]
  have hq := hquad u ⟨hu0.le, hu1⟩
  have hR_le : p5 * (1 - u) * (1 - v) * (u * v) * (1 + c) ≤
      lo * (1 - u) * (u * v) * (1 + c_hi) := by
    have h1 : p5 * (1 + c) ≤ lo * (1 + c_hi) := by nlinarith [hp5.1, hlt, hc0, hchi]
    have h2 : (1 - v) * (p5 * (1 + c)) ≤ 1 * (lo * (1 + c_hi)) := by
      have : 0 ≤ p5 * (1 + c) := mul_nonneg hp5.1 (by linarith)
      have : 0 ≤ lo * (1 + c_hi) := mul_nonneg hlo.1.le (by linarith)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1u (mul_nonneg hu0.le hv0.le))
    linarith
  have h1lo : 0 < 1 - lo := sub_pos.mpr hlo.2
  have hL_nn : 0 ≤ v * (u * (2 - u) + (1 - u) * (2 - c_hi)) := by
    have : 0 ≤ 2 - c_hi := by linarith
    have : 0 ≤ 2 - u := by linarith
    positivity
  have hL1 : (1 - lo) * (v * (u * (2 - u) + (1 - u) * (2 - c_hi))) ≤
      (1 - p5) * ((u + v - u * v) - (1 - u) * (1 - v) * (if c ≤ 1 then c * u else u + (c - 1) * v)) :=
    mul_le_mul (by linarith) hL_ge hL_nn (sub_nonneg.mpr hp5.2)
  have hq_mul : lo * (1 - u) * (u * v) * (1 + c_hi) ≤
      (1 - lo) * (v * (u * (2 - u) + (1 - u) * (2 - c_hi))) := by
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg h1lo.le hv0.le)
    have hrew : (1 - lo) * v * (lo / (1 - lo) * (1 + c_hi) * u * (1 - u)) =
        lo * (1 - u) * (u * v) * (1 + c_hi) := by field_simp
    linarith
  linarith

private lemma peak_poly_le {s c cf : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hc2 : c ≤ 2)
    (_hcf0 : 0 ≤ cf) (hcf : cf ≤ 6 / 25) :
    let M := 1 - s ^ 2 * (3 - s) / 4
    let N := s ^ 2 * (2 - s) ^ 2 / 16 * (1 + c)
    cf * M ^ 2 ≤ 4 * (M - N) * (188 / 3100) := by
  intro M N
  have hN3 : N ≤ 3 * s ^ 2 * (2 - s) ^ 2 / 16 := by
    unfold N; have : 0 ≤ s ^ 2 * (2 - s) ^ 2 := by positivity
    nlinarith [hc2]
  have hD_ge : M - 3 * s ^ 2 * (2 - s) ^ 2 / 16 ≤ M - N := by linarith
  have hM_fac : M = (2 - s) ^ 2 * (1 + s) / 4 := by unfold M; ring
  have hcore : 186 * (2 - s) ^ 2 * (1 + s) ^ 2 ≤ 188 * (4 + 4 * s - 3 * s ^ 2) := by
    have hexact : 188 * (4 + 4 * s - 3 * s ^ 2) - 186 * (2 - s) ^ 2 * (1 + s) ^ 2 =
        2 * (2 - s) * (2 + 3 * s) + 186 * s ^ 3 * (2 - s) := by ring
    have h1 : 0 ≤ 2 - s := by linarith
    have h2 : 0 ≤ 2 + 3 * s := by linarith
    have : 0 ≤ 2 * (2 - s) * (2 + 3 * s) + 186 * s ^ 3 * (2 - s) := by positivity
    linarith
  have hM2 : 186 * M ^ 2 ≤ 188 * (M - 3 * s ^ 2 * (2 - s) ^ 2 / 16) := by
    rw [hM_fac]
    have h1 : 188 * ((2 - s) ^ 2 * (1 + s) / 4 - 3 * s ^ 2 * (2 - s) ^ 2 / 16) -
        186 * ((2 - s) ^ 2 * (1 + s) / 4) ^ 2 =
        (2 - s) ^ 2 / 16 * (188 * (4 + 4 * s - 3 * s ^ 2) - 186 * (2 - s) ^ 2 * (1 + s) ^ 2) := by ring
    have : 0 ≤ (2 - s) ^ 2 / 16 * (188 * (4 + 4 * s - 3 * s ^ 2) - 186 * (2 - s) ^ 2 * (1 + s) ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hfin : (6 / 25 : ℝ) * M ^ 2 ≤ 4 * (M - N) * (188 / 3100) := by linarith
  exact (mul_le_mul_of_nonneg_right hcf (sq_nonneg M)).trans hfin

private lemma peak_poly_quarter_le {s c : ℝ} (hs_lo : 1 / 2 ≤ s) (hs2 : s ≤ 2) (hc2 : c ≤ 2) :
    let M := 1 - s ^ 2 * (3 - s) / 4
    let N := s ^ 2 * (2 - s) ^ 2 / 16 * (1 + c)
    (1 / 4 : ℝ) * M ^ 2 ≤ 4 * (M - N) * (188 / 3100) := by
  intro M N
  have hN3 : N ≤ 3 * s ^ 2 * (2 - s) ^ 2 / 16 := by
    unfold N; have : 0 ≤ s ^ 2 * (2 - s) ^ 2 := by positivity
    nlinarith [hc2]
  have hM_fac : M = (2 - s) ^ 2 * (1 + s) / 4 := by unfold M; ring
  have hcore : 775 * (2 - s) ^ 2 * (1 + s) ^ 2 ≤ 752 * (4 + 4 * s - 3 * s ^ 2) := by
    set y := (2 * s - 1) / 3
    have hy0 : 0 ≤ y := by unfold y; linarith only [hs_lo]
    have hy1 : 0 ≤ 1 - y := by unfold y; linarith only [hs2]
    have hb : 16 * (752 * (4 + 4 * s - 3 * s ^ 2) - 775 * (2 - s) ^ 2 * (1 + s) ^ 2) =
        393 * (1 - y) ^ 4 + 19620 * y * (1 - y) ^ 3 + 100836 * y ^ 2 * (1 - y) ^ 2 +
        144384 * y ^ 3 * (1 - y) := by
      have : s = (1 + 3 * y) / 2 := by unfold y; ring
      rw [this]; ring
    have hnn : 0 ≤ 393 * (1 - y) ^ 4 + 19620 * y * (1 - y) ^ 3 + 100836 * y ^ 2 * (1 - y) ^ 2 +
        144384 * y ^ 3 * (1 - y) := by positivity
    linarith only [hb, hnn]
  have hM2 : 775 * M ^ 2 ≤ 752 * (M - 3 * s ^ 2 * (2 - s) ^ 2 / 16) := by
    rw [hM_fac]
    have h1 : 752 * ((2 - s) ^ 2 * (1 + s) / 4 - 3 * s ^ 2 * (2 - s) ^ 2 / 16) -
        775 * ((2 - s) ^ 2 * (1 + s) / 4) ^ 2 =
        (2 - s) ^ 2 / 16 * (752 * (4 + 4 * s - 3 * s ^ 2) - 775 * (2 - s) ^ 2 * (1 + s) ^ 2) := by ring
    have hnn := mul_nonneg (show 0 ≤ (2 - s) ^ 2 / 16 by positivity) (sub_nonneg.mpr hcore)
    linarith only [h1, hnn]
  linarith only [hN3, hM2]

private lemma c5c_c_ge_helper {c p5 s lo cf : ℝ}
    (hc0 : 0 ≤ c) (hc_hi : c ≤ 2) (hlo0 : 1 / 2 ≤ lo) (hlo : lo ≤ p5) (hp5 : p5 ≤ 1)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hcf_le : c / (1 + c) ^ 2 ≤ cf) (hcf0 : 0 ≤ cf)
    (hquad : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      cf * (lo * (1 - lo) * (1 - x ^ 2 * (3 - x) / 4) +
        lo ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * (1 + c)) ≤ 188 / 3100)
    (hN_bd : cf * (3 / 16) ≤ 188 / 3100)
    (hpeak_bd : cf ≤ 6 / 25 ∨ (59 / 100 ≤ lo ∧ cf ≤ 1 / 4)) :
    (31 : ℝ) / 100 * (c / (1 + c) ^ 2) * (p5 * (1 - p5) * (1 - s ^ 2 * (3 - s) / 4) +
      p5 ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c)) ≤ 188 / 10000 := by
  set M := 1 - s ^ 2 * (3 - s) / 4
  set N := s ^ 2 * (2 - s) ^ 2 / 16 * (1 + c)
  have hcf_nn : 0 ≤ c / (1 + c) ^ 2 := by positivity
  have hM_nn : 0 ≤ M := by
    have : M = (2 - s) ^ 2 * (1 + s) / 4 := by unfold M; ring
    rw [this]; positivity
  have hN_nn : 0 ≤ N := by unfold N; positivity
  suffices hgoal : (c / (1 + c) ^ 2) * (p5 * (1 - p5) * M + p5 ^ 2 * N) ≤ 188 / 3100 by
    have hrw : p5 * (1 - p5) * (1 - s ^ 2 * (3 - s) / 4) +
        p5 ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c) = p5 * (1 - p5) * M + p5 ^ 2 * N := by
      unfold M N; ring
    rw [hrw]; linarith
  by_cases hNM : M ≤ N
  · have h1 : p5 * (1 - p5) * M + p5 ^ 2 * N ≤ N := by
      have hp50 : 0 ≤ p5 := by linarith
      have h2 := mul_le_mul_of_nonneg_left hNM (mul_nonneg hp50 (sub_nonneg.mpr hp5))
      nlinarith
    have hsq : N ≤ 3 / 16 := by
      have : s * (2 - s) ≤ 1 := by linarith [sq_nonneg (s - 1)]
      have hsn : 0 ≤ s * (2 - s) := mul_nonneg hs0 (by linarith)
      have : (s * (2 - s)) ^ 2 ≤ 1 := by nlinarith
      unfold N; nlinarith
    exact ((mul_le_mul_of_nonneg_left h1 hcf_nn).trans (mul_le_mul hcf_le hsq hN_nn hcf0)).trans hN_bd
  push Not at hNM
  by_cases hpeak : M ≤ 2 * lo * (M - N)
  · have h1 : p5 * (1 - p5) * M + p5 ^ 2 * N ≤ lo * (1 - lo) * M + lo ^ 2 * N := by
      have hdiff : (lo * (1 - lo) * M + lo ^ 2 * N) - (p5 * (1 - p5) * M + p5 ^ 2 * N) =
          (p5 - lo) * ((p5 + lo) * (M - N) - M) := by ring
      have : 0 ≤ (p5 - lo) * ((p5 + lo) * (M - N) - M) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have hlo_nn : 0 ≤ lo * (1 - lo) * M + lo ^ 2 * N := by
      have : 0 ≤ lo := by linarith
      have : 0 ≤ 1 - lo := by
        -- if lo > 1 then lo ≤ p5 ≤ 1 impossible
        linarith
      positivity
    have h2 : (c / (1 + c) ^ 2) * (lo * (1 - lo) * M + lo ^ 2 * N) ≤
        cf * (lo * (1 - lo) * M + lo ^ 2 * N) := mul_le_mul_of_nonneg_right hcf_le hlo_nn
    have h3 := hquad s hs0 hs2
    have heq : lo * (1 - lo) * (1 - s ^ 2 * (3 - s) / 4) +
        lo ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c) = lo * (1 - lo) * M + lo ^ 2 * N := by
      unfold M N; ring
    rw [heq] at h3
    exact ((mul_le_mul_of_nonneg_left h1 hcf_nn).trans h2).trans h3
  · push Not at hpeak
    have hD : 0 < M - N := sub_pos.mpr hNM
    have hq := quad_max_le (A := M) (B := M - N) (x := p5) hD.le
    have heq : p5 * (1 - p5) * M + p5 ^ 2 * N = M * p5 - (M - N) * p5 ^ 2 := by ring
    rw [heq]
    have hpk : cf * M ^ 2 ≤ 4 * (M - N) * (188 / 3100) := by
      rcases hpeak_bd with h625 | ⟨hlo59, hcf4⟩
      · exact peak_poly_le hs0 hs2 hc_hi hcf0 h625
      · have hs_lo : 1 / 2 ≤ s := by
          by_contra! hs_lt
          have hM_ge : 13 / 16 ≤ M := by
            have hs2_le : s ^ 2 ≤ 1 / 4 := by
              have := mul_le_mul hs_lt.le hs_lt.le hs0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              linarith only [this]
            have hm := mul_le_mul hs2_le (show 3 - s ≤ 3 by linarith only [hs0])
              (by linarith only [hs2]) (by norm_num)
            unfold M; linarith only [hm]
          have hN_le : N ≤ 27 / 256 := by
            have h1 : s * (2 - s) ≤ 3 / 4 := by
              have hid : (3 / 4 : ℝ) - s * (2 - s) = (1 / 2 - s) * (3 / 2 - s) := by ring
              have := mul_nonneg (show 0 ≤ 1 / 2 - s by linarith only [hs_lt])
                (show 0 ≤ 3 / 2 - s by linarith only [hs_lt])
              linarith only [hid, this]
            have h2 : (s * (2 - s)) ^ 2 ≤ 9 / 16 := by
              have hnn : 0 ≤ s * (2 - s) := mul_nonneg hs0 (by linarith only [hs2])
              have := pow_le_pow_left₀ hnn h1 2; linarith only [this]
            have h3 := mul_le_mul h2 (show 1 + c ≤ 3 by linarith only [hc_hi])
              (by linarith only [hc0]) (by norm_num)
            unfold N; linarith only [h3]
          have hdiff : 0 ≤ (2 * lo - 1) * M - 2 * lo * N := by
            have h1 := mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ 2 * lo - 1 by linarith only [hlo59])
            have h2 := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ 2 * lo by linarith only [hlo59])
            linarith only [h1, h2, hlo59]
          linarith only [hpeak, hdiff]
        exact (mul_le_mul_of_nonneg_right hcf4 (sq_nonneg M)).trans (peak_poly_quarter_le hs_lo hs2 hc_hi)
    have hbd : (c / (1 + c) ^ 2) * M ^ 2 ≤ 4 * (M - N) * (188 / 3100) :=
      (mul_le_mul_of_nonneg_right hcf_le (sq_nonneg M)).trans hpk
    have hmul : 4 * (M - N) * ((c / (1 + c) ^ 2) * (M * p5 - (M - N) * p5 ^ 2)) ≤
        4 * (M - N) * (188 / 3100) := by
      calc 4 * (M - N) * ((c / (1 + c) ^ 2) * (M * p5 - (M - N) * p5 ^ 2))
          = (c / (1 + c) ^ 2) * (4 * (M - N) * (M * p5 - (M - N) * p5 ^ 2)) := by ring
        _ ≤ (c / (1 + c) ^ 2) * M ^ 2 := mul_le_mul_of_nonneg_left hq hcf_nn
        _ ≤ 4 * (M - N) * (188 / 3100) := hbd
    exact le_of_mul_le_mul_left hmul (by positivity)

private lemma c5c_and_case3a {p0 p1' p2' p3' p4' p5 H T A S s_ab T3 c : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp1' : p1' ∈ Set.Icc (0 : ℝ) 1)
    (hp2' : p2' ∈ Set.Icc (0 : ℝ) 1) (hp3' : p3' ∈ Set.Icc (0 : ℝ) 1)
    (hp4' : p4' ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1)
    (hT3_pos : 0 < T3) (hsab_pos : 0 < s_ab) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hS_eq : S = c * T3) (hA_eq : A = (1 + c) * T3) (hS_eq' : S = p0 * s_ab)
    (hEq_H : H = p0 * p1' * p2' * p3' * p4' * p5)
    (hEq_T : T = c5cAndT p0 p1' p2' p3' p4' p5)
    (hEq_A : A = 1 - p1' * p3')
    (hEq_s : s_ab = p1' * (1 - p3') + p3' * (1 - p1'))
    (hEq_T3 : T3 = triT p0 p1' p3')
    (hK_31 : p1' * p3' * A ^ 2 / s_ab ≤ 31 / 100)
    (hCB : p0 * (p3' * (1 - p1')) ≤ p0 * (p1' * (1 - p3')))
    (hTB : p0 * (p1' * (1 - p3')) ≤ T3)
    (hfail' : (1 - p5) * ((1 - p2') + (1 - p4') - (1 - p2') * (1 - p4')) * T3 <
      p2' * p4' * (p5 * (1 - p2') * (1 - p4') * A +
        (1 - p5) * (p0 * p1' * (1 - p3') * (1 - p2') + p0 * p3' * (1 - p1') * (1 - p4')))) :
    H * T ≤ 188 / 10000 := by
  set a' := p1' * (1 - p3'); set b' := p3' * (1 - p1')
  set B' := p0 * a'; set C' := p0 * b'
  have hB'_nn : 0 ≤ B' := mul_nonneg hp0.1 (mul_nonneg hp1'.1 (sub_nonneg.mpr hp3'.2))
  have hC'_nn : 0 ≤ C' := mul_nonneg hp0.1 (mul_nonneg hp3'.1 (sub_nonneg.mpr hp1'.2))
  have hTC : C' ≤ T3 := hCB.trans hTB
  -- Sealed `(σ, π)` proof for `T3 ≥ max(B', C')` and `c < 2`!
  set d2' := 1 - p2'; set d4' := 1 - p4'
  have hd2' : d2' ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp2'.2, sub_le_self _ hp2'.1⟩
  have hd4' : d4' ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp4'.2, sub_le_self _ hp4'.1⟩
  have hfail0 := hfail'
  set s := d2' + d4'; set π := d2' * d4'
  have hs0 : 0 ≤ s := add_nonneg hd2'.1 hd4'.1
  have hs2 : s ≤ 2 := by linarith [hd2'.2, hd4'.2]
  have hπ0 : 0 ≤ π := mul_nonneg hd2'.1 hd4'.1
  have hπ_am : 4 * π ≤ s ^ 2 := by unfold s π; linarith [sq_nonneg (d2' - d4')]
  have hp24_eq : p2' * p4' = 1 - s + π := by unfold s π d2' d4'; ring
  have hp24_nn : 0 ≤ p2' * p4' := mul_nonneg hp2'.1 hp4'.1
  have hBC_s : B' * d2' + C' * d4' ≤ s * T3 := by
    unfold s; have := mul_le_mul_of_nonneg_right hTB hd2'.1; have := mul_le_mul_of_nonneg_right hTC hd4'.1; linarith
  by_cases hp5_half : p5 ≤ 1 / 2
  · have hcore : 0 ≤ (s - π) - (1 - s + π) * s - 3 * (1 - s + π) * π := by
      have hid : (s - π) - (1 - s + π) * s - 3 * (1 - s + π) * π =
          (s ^ 2 - 4 * π) + π * (2 * s - 3 * π) := by ring
      rw [hid]
      have h2 : 0 ≤ 2 * s - 3 * π := by
        have h3π : 3 * π ≤ (3 / 4) * s ^ 2 := by linarith only [hπ_am]
        have hs2l : s ^ 2 ≤ 2 * s := by linarith only [mul_nonneg hs0 (sub_nonneg.mpr hs2)]
        linarith only [h3π, hs2l, hs0]
      linarith only [mul_nonneg hπ0 h2, hπ_am]
    have hcontra : p2' * p4' * (p5 * d2' * d4' * A + (1 - p5) * (B' * d2' + C' * d4')) ≤
        (1 - p5) * (d2' + d4' - d2' * d4') * T3 := by
      rw [hp24_eq, hA_eq]
      have hA_le3 : (1 + c) * T3 ≤ 3 * T3 := mul_le_mul_of_nonneg_right (by linarith only [hc2]) hT3_pos.le
      have hp1'' : p5 * π * ((1 + c) * T3) ≤ (1 - p5) * (3 * π * T3) := by
        have ha := mul_le_mul_of_nonneg_left hA_le3 (mul_nonneg hp5.1 hπ0)
        have hb := mul_le_mul_of_nonneg_right (show p5 ≤ 1 - p5 by linarith only [hp5_half])
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hπ0) hT3_pos.le)
        linarith only [ha, hb]
      have hp2'' : (1 - p5) * (B' * d2' + C' * d4') ≤ (1 - p5) * (s * T3) :=
        mul_le_mul_of_nonneg_left hBC_s (sub_nonneg.mpr hp5.2)
      have hsum_le : p5 * π * ((1 + c) * T3) + (1 - p5) * (B' * d2' + C' * d4') ≤
          (1 - p5) * (s + 3 * π) * T3 := by linarith only [hp1'', hp2'']
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 - s + π by rwa [← hp24_eq])
      have h2 := mul_le_mul_of_nonneg_left hcore (mul_nonneg (sub_nonneg.mpr hp5.2) hT3_pos.le)
      linarith only [h1, h2]
    exact (not_lt.mpr hcontra (by
      change (1 - p5) * (d2' + d4' - d2' * d4') * T3 <
        p2' * p4' * (p5 * d2' * d4' * A + (1 - p5) * (B' * d2' + C' * d4'))
      convert hfail0 using 1; unfold B' C' a' b'; ring)).elim
  push Not at hp5_half
  have h1s_bd : (1 - s + π) * (1 + s) ≤ 1 - s ^ 2 * (3 - s) / 4 := by
    have := mul_le_mul_of_nonneg_right hπ_am (show 0 ≤ 1 + s by linarith); linarith
  have hπp24_bd : (1 - s + π) * π ≤ s ^ 2 * (2 - s) ^ 2 / 16 := by
    have hid : (1 - s + π) * π = (d2' * (1 - d2')) * (d4' * (1 - d4')) := by unfold s π d2' d4'; ring
    rw [hid]
    have h1 : 0 ≤ d2' * (1 - d2') := mul_nonneg hd2'.1 (sub_nonneg.mpr hd2'.2)
    have h2 : 0 ≤ d4' * (1 - d4') := mul_nonneg hd4'.1 (sub_nonneg.mpr hd4'.2)
    have ham : 4 * (d2' * (1 - d2')) * (d4' * (1 - d4')) ≤ (d2' * (1 - d2') + d4' * (1 - d4')) ^ 2 := by
      linarith [sq_nonneg (d2' * (1 - d2') - d4' * (1 - d4'))]
    have hsum : d2' * (1 - d2') + d4' * (1 - d4') ≤ s * (2 - s) / 2 := by
      unfold s; linarith [sq_nonneg (d2' - d4')]
    have hsq : (d2' * (1 - d2') + d4' * (1 - d4')) ^ 2 ≤ (s * (2 - s) / 2) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg h1 h2) hsum 2
    linarith
  have hK3_le : p0 * p1' * p3' * T3 ≤ (31 / 100) * (c / (1 + c) ^ 2) := by
    have h1 : p0 * p1' * p3' * T3 = (p1' * p3' * A ^ 2 / s_ab) * (c / (1 + c) ^ 2) := by
      rw [hA_eq]; have hs1 : c = p0 * s_ab / T3 := by
        rw [eq_div_iff hT3_pos.ne']; linarith only [hS_eq', hS_eq]
      have hden : T3 + p0 * s_ab ≠ 0 := by linarith only [hT3_pos, mul_nonneg hp0.1 hsab_pos.le]
      rw [hs1]; field_simp [hsab_pos.ne', hT3_pos.ne', hden]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hK_31 (by positivity)
  have hV_le : H * T ≤ (31 : ℝ) / 100 * (c / (1 + c) ^ 2) *
      (p5 * (1 - p5) * (1 - s ^ 2 * (3 - s) / 4) + p5 ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c)) := by
    have hT_eq' : T = p5 * π * A + (1 - p5) * (T3 + B' * d2' + C' * d4') := by
      rw [hEq_T]; unfold c5cAndT π d2' d4' B' C' a' b'; rw [hEq_A, hEq_T3]; unfold triT; ring
    have hT_bd : T ≤ T3 * (p5 * π * (1 + c) + (1 - p5) * (1 + s)) := by
      rw [hT_eq', hA_eq]
      have := mul_le_mul_of_nonneg_left hBC_s (sub_nonneg.mpr hp5.2)
      linarith
    have hHe : H = p0 * p1' * p3' * (1 - s + π) * p5 := by rw [hEq_H, ← hp24_eq]; ring
    have hHT1 : H * T ≤ (p0 * p1' * p3' * T3) *
        (p5 * (1 - p5) * ((1 - s + π) * (1 + s)) + p5 ^ 2 * ((1 - s + π) * π) * (1 + c)) := by
      rw [hHe]
      have := mul_le_mul_of_nonneg_left hT_bd
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp0.1 hp1'.1) hp3'.1) (hp24_eq ▸ hp24_nn)) hp5.1)
      linarith
    have hfac_nn : 0 ≤ p5 * (1 - p5) * (1 - s ^ 2 * (3 - s) / 4) +
        p5 ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c) := by
      have : 0 ≤ 1 - s ^ 2 * (3 - s) / 4 := by
        have : 1 - s ^ 2 * (3 - s) / 4 = (2 - s) ^ 2 * (1 + s) / 4 := by ring
        rw [this]; positivity
      have := hp5.1; have := sub_nonneg.mpr hp5.2; positivity
    have hHT2 : H * T ≤ (p0 * p1' * p3' * T3) *
        (p5 * (1 - p5) * (1 - s ^ 2 * (3 - s) / 4) + p5 ^ 2 * (s ^ 2 * (2 - s) ^ 2 / 16) * (1 + c)) := by
      refine hHT1.trans (mul_le_mul_of_nonneg_left ?_ (by have := hp0.1; have := hp1'.1; have := hp3'.1; positivity))
      have t1 := mul_le_mul_of_nonneg_left h1s_bd (mul_nonneg hp5.1 (sub_nonneg.mpr hp5.2))
      have t2 := mul_le_mul_of_nonneg_left hπp24_bd (mul_nonneg (sq_nonneg p5) (show 0 ≤ 1 + c by linarith only [hc0]))
      linarith only [t1, t2]
    exact hHT2.trans (mul_le_mul_of_nonneg_right hK3_le hfac_nn)
  -- Extract `hfail_uv` in `(u', v') = (max d2' d4', min d2' d4')` with `0 < v'`!
  have hfail_uv : 0 < min d2' d4' ∧
      (1 - p5) * ((max d2' d4' + min d2' d4' - max d2' d4' * min d2' d4') -
        (1 - max d2' d4') * (1 - min d2' d4') *
          (if c ≤ 1 then c * max d2' d4' else max d2' d4' + (c - 1) * min d2' d4')) <
      p5 * (1 - max d2' d4') * (1 - min d2' d4') * (max d2' d4' * min d2' d4') * (1 + c) := by
    set u' := max d2' d4'; set v' := min d2' d4'
    have hsu : s = u' + v' := by unfold s u' v'; linarith [min_add_max d2' d4']
    have hπu : π = u' * v' := by unfold π u' v'; exact (min_mul_max d2' d4').symm.trans (mul_comm _ _)
    have hp24u : p2' * p4' = (1 - u') * (1 - v') := by rw [hp24_eq, hsu, hπu]; ring
    have hv_pos : 0 < v' := by
      by_contra! hle
      have hv0 : v' = 0 := le_antisymm hle (le_min hd2'.1 hd4'.1)
      by_cases h24 : d2' ≤ d4'
      · have hd20 : d2' = 0 := by dsimp only [v'] at hv0; rwa [min_eq_left h24] at hv0
        dsimp only [s, π] at hfail0; rw [hd20] at hfail0
        simp only [zero_add, zero_mul, sub_zero, mul_zero] at hfail0
        have h1 : p0 * p3' * (1 - p1') * d4' ≤ d4' * T3 := by
          have := mul_le_mul_of_nonneg_right hTC hd4'.1; unfold C' b' at this; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp24_nn (sub_nonneg.mpr hp5.2))
        have h3 : p2' * p4' ≤ 1 := mul_le_one₀ hp2'.2 hp4'.1 hp4'.2
        have h4 : 0 ≤ (1 - p5) * d4' * T3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp5.2) hd4'.1) hT3_pos.le
        have h5 := mul_le_mul_of_nonneg_right h3 h4
        linarith only [hfail0, h2, h5]
      · push Not at h24
        have hd40 : d4' = 0 := by dsimp only [v'] at hv0; rwa [min_eq_right h24.le] at hv0
        dsimp only [s, π] at hfail0; rw [hd40] at hfail0
        simp only [add_zero, mul_zero, sub_zero] at hfail0
        have h1 : p0 * p1' * (1 - p3') * d2' ≤ d2' * T3 := by
          have := mul_le_mul_of_nonneg_right hTB hd2'.1; unfold B' a' at this; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp24_nn (sub_nonneg.mpr hp5.2))
        have h3 : p2' * p4' ≤ 1 := mul_le_one₀ hp2'.2 hp4'.1 hp4'.2
        have h4 : 0 ≤ (1 - p5) * d2' * T3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp5.2) hd2'.1) hT3_pos.le
        have h5 := mul_le_mul_of_nonneg_right h3 h4
        linarith only [hfail0, h2, h5]
    have hBC_eff : B' * d2' + C' * d4' ≤ (if c ≤ 1 then c * u' else u' + (c - 1) * v') * T3 := by
      split_ifs with hc1
      · have h1 : B' * d2' + C' * d4' ≤ (B' + C') * u' := by
          have := mul_le_mul_of_nonneg_left (le_max_left d2' d4') hB'_nn
          have := mul_le_mul_of_nonneg_left (le_max_right d2' d4') hC'_nn
          linarith
        have hBC_S : B' + C' = S := by unfold B' C'; rw [← mul_add, ← hEq_s, hS_eq']
        rw [hBC_S, hS_eq] at h1; linarith
      · push Not at hc1
        have hBC_S : B' + C' = S := by unfold B' C'; rw [← mul_add, ← hEq_s, hS_eq']
        by_cases h24 : d2' ≤ d4'
        · have hu' : u' = d4' := max_eq_right h24
          have hv' : v' = d2' := min_eq_left h24
          rw [hu', hv']
          have hid : B' * d2' + C' * d4' = C' * (d4' - d2') + (B' + C') * d2' := by ring
          have hm := mul_le_mul_of_nonneg_right hTC (sub_nonneg.mpr h24)
          rw [hid, hBC_S, hS_eq]; linarith only [hm]
        · push Not at h24
          have hu' : u' = d2' := max_eq_left h24.le
          have hv' : v' = d4' := min_eq_right h24.le
          rw [hu', hv']
          have hid : B' * d2' + C' * d4' = B' * (d2' - d4') + (B' + C') * d4' := by ring
          have hm := mul_le_mul_of_nonneg_right hTB (sub_nonneg.mpr h24.le)
          rw [hid, hBC_S, hS_eq]; linarith only [hm]
    refine ⟨hv_pos, ?_⟩
    rw [hA_eq] at hfail0
    have hstep := mul_le_mul_of_nonneg_left hBC_eff (mul_nonneg hp24_nn (sub_nonneg.mpr hp5.2))
    have hlt1 : (1 - p5) * ((u' + v' - u' * v') - (1 - u') * (1 - v') *
        (if c ≤ 1 then c * u' else u' + (c - 1) * v')) * T3 <
        p5 * (1 - u') * (1 - v') * (u' * v') * (1 + c) * T3 := by
      rw [hp24u] at hfail0 hstep
      have h2 : p5 * d2' * d4' = p5 * (u' * v') := by rw [← hπu]; unfold π; ring
      have h3 : p0 * p1' * (1 - p3') * d2' + p0 * p3' * (1 - p1') * d4' = B' * d2' + C' * d4' := by
        unfold B' C' a' b'; ring
      rw [h2, h3, show s - π = u' + v' - u' * v' by rw [hsu, hπu]] at hfail0
      linarith only [hfail0, hstep]
    exact lt_of_mul_lt_mul_right hlt1 hT3_pos.le
  -- Helper for the 4 c-subcases: [3/2, 2], [6/5, 3/2], [1, 6/5], [0, 1]
  by_cases hc15 : 3 / 2 ≤ c
  · refine hV_le.trans (c5c_c_ge_helper (cf := 6 / 25) hc0 hc2 (by norm_num) hp5_half.le hp5.2 hs0 hs2
      (by
        rw [div_le_iff₀ (by positivity)]
        have hfac : (6 / 25 : ℝ) * (1 + c) ^ 2 - c = (3 * c - 2) * (2 * c - 3) / 25 := by ring
        have hm := mul_nonneg (show 0 ≤ 3 * c - 2 by linarith only [hc15]) (show 0 ≤ 2 * c - 3 by linarith only [hc15])
        linarith only [hfac, hm]) (by norm_num)
      (fun x hx0 hx2 => by
        have hsq : x ^ 2 * (2 - x) ^ 2 / 16 * (1 + c) ≤ 3 * (x ^ 2 * (2 - x) ^ 2) / 16 := by
          have h := mul_le_mul_of_nonneg_left (show 1 + c ≤ 3 by linarith only [hc2])
            (show 0 ≤ x ^ 2 * (2 - x) ^ 2 / 16 by positivity)
          linarith only [h]
        have hneg : 3 * (2 - x) ^ 2 - 4 * (3 - x) ≤ 0 := by
          have hid : 3 * (2 - x) ^ 2 - 4 * (3 - x) = x * (3 * x - 8) := by ring
          rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith only [hx2])
        have hmain : (1 - x ^ 2 * (3 - x) / 4) + 3 * (x ^ 2 * (2 - x) ^ 2) / 16 ≤ 1 := by
          have hid : 3 * (x ^ 2 * (2 - x) ^ 2) / 16 - x ^ 2 * (3 - x) / 4 =
              x ^ 2 / 16 * (3 * (2 - x) ^ 2 - 4 * (3 - x)) := by ring
          have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x ^ 2 / 16 by positivity) hneg
          linarith only [hid, hm]
        linarith only [hsq, hmain]) (by norm_num) (Or.inl le_rfl))
  by_cases hc12 : 6 / 5 ≤ c
  · have hp5_59 : 59 / 100 ≤ p5 :=
      c5c_p5_lower hp5 hfail_uv.1 min_le_max (max_le hd2'.2 hd4'.2) hc0 (le_of_not_ge hc15)
        (by norm_num) le_rfl ⟨by norm_num, by norm_num⟩
        (fun x _ => by
          have hqe : x * (2 - x) + (1 - x) * (2 - 3 / 2) -
              (59 / 100 : ℝ) / (1 - 59 / 100) * (1 + 3 / 2) * x * (1 - x) =
              (213 / 82) * (x - 86 / 213) ^ 2 + 1337 / 17466 := by ring
          linarith only [hqe, sq_nonneg (x - 86 / 213)]) hfail_uv.2
    refine hV_le.trans (c5c_c_ge_helper (cf := 1 / 4) hc0 hc2 (by norm_num) hp5_59 hp5.2 hs0 hs2
      (by
        rw [div_le_iff₀ (by positivity)]
        have hid : (1 / 4 : ℝ) * (1 + c) ^ 2 - c = (c - 1) ^ 2 / 4 := by ring
        linarith only [hid, sq_nonneg (c - 1)]) (by norm_num)
      (fun x hx0 hx2 => by
        have h := mul_le_mul_of_nonneg_left (show 1 + c ≤ 5 / 2 by linarith only [hc15])
          (show 0 ≤ (59 / 100 : ℝ) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) by positivity)
        have hbern := SixEdgeBern.c5c_hc12_p hx0 hx2
        linarith only [h, hbern]) (by norm_num) (Or.inr ⟨by norm_num, le_rfl⟩))
  by_cases hc10 : 1 ≤ c
  · have hp5_65 : 65 / 100 ≤ p5 :=
      c5c_p5_lower hp5 hfail_uv.1 min_le_max (max_le hd2'.2 hd4'.2) hc0 (le_of_not_ge hc12)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (fun x _ => by
          have hqe : x * (2 - x) + (1 - x) * (2 - 6 / 5) -
              (65 / 100 : ℝ) / (1 - 65 / 100) * (1 + 6 / 5) * x * (1 - x) =
              (108 / 35) * (x - 101 / 216) ^ 2 + 379 / 3024 := by ring
          linarith only [hqe, sq_nonneg (x - 101 / 216)]) hfail_uv.2
    refine hV_le.trans (c5c_c_ge_helper (cf := 1 / 4) hc0 hc2 (by norm_num) hp5_65 hp5.2 hs0 hs2
      (by
        rw [div_le_iff₀ (by positivity)]
        have hid : (1 / 4 : ℝ) * (1 + c) ^ 2 - c = (c - 1) ^ 2 / 4 := by ring
        linarith only [hid, sq_nonneg (c - 1)]) (by norm_num)
      (fun x hx0 hx2 => by
        have h := mul_le_mul_of_nonneg_left (show 1 + c ≤ 11 / 5 by linarith only [hc12])
          (show 0 ≤ (65 / 100 : ℝ) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) by positivity)
        have hbern := SixEdgeBern.c5c_hc10_p hx0 hx2
        linarith only [h, hbern]) (by norm_num) (Or.inr ⟨by norm_num, le_rfl⟩))
  · have hp5_66 : 2 / 3 ≤ p5 :=
      c5c_p5_lower hp5 hfail_uv.1 min_le_max (max_le hd2'.2 hd4'.2) hc0 (le_of_not_ge hc10)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (fun x _ => by
          have hqe : x * (2 - x) + (1 - x) * (2 - 1) -
              (2 / 3 : ℝ) / (1 - 2 / 3) * (1 + 1) * x * (1 - x) =
              3 * (x - 1 / 2) ^ 2 + 1 / 4 := by ring
          linarith only [hqe, sq_nonneg (x - 1 / 2)]) hfail_uv.2
    refine hV_le.trans (c5c_c_ge_helper (cf := 1 / 4) hc0 hc2 (by norm_num) hp5_66 hp5.2 hs0 hs2
      (by
        rw [div_le_iff₀ (by positivity)]
        have hid : (1 / 4 : ℝ) * (1 + c) ^ 2 - c = (c - 1) ^ 2 / 4 := by ring
        linarith only [hid, sq_nonneg (c - 1)]) (by norm_num)
      (fun x hx0 hx2 => by
        have h := mul_le_mul_of_nonneg_left (show 1 + c ≤ 2 by linarith only [hc10])
          (show 0 ≤ (2 / 3 : ℝ) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) by positivity)
        have hbern := SixEdgeBern.c5c_hc00_p hx0 hx2
        linarith only [h, hbern]) (by norm_num) (Or.inr ⟨by norm_num, le_rfl⟩))

private lemma c5c_and_case3b {p0 p1' p2' p3' p4' p5 H T A S s_ab T3 w t : ℝ}
    (hp2' : p2' ∈ Set.Icc (0 : ℝ) 1) (hp4' : p4' ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1)
    (hT3_eq : T3 = A - S) (hA_pos : 0 < A) (hsab_pos : 0 < s_ab) (hS_eq' : S = p0 * s_ab)
    (hEq_s : s_ab = p1' * (1 - p3') + p3' * (1 - p1'))
    (hw_def : w = p1' * (1 - p3') / s_ab) (ht_eq : t = S / A)
    (ht1 : t ≤ 1) (hw_lo : 1 / 2 ≤ w) (hw72 : w < 72 / 100)
    (hPA_nn : 0 ≤ p1' * p3' * A ^ 2 / s_ab) (hK_31 : p1' * p3' * A ^ 2 / s_ab ≤ 31 / 100)
    (hTB : T3 < p0 * (p1' * (1 - p3')))
    (hHT_MN : H * T ≤ p5 * (1 - p5) * ((p1' * p3' * A ^ 2 / s_ab) * p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
      p5 ^ 2 * ((1 / 4) * p2' * (1 - p2') * p4' * (1 - p4')))
    (hPA_f : ∀ β_hi K : ℝ, β_hi ∈ Set.Ioc (0 : ℝ) (1 / 4) → 0 ≤ K →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x < β_hi * x ^ 2 → 1 ≤ 4 * K * x) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ K * (1 - x + β_hi * x ^ 2) ^ 2 - β_hi * x * (1 - x)) →
      (p1' * (1 - p3') / s_ab) * (1 - p1' * (1 - p3') / s_ab) ≤ β_hi →
      p1' * p3' * A ^ 2 / s_ab ≤ K) :
    H * T ≤ 188 / 10000 := by
  set a' := p1' * (1 - p3'); set b' := p3' * (1 - p1')
  set B' := p0 * a'; set C' := p0 * b'
  have hAS : A = T3 + B' + C' := by
    have hS1 : S = B' + C' := by rw [hS_eq', hEq_s]; unfold B' C' a' b'; ring
    linarith only [hT3_eq, hS1]
  have h1 : A < 2 * B' + C' := by linarith only [hAS, hTB]
  have hne : s_ab ≠ 0 := hsab_pos.ne'
  have h2 : 2 * B' + C' = (1 + w) * S := by
    have h1w : 1 + w = (2 * a' + b') / s_ab := by
      rw [hw_def]; rw [one_add_div hne, hEq_s]; ring
    rw [h1w, hS_eq']; unfold B' C'; field_simp [hne]
  have h1wp : 0 < 1 + w := by linarith only [hw_lo]
  have ht_lo : 1 / (1 + w) ≤ t := by
    rw [div_le_iff₀ h1wp, ht_eq, div_mul_eq_mul_div, le_div_iff₀ hA_pos]
    linarith only [h1, h2]
  by_cases hw65 : w ≤ 65 / 100
  · have ht65 : 100 / 165 ≤ t := by
      have : (100 / 165 : ℝ) ≤ 1 / (1 + w) := by
        rw [le_div_iff₀ (by linarith only [hw_lo])]; linarith only [hw65]
      linarith only [this, ht_lo]
    refine hHT_MN.trans (c5c_kill_pair hp2' hp4' hp5 (by norm_num) hw_lo hw65 (by norm_num)
      (by norm_num) ht65 ht1 (by norm_num) hPA_nn hK_31 ?_ ?_ ?_ ?_ ?_ ?_)
    · intro hz; simpa only [show (100 / 165 : ℝ) = 20 / 33 by norm_num,
          show (31 / 100 : ℝ) * (20 / 33) = 31 / 165 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        using SixEdgeBern.t3ba_w50_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (31 / 100 : ℝ) ^ 2 = 961 / 10000 by norm_num]
        using SixEdgeBern.t3ba_w50_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        using SixEdgeBern.t3ba_w50_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz; simpa only [show (100 / 165 : ℝ) = 20 / 33 by norm_num,
          show (31 / 100 : ℝ) * (20 / 33) = 31 / 165 by norm_num, show (65 / 100 : ℝ) = 13 / 20 by norm_num,
          show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num]
        using SixEdgeBern.t3ba_w65_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (65 / 100 : ℝ) = 13 / 20 by norm_num, show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num,
          show (31 / 100 : ℝ) ^ 2 = 961 / 10000 by norm_num]
        using SixEdgeBern.t3ba_w65_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (65 / 100 : ℝ) = 13 / 20 by norm_num, show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num]
        using SixEdgeBern.t3ba_w65_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
  · push Not at hw65
    have ht72 : 100 / 172 ≤ t := by
      have : (100 / 172 : ℝ) ≤ 1 / (1 + w) := by
        rw [le_div_iff₀ (by linarith only [hw_lo])]; linarith only [hw72]
      linarith only [this, ht_lo]
    have hβ65 : w * (1 - w) ≤ 2275 / 10000 := by
      have hid : (2275 / 10000 : ℝ) - w * (1 - w) = (w - 65 / 100) * (w - 35 / 100) := by ring
      have hm := mul_nonneg (show 0 ≤ w - 65 / 100 by linarith only [hw65]) (show 0 ≤ w - 35 / 100 by linarith only [hw65])
      linarith only [hid, hm]
    have hK_305 := hPA_f (2275 / 10000) (305 / 1000) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun x hx0 hx1 hlt => by
        by_contra! hbad
        have hx83 : x ≤ 83 / 100 := by linarith only [hbad]
        have hx2 : x ^ 2 ≤ (83 / 100) ^ 2 := pow_le_pow_left₀ hx0 hx83 2
        linarith only [hlt, hx83, hx2])
      (fun x hx0 hx1 => SixEdgeBern.c5c_f_65 hx0 hx1) (by rwa [← hw_def])
    refine hHT_MN.trans (c5c_kill_pair hp2' hp4' hp5 (by norm_num) hw65.le hw72.le (by norm_num)
      (by norm_num) ht72 ht1 (by norm_num) hPA_nn hK_305 ?_ ?_ ?_ ?_ ?_ ?_)
    · intro hz; simpa only [show (100 / 172 : ℝ) = 25 / 43 by norm_num, show (305 / 1000 : ℝ) = 61 / 200 by norm_num,
          show (61 / 200 : ℝ) * (25 / 43) = 61 / 344 by norm_num, show (65 / 100 : ℝ) = 13 / 20 by norm_num,
          show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num]
        using SixEdgeBern.t3bb_w65_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (65 / 100 : ℝ) = 13 / 20 by norm_num, show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num,
          show (305 / 1000 : ℝ) = 61 / 200 by norm_num, show (61 / 200 : ℝ) ^ 2 = 3721 / 40000 by norm_num]
        using SixEdgeBern.t3bb_w65_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (65 / 100 : ℝ) = 13 / 20 by norm_num, show (1 : ℝ) - 13 / 20 = 7 / 20 by norm_num,
          show (305 / 1000 : ℝ) = 61 / 200 by norm_num]
        using SixEdgeBern.t3bb_w65_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz; simpa only [show (100 / 172 : ℝ) = 25 / 43 by norm_num, show (305 / 1000 : ℝ) = 61 / 200 by norm_num,
          show (61 / 200 : ℝ) * (25 / 43) = 61 / 344 by norm_num, show (72 / 100 : ℝ) = 18 / 25 by norm_num,
          show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num]
        using SixEdgeBern.t3bb_w72_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (72 / 100 : ℝ) = 18 / 25 by norm_num, show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num,
          show (305 / 1000 : ℝ) = 61 / 200 by norm_num, show (61 / 200 : ℝ) ^ 2 = 3721 / 40000 by norm_num]
        using SixEdgeBern.t3bb_w72_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (72 / 100 : ℝ) = 18 / 25 by norm_num, show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num,
          show (305 / 1000 : ℝ) = 61 / 200 by norm_num]
        using SixEdgeBern.t3bb_w72_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])


private lemma c5c_and_sym_main {p0 p5 H T A S s_ab T3 c : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1)
    (hS_nn : 0 ≤ S) (hT3_nn : 0 ≤ T3) (hT3_pos : 0 < T3) (hA_pos : 0 < A)
    (hsab_pos : 0 < s_ab) (hc0 : 0 ≤ c)
    (hT3_eq : T3 = A - S) (hS_eq : S = c * T3) (hA_eq : A = (1 + c) * T3)
    (p1' p2' p3' p4' : ℝ)
    (hp1' : p1' ∈ Set.Icc (0 : ℝ) 1) (hp2' : p2' ∈ Set.Icc (0 : ℝ) 1)
    (hp3' : p3' ∈ Set.Icc (0 : ℝ) 1) (hp4' : p4' ∈ Set.Icc (0 : ℝ) 1)
    (h13 : p3' ≤ p1')
    (hEq_H : H = p0 * p1' * p2' * p3' * p4' * p5)
    (hEq_T : T = c5cAndT p0 p1' p2' p3' p4' p5)
    (hEq_A : A = 1 - p1' * p3')
    (hEq_s : s_ab = p1' * (1 - p3') + p3' * (1 - p1'))
    (hEq_T3 : T3 = triT p0 p1' p3')
    (hfail' : (1 - p5) * ((1 - p2') + (1 - p4') - (1 - p2') * (1 - p4')) * T3 <
      p2' * p4' * (p5 * (1 - p2') * (1 - p4') * A +
        (1 - p5) * (p0 * p1' * (1 - p3') * (1 - p2') + p0 * p3' * (1 - p1') * (1 - p4'))))
    (hPA_f : ∀ β_hi K : ℝ, β_hi ∈ Set.Ioc (0 : ℝ) (1 / 4) → 0 ≤ K →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x < β_hi * x ^ 2 → 1 ≤ 4 * K * x) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ K * (1 - x + β_hi * x ^ 2) ^ 2 - β_hi * x * (1 - x)) →
      (p1' * (1 - p3') / s_ab) * (1 - p1' * (1 - p3') / s_ab) ≤ β_hi →
      p1' * p3' * A ^ 2 / s_ab ≤ K) :
    H * T ≤ 188 / 10000 := by
  set a' := p1' * (1 - p3'); set b' := p3' * (1 - p1')
  set w := a' / s_ab
  set t := p0 * s_ab / A
  have hS_eq' : S = p0 * s_ab := by
    unfold triT at hEq_T3; rw [hEq_s]; linarith only [hT3_eq, hEq_A, hEq_T3]
  have ht_eq : t = S / A := by unfold t; rw [hS_eq']
  have ht0 : 0 ≤ t := by rw [ht_eq]; exact div_nonneg hS_nn hA_pos.le
  have ht1 : t ≤ 1 := by rw [ht_eq]; exact (div_le_one hA_pos).mpr (by linarith only [hT3_eq, hT3_nn])
  have hw_lo : 1 / 2 ≤ w := by
    unfold w; rw [div_le_div_iff₀ (by norm_num) hsab_pos]; rw [hEq_s]; unfold a' b'; linarith only [h13]
  have hw_hi : w ≤ 1 := by
    unfold w; rw [div_le_one hsab_pos]; rw [hEq_s]; unfold a' b'
    have : 0 ≤ p3' * (1 - p1') := mul_nonneg hp3'.1 (sub_nonneg.mpr hp1'.2); linarith only [this]
  have hHT_fac : H * T = (p1' * p3' * A ^ 2 / s_ab) *
      (p5 * (1 - p5) * (p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
        p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4') * t)) := by
    have hne : s_ab ≠ 0 := hsab_pos.ne'
    have hAne : A ≠ 0 := hA_pos.ne'
    have h1w : 1 - w = b' / s_ab := by
      unfold w; field_simp [hne]; unfold a' b' at hEq_s ⊢; linarith only [hEq_s]
    have htA : p0 * s_ab = t * A := by unfold t; field_simp [hAne]
    have hTrew : T = p5 * (1 - p2') * (1 - p4') * A + (1 - p5) * (A - p0 * (a' * p2' + b' * p4')) := by
      rw [hEq_T]; unfold c5cAndT a' b'; rw [hEq_A]; ring
    rw [hEq_H, hTrew, h1w]
    have hp0_eq : p0 = t * A / s_ab := by rw [eq_div_iff hne]; exact htA
    rw [hp0_eq]
    unfold w
    field_simp [hne]
    ring
  have hHT_MN : H * T ≤ p5 * (1 - p5) * ((p1' * p3' * A ^ 2 / s_ab) * p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
      p5 ^ 2 * ((1 / 4) * p2' * (1 - p2') * p4' * (1 - p4')) := by
    rw [hHT_fac]
    have h1 : (p1' * p3' * A ^ 2 / s_ab) * t ≤ 1 / 4 := by
      have hAne : A ≠ 0 := hA_pos.ne'
      have hne : s_ab ≠ 0 := hsab_pos.ne'
      have : (p1' * p3' * A ^ 2 / s_ab) * t = p0 * (p1' * p3' * A) := by unfold t; field_simp [hAne, hne]
      rw [this]
      have hPA : p1' * p3' * A ≤ 1 / 4 := by rw [hEq_A]; linarith only [sq_nonneg (p1' * p3' - 1 / 2)]
      have hPA0 : 0 ≤ p1' * p3' * A := mul_nonneg (mul_nonneg hp1'.1 hp3'.1) hA_pos.le
      have := mul_le_mul hp0.2 hPA hPA0 (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [this]
    have hnn : 0 ≤ p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4')) :=
      mul_nonneg (sq_nonneg p5)
        (mul_nonneg (mul_nonneg (mul_nonneg hp2'.1 (sub_nonneg.mpr hp2'.2)) hp4'.1) (sub_nonneg.mpr hp4'.2))
    have hstep : ((p1' * p3' * A ^ 2 / s_ab) * t) * (p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4'))) ≤
        (1 / 4) * (p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4'))) :=
      mul_le_mul_of_nonneg_right h1 hnn
    have hL : (p1' * p3' * A ^ 2 / s_ab) *
        (p5 * (1 - p5) * (p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
          p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4') * t)) =
        p5 * (1 - p5) * ((p1' * p3' * A ^ 2 / s_ab) * p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
          ((p1' * p3' * A ^ 2 / s_ab) * t) * (p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4'))) := by ring
    have hR : p5 * (1 - p5) * ((p1' * p3' * A ^ 2 / s_ab) * p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
        p5 ^ 2 * ((1 / 4) * p2' * (1 - p2') * p4' * (1 - p4')) =
        p5 * (1 - p5) * ((p1' * p3' * A ^ 2 / s_ab) * p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
          (1 / 4) * (p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4'))) := by ring
    rw [hL, hR]
    exact add_le_add le_rfl hstep
  have hPA_nn : 0 ≤ p1' * p3' * A ^ 2 / s_ab :=
    div_nonneg (mul_nonneg (mul_nonneg hp1'.1 hp3'.1) (sq_nonneg A)) hsab_pos.le
  -- Case 1: w ≥ 72/100 → killed immediately by `c5c_f_72` and `c5c_G_le_16`!
  by_cases hw72 : 72 / 100 ≤ w
  · have hβ : w * (1 - w) ≤ 2016 / 10000 := by
      have hid : (2016 / 10000 : ℝ) - w * (1 - w) = (w - 72 / 100) * (w - 28 / 100) := by ring
      have hm := mul_nonneg (show 0 ≤ w - 72 / 100 by linarith only [hw72]) (show 0 ≤ w - 28 / 100 by linarith only [hw72])
      linarith only [hid, hm]
    have hK := hPA_f (2016 / 10000) (2989 / 10000) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun x hx0 hx1 hlt => by
        by_contra! hbad
        have hx85 : x ≤ 85 / 100 := by linarith only [hbad]
        have hx2 : x ^ 2 ≤ (85 / 100) ^ 2 := pow_le_pow_left₀ hx0 hx85 2
        linarith only [hlt, hx85, hx2])
      (fun x hx0 hx1 => SixEdgeBern.c5c_f_72 hx0 hx1) hβ
    have hG := c5c_G_le_16 hp2' hp4' hp5 ⟨by linarith only [hw72], hw_hi⟩ ⟨ht0, ht1⟩
    have hG_nn : 0 ≤ p5 * (1 - p5) * (p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) +
        p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4') * t) := by
      have hz : w * p2' + (1 - w) * p4' ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hp2'.2 (show 0 ≤ w by linarith only [hw_lo])
        have h2 := mul_le_mul_of_nonneg_left hp4'.2 (show 0 ≤ 1 - w by linarith only [hw_hi])
        linarith only [h1, h2]
      have htz : 0 ≤ 1 - t * (w * p2' + (1 - w) * p4') := by
        have h1 := mul_le_mul ht1 hz (add_nonneg (mul_nonneg (by linarith only [hw_lo]) hp2'.1)
          (mul_nonneg (by linarith only [hw_hi]) hp4'.1)) (by norm_num : (0 : ℝ) ≤ 1)
        linarith only [h1]
      have ht1' : 0 ≤ p5 * (1 - p5) * (p2' * p4' * t * (1 - t * (w * p2' + (1 - w) * p4'))) :=
        mul_nonneg (mul_nonneg hp5.1 (sub_nonneg.mpr hp5.2))
          (mul_nonneg (mul_nonneg (mul_nonneg hp2'.1 hp4'.1) ht0) htz)
      have ht2' : 0 ≤ p5 ^ 2 * (p2' * (1 - p2') * p4' * (1 - p4') * t) :=
        mul_nonneg (sq_nonneg p5)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp2'.1 (sub_nonneg.mpr hp2'.2)) hp4'.1)
            (sub_nonneg.mpr hp4'.2)) ht0)
      linarith only [ht1', ht2']
    rw [hHT_fac]
    exact (mul_le_mul hK hG hG_nn (by norm_num)).trans (by norm_num)
  push Not at hw72
  have hK_31 : p1' * p3' * A ^ 2 / s_ab ≤ 31 / 100 :=
    hPA_f (1 / 4) (31 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun x hx0 hx1 hlt => by
        by_contra! hbad
        have hx82 : x ≤ 82 / 100 := by linarith only [hbad]
        have hx2 : x ^ 2 ≤ (82 / 100) ^ 2 := pow_le_pow_left₀ hx0 hx82 2
        linarith only [hlt, hx82, hx2])
      (fun x hx0 hx1 => SixEdgeBern.c5c_f_50 hx0 hx1)
      (by linarith [sq_nonneg (a' / s_ab - 1 / 2)])
  -- Case 2: c ≥ 2 (i.e. t ≥ 2/3) → killed immediately by `c2_w50` & `c2_w72`!
  by_cases hc2_ge : 2 ≤ c
  · have ht23 : 2 / 3 ≤ t := by
      rw [ht_eq, hS_eq, hA_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hT3_pos]
    refine hHT_MN.trans (c5c_kill_pair hp2' hp4' hp5 (by norm_num) hw_lo hw72.le (by norm_num)
      (by norm_num) ht23 ht1 (by norm_num) hPA_nn hK_31 ?_ ?_ ?_ ?_ ?_ ?_)
    · intro hz; simpa only [show (31 / 100 : ℝ) * (2 / 3) = 31 / 150 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        using SixEdgeBern.c2_w50_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (31 / 100 : ℝ) ^ 2 = 961 / 10000 by norm_num]
        using SixEdgeBern.c2_w50_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        using SixEdgeBern.c2_w50_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz; simpa only [show (31 / 100 : ℝ) * (2 / 3) = 31 / 150 by norm_num, show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num,
          show (72 / 100 : ℝ) = 18 / 25 by norm_num, show (1 : ℝ) - 72 / 100 = 7 / 25 by norm_num]
        using SixEdgeBern.c2_w72_S1 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
    · intro hz1 hz2; simpa only [show (72 / 100 : ℝ) = 18 / 25 by norm_num, show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num,
          show (1 : ℝ) - 72 / 100 = 7 / 25 by norm_num, show (31 / 100 : ℝ) ^ 2 = 961 / 10000 by norm_num]
        using SixEdgeBern.c2_w72_S2 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz1]) (by linarith only [hz2])
    · intro hz; simpa only [show (72 / 100 : ℝ) = 18 / 25 by norm_num, show (1 : ℝ) - 18 / 25 = 7 / 25 by norm_num,
          show (1 : ℝ) - 72 / 100 = 7 / 25 by norm_num]
        using SixEdgeBern.c2_w72_S3 hp2'.1 hp2'.2 hp4'.1 hp4'.2 (by linarith only [hz])
  push Not at hc2_ge
  have hc2 : c ≤ 2 := hc2_ge.le
  -- Case 3: T3 < p0 * a' (remember b' ≤ a'!) → killed by `t3ba` / `t3bb`!
  set B' := p0 * a'; set C' := p0 * b'
  have hB'_nn : 0 ≤ B' := mul_nonneg hp0.1 (mul_nonneg hp1'.1 (sub_nonneg.mpr hp3'.2))
  have hC'_nn : 0 ≤ C' := mul_nonneg hp0.1 (mul_nonneg hp3'.1 (sub_nonneg.mpr hp1'.2))
  have hCB : C' ≤ B' := by
    have : b' ≤ a' := by unfold a' b'; linarith
    exact mul_le_mul_of_nonneg_left this hp0.1
  by_cases hTB : B' ≤ T3
  · exact c5c_and_case3a hp0 hp1' hp2' hp3' hp4' hp5 hT3_pos hsab_pos hc0 hc2 hS_eq hA_eq hS_eq'
      hEq_H hEq_T hEq_A hEq_s hEq_T3 hK_31 hCB hTB hfail'
  · exact c5c_and_case3b hp2' hp4' hp5 hT3_eq hA_pos hsab_pos hS_eq' hEq_s rfl ht_eq ht1 hw_lo hw72
      hPA_nn hK_31 (lt_of_not_ge hTB) hHT_MN hPA_f

/-- `C₅ + chord` all-AND global bound! -/
theorem c5c_and_bound {p0 p1 p2 p3 p4 p5 : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) (hp4 : p4 ∈ Set.Icc (0 : ℝ) 1) (hp5 : p5 ∈ Set.Icc (0 : ℝ) 1) :
    let H := p0 * p1 * p2 * p3 * p4 * p5
    let T := c5cAndT p0 p1 p2 p3 p4 p5
    H * T ≤ 188 / 10000 ∨
    (H ≤ p5 * (p0 * p1 * p3) ∧ H * T ≤ (p5 * (p0 * p1 * p3)) * ((1 - p5) * triT p0 p1 p3)) := by
  intro H T
  set A := 1 - p1 * p3
  set B := p0 * p1 * (1 - p3)
  set C := p0 * p3 * (1 - p1)
  set S := B + C
  set T3 := triT p0 p1 p3
  have hT3_eq : T3 = A - S := by unfold T3 triT A S B C; ring
  have hT3_nn : 0 ≤ T3 := triT_nonneg hp0 hp1 hp3
  have hA_nn : 0 ≤ A := by unfold A; nlinarith [hp1.1, hp1.2, hp3.1, hp3.2]
  have hB_nn : 0 ≤ B := by have := hp0.1; have := hp1.1; have := sub_nonneg.mpr hp3.2; positivity
  have hC_nn : 0 ≤ C := by have := hp0.1; have := hp3.1; have := sub_nonneg.mpr hp1.2; positivity
  have hS_nn : 0 ≤ S := add_nonneg hB_nn hC_nn
  set d2 := 1 - p2; set d4 := 1 - p4
  have hd2 : d2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp2.2, sub_le_self _ hp2.1⟩
  have hd4 : d4 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp4.2, sub_le_self _ hp4.1⟩
  have hT_eq : T = p5 * d2 * d4 * A + (1 - p5) * (T3 + B * d2 + C * d4) := by
    unfold T c5cAndT d2 d4; rw [hT3_eq]; unfold S B C A; ring
  have hH_le : H ≤ p5 * (p0 * p1 * p3) := by
    show p0 * p1 * p2 * p3 * p4 * p5 ≤ _
    have h24 : p2 * p4 ≤ 1 := by nlinarith [hp2.1, hp2.2, hp4.1, hp4.2]
    have hnn : 0 ≤ p5 * (p0 * p1 * p3) := by have := hp0.1; have := hp1.1; have := hp3.1; have := hp5.1; positivity
    calc p0 * p1 * p2 * p3 * p4 * p5 = (p2 * p4) * (p5 * (p0 * p1 * p3)) := by ring
      _ ≤ 1 * (p5 * (p0 * p1 * p3)) := mul_le_mul_of_nonneg_right h24 hnn
      _ = p5 * (p0 * p1 * p3) := one_mul _
  by_cases hdom : p2 * p4 * T ≤ (1 - p5) * T3
  · right
    refine ⟨hH_le, ?_⟩
    have : H * T = (p5 * (p0 * p1 * p3)) * (p2 * p4 * T) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hdom
      (by have := hp0.1; have := hp1.1; have := hp3.1; have := hp5.1; positivity)
  left
  push Not at hdom
  have hfail : (1 - p5) * (d2 + d4 - d2 * d4) * T3 <
      p2 * p4 * (p5 * d2 * d4 * A + (1 - p5) * (B * d2 + C * d4)) := by
    rw [hT_eq] at hdom
    have hp24 : p2 * p4 = 1 - (d2 + d4 - d2 * d4) := by unfold d2 d4; ring
    linarith
  by_cases hT3_pos : 0 < T3
  swap
  · push Not at hT3_pos
    have h0 : T3 = 0 := le_antisymm hT3_pos hT3_nn
    have hp013 : (p1 = 1 ∧ p3 = 1) ∨ (p0 = 1 ∧ (p1 = 1 ∨ p3 = 1)) := by
      have hsum := triT_eq_sum p0 p1 p3
      change triT p0 p1 p3 = 0 at h0
      rw [hsum] at h0
      have a0 := hp0.1; have a1 := hp1.1; have a2 := hp3.1
      have b0 : 0 ≤ 1 - p0 := sub_nonneg.mpr hp0.2
      have b1 : 0 ≤ 1 - p1 := sub_nonneg.mpr hp1.2
      have b2 : 0 ≤ 1 - p3 := sub_nonneg.mpr hp3.2
      have z1n : 0 ≤ (1 - p0) * (1 - p1) * (1 - p3) := by positivity
      have z2n : 0 ≤ p0 * (1 - p1) * (1 - p3) := by positivity
      have z3n : 0 ≤ p1 * (1 - p0) * (1 - p3) := by positivity
      have z4n : 0 ≤ p3 * (1 - p0) * (1 - p1) := by positivity
      have z1 : (1 - p0) * (1 - p1) * (1 - p3) = 0 := by linarith only [h0, z1n, z2n, z3n, z4n]
      have z2 : p0 * (1 - p1) * (1 - p3) = 0 := by linarith only [h0, z1n, z2n, z3n, z4n]
      have z3 : p1 * (1 - p0) * (1 - p3) = 0 := by linarith only [h0, z1n, z2n, z3n, z4n]
      have z4 : p3 * (1 - p0) * (1 - p1) = 0 := by linarith only [h0, z1n, z2n, z3n, z4n]
      have z12 : (1 - p1) * (1 - p3) = 0 := by linarith only [z1, z2]
      rcases mul_eq_zero.mp z12 with h1e | h3e
      · have hp11 : p1 = 1 := by linarith only [h1e]
        have : (1 - p0) * (1 - p3) = 0 := by rw [hp11, one_mul] at z3; exact z3
        rcases mul_eq_zero.mp this with h0e | h3e
        · exact .inr ⟨by linarith only [h0e], .inl hp11⟩
        · exact .inl ⟨hp11, by linarith only [h3e]⟩
      · have hp31 : p3 = 1 := by linarith only [h3e]
        have : (1 - p0) * (1 - p1) = 0 := by rw [hp31, one_mul] at z4; exact z4
        rcases mul_eq_zero.mp this with h0e | h1e
        · exact .inr ⟨by linarith only [h0e], .inr hp31⟩
        · exact .inl ⟨by linarith only [h1e], hp31⟩
    rcases hp013 with ⟨hp11, hp31⟩ | ⟨hp01, hp11 | hp31⟩
    · have : T = 0 := by rw [hT_eq, h0]; unfold A B C; rw [hp11, hp31]; ring
      rw [this, mul_zero]; norm_num
    · have hHeq : H = p2 * p4 * p5 * p3 := by unfold H; rw [hp01, hp11]; ring
      have hTeq : T = p5 * d2 * d4 * (1 - p3) + (1 - p5) * ((1 - p3) * d2) := by
        rw [hT_eq, h0]; unfold A B C; rw [hp01, hp11]; ring
      rw [hHeq, hTeq]
      have : (p2 * p4 * p5 * p3) * (p5 * d2 * d4 * (1 - p3) + (1 - p5) * ((1 - p3) * d2)) =
          (p2 * d2) * (p3 * (1 - p3)) * (p5 * p4 * (1 - p5 * p4)) := by unfold d4; ring
      rw [this]
      have h1 : p2 * d2 ≤ 1 / 4 := by unfold d2; linarith only [sq_nonneg (p2 - 1 / 2)]
      have h2 : p3 * (1 - p3) ≤ 1 / 4 := by linarith only [sq_nonneg (p3 - 1 / 2)]
      have h3 : p5 * p4 * (1 - p5 * p4) ≤ 1 / 4 := by linarith only [sq_nonneg (p5 * p4 - 1 / 2)]
      have h12 := mul_le_mul h1 h2 (mul_nonneg hp3.1 (sub_nonneg.mpr hp3.2)) (by norm_num)
      have h123 := mul_le_mul h12 h3 (mul_nonneg (mul_nonneg hp5.1 hp4.1) (by
        have := mul_le_mul hp5.2 hp4.2 hp4.1 (by norm_num : (0 : ℝ) ≤ 1); linarith only [this])) (by norm_num)
      linarith only [h123]
    · have hHeq : H = p2 * p4 * p5 * p1 := by unfold H; rw [hp01, hp31]; ring
      have hTeq : T = p5 * d2 * d4 * (1 - p1) + (1 - p5) * ((1 - p1) * d4) := by
        rw [hT_eq, h0]; unfold A B C; rw [hp01, hp31]; ring
      rw [hHeq, hTeq]
      have : (p2 * p4 * p5 * p1) * (p5 * d2 * d4 * (1 - p1) + (1 - p5) * ((1 - p1) * d4)) =
          (p4 * d4) * (p1 * (1 - p1)) * (p5 * p2 * (1 - p5 * p2)) := by unfold d2; ring
      rw [this]
      have h1 : p4 * d4 ≤ 1 / 4 := by unfold d4; linarith only [sq_nonneg (p4 - 1 / 2)]
      have h2 : p1 * (1 - p1) ≤ 1 / 4 := by linarith only [sq_nonneg (p1 - 1 / 2)]
      have h3 : p5 * p2 * (1 - p5 * p2) ≤ 1 / 4 := by linarith only [sq_nonneg (p5 * p2 - 1 / 2)]
      have h12 := mul_le_mul h1 h2 (mul_nonneg hp1.1 (sub_nonneg.mpr hp1.2)) (by norm_num)
      have h123 := mul_le_mul h12 h3 (mul_nonneg (mul_nonneg hp5.1 hp2.1) (by
        have := mul_le_mul hp5.2 hp2.2 hp2.1 (by norm_num : (0 : ℝ) ≤ 1); linarith only [this])) (by norm_num)
      linarith only [h123]
  have hA_pos : 0 < A := by linarith only [hT3_eq, hT3_pos, hS_nn]
  by_cases hp130 : p1 * p3 = 0
  · have : H = 0 := by
      show p0 * p1 * p2 * p3 * p4 * p5 = 0
      rw [show p0 * p1 * p2 * p3 * p4 * p5 = (p1 * p3) * (p0 * p2 * p4 * p5) by ring, hp130, zero_mul]
    rw [this, zero_mul]; norm_num
  have hp1_pos : 0 < p1 := hp1.1.lt_of_ne' fun h => hp130 (by simp [h])
  have hp3_pos : 0 < p3 := hp3.1.lt_of_ne' fun h => hp130 (by simp [h])
  set P := p1 * p3
  set a := p1 * (1 - p3)
  set b := p3 * (1 - p1)
  set s_ab := a + b
  have ha_nn : 0 ≤ a := mul_nonneg hp1.1 (sub_nonneg.mpr hp3.2)
  have hb_nn : 0 ≤ b := mul_nonneg hp3.1 (sub_nonneg.mpr hp1.2)
  have hsab_nn : 0 ≤ s_ab := add_nonneg ha_nn hb_nn
  by_cases hsab0 : s_ab = 0
  · have : a = 0 ∧ b = 0 := ⟨by linarith only [hsab0, ha_nn, hb_nn], by linarith only [hsab0, ha_nn, hb_nn]⟩
    have hp11 : p1 = 1 := by
      rcases mul_eq_zero.mp this.2 with h | h
      · exact absurd h hp3_pos.ne'
      · linarith only [h]
    have hp31 : p3 = 1 := by
      rcases mul_eq_zero.mp this.1 with h | h
      · exact absurd h hp1_pos.ne'
      · linarith only [h]
    have : A = 0 := by unfold A; simp [hp11, hp31]
    linarith only [hA_pos, this]
  have hsab_pos : 0 < s_ab := hsab_nn.lt_of_ne' hsab0
  -- Exact `(u, w, β)` factorization of `P * A^2 / s_ab`!
  set u := s_ab / A
  have hu0 : 0 ≤ u := div_nonneg hsab_nn hA_pos.le
  have hu_pos : 0 < u := div_pos hsab_pos hA_pos
  have hu1 : u ≤ 1 := (div_le_one hA_pos).mpr (by
    unfold s_ab a b A; have := sub_nonneg.mpr hp1.2; have := sub_nonneg.mpr hp3.2; nlinarith)
  have hPA_le_of (β_hi K : ℝ) (hβhi : β_hi ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hK : 0 ≤ K)
      (h4K : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x < β_hi * x ^ 2 → 1 ≤ 4 * K * x)
      (hbern : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ K * (1 - x + β_hi * x ^ 2) ^ 2 - β_hi * x * (1 - x))
      (hβ_le : (a / s_ab) * (1 - a / s_ab) ≤ β_hi) :
      P * A ^ 2 / s_ab ≤ K := by
    by_cases hab0 : a = 0 ∨ b = 0
    · have hK25 : 1 / 4 ≤ K := by
        have := h4K 1 (by norm_num) (by norm_num) (by simp [hβhi.1])
        linarith only [this]
      rcases hab0 with ha0 | hb0
      · have hp31 : p3 = 1 := by
          rcases mul_eq_zero.mp ha0 with h | h
          · exact absurd h hp1_pos.ne'
          · linarith only [h]
        have : P * A ^ 2 / s_ab = p1 * (1 - p1) := by
          have h1p1 : 1 - p1 ≠ 0 := by
            intro h; have hp11 : p1 = 1 := by linarith only [h]
            have : A = 0 := by unfold A; simp [hp11, hp31]
            linarith only [hA_pos, this]
          unfold P A s_ab a b; rw [hp31]; simp only [sub_self, mul_zero, zero_add, mul_one, one_mul]
          field_simp [h1p1]
        have hq : p1 * (1 - p1) ≤ 1 / 4 := by
          have : (1 / 4 : ℝ) - p1 * (1 - p1) = (p1 - 1 / 2) ^ 2 := by ring
          linarith only [this, sq_nonneg (p1 - 1 / 2)]
        rw [this]; linarith only [hq, hK25]
      · have hp11 : p1 = 1 := by
          rcases mul_eq_zero.mp hb0 with h | h
          · exact absurd h hp3_pos.ne'
          · linarith only [h]
        have : P * A ^ 2 / s_ab = p3 * (1 - p3) := by
          have h1p3 : 1 - p3 ≠ 0 := by
            intro h; have hp31 : p3 = 1 := by linarith only [h]
            have : A = 0 := by unfold A; simp [hp11, hp31]
            linarith only [hA_pos, this]
          unfold P A s_ab a b; rw [hp11]; simp only [sub_self, mul_zero, add_zero, one_mul]
          field_simp [h1p3]
        have hq : p3 * (1 - p3) ≤ 1 / 4 := by
          have : (1 / 4 : ℝ) - p3 * (1 - p3) = (p3 - 1 / 2) ^ 2 := by ring
          linarith only [this, sq_nonneg (p3 - 1 / 2)]
        rw [this]; linarith only [hq, hK25]
    push Not at hab0
    have hβ_pos : 0 < (a / s_ab) * (1 - a / s_ab) := by
      have h1w : 1 - a / s_ab = b / s_ab := by
        have hne : s_ab ≠ 0 := hsab_pos.ne'; field_simp [hne]; unfold s_ab; ring
      rw [h1w]; have ha_p : 0 < a := ha_nn.lt_of_ne' hab0.1; have hb_p : 0 < b := hb_nn.lt_of_ne' hab0.2
      positivity
    have hd_pos : 0 < 1 - u + (a / s_ab) * (1 - a / s_ab) * u ^ 2 := by
      have : 0 ≤ 1 - u := by linarith only [hu1]
      positivity
    have h_eq : P * A ^ 2 / s_ab =
        (a / s_ab) * (1 - a / s_ab) * u * (1 - u) / (1 - u + (a / s_ab) * (1 - a / s_ab) * u ^ 2) ^ 2 := by
      have hne : s_ab ≠ 0 := hsab_pos.ne'
      have hAne : A ≠ 0 := hA_pos.ne'
      have h1w : 1 - a / s_ab = b / s_ab := by field_simp [hne]; unfold s_ab; ring
      have hβ_eq : (a / s_ab) * (1 - a / s_ab) = a * b / s_ab ^ 2 := by rw [h1w]; ring
      have hPab : P * (1 - u) = (a / s_ab) * (1 - a / s_ab) * u ^ 2 * A := by
        have h1 : P * (A - s_ab) = a * b := by unfold P A s_ab a b; ring
        have h1u : 1 - u = (A - s_ab) / A := by unfold u; field_simp [hAne]
        rw [hβ_eq, h1u]; unfold u; field_simp [hne, hAne]; linarith only [h1]
      have hd_eq : A * (1 - u + (a / s_ab) * (1 - a / s_ab) * u ^ 2) = 1 - u := by
        have : A = 1 - P := rfl; linarith only [hPab, this]
      have h1 : P = (a / s_ab) * (1 - a / s_ab) * u ^ 2 / (1 - u + (a / s_ab) * (1 - a / s_ab) * u ^ 2) := by
        rw [eq_div_iff hd_pos.ne']; linarith only [hPab, hd_eq]
      have h2 : A = (1 - u) / (1 - u + (a / s_ab) * (1 - a / s_ab) * u ^ 2) := by
        rw [eq_div_iff hd_pos.ne']; exact hd_eq
      have : P * A ^ 2 / s_ab = P * A / u := by unfold u; field_simp [hne, hAne]
      rw [this, h1, h2]; field_simp [hd_pos.ne', hu_pos.ne']
    rw [h_eq, div_le_iff₀ (by positivity)]
    exact c5c_f_mono hu0 hu1 hβ_pos.le hβ_le hK (h4K u hu0 hu1) (by linarith [hbern u hu0 hu1])
  have hPA_31 : P * A ^ 2 / s_ab ≤ 31 / 100 :=
    hPA_le_of (1 / 4) (31 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun x hx0 hx1 hlt => by
        by_contra! hbad
        have hx82 : x ≤ 82 / 100 := by linarith only [hbad]
        have hx2 : x ^ 2 ≤ (82 / 100) ^ 2 := pow_le_pow_left₀ hx0 hx82 2
        linarith only [hlt, hx82, hx2])
      (fun x hx0 hx1 => SixEdgeBern.c5c_f_50 hx0 hx1)
      (by linarith [sq_nonneg (a / s_ab - 1 / 2)])
  set c := S / T3
  have hc0 : 0 ≤ c := div_nonneg hS_nn hT3_pos.le
  have hS_eq : S = c * T3 := by unfold c; field_simp
  have hA_eq : A = (1 + c) * T3 := by linarith [hT3_eq, hS_eq]
  -- Symmetry helper: WLOG p3 ≤ p1 (so w = a/s_ab ≥ 1/2)!
  have hsym_main := c5c_and_sym_main (H := H) (T := T) hp0 hp5 hS_nn hT3_nn hT3_pos hA_pos hsab_pos hc0 hT3_eq hS_eq hA_eq
  by_cases h13 : p3 ≤ p1
  · exact hsym_main p1 p2 p3 p4 hp1 hp2 hp3 hp4 h13 rfl rfl rfl rfl rfl
      (by rw [show d2 = 1 - p2 from rfl, show d4 = 1 - p4 from rfl] at hfail; exact hfail) hPA_le_of
  · push Not at h13
    exact hsym_main p3 p4 p1 p2 hp3 hp4 hp1 hp2 h13.le
      (by unfold H; ring)
      (by unfold T c5cAndT; ring)
      (by unfold A; ring)
      (by unfold s_ab a b; ring)
      (by unfold T3 triT; ring)
      (by
        change (1 - p5) * (1 - p2 + (1 - p4) - (1 - p2) * (1 - p4)) * T3 <
          p2 * p4 * (p5 * (1 - p2) * (1 - p4) * A +
            (1 - p5) * (p0 * p1 * (1 - p3) * (1 - p2) + p0 * p3 * (1 - p1) * (1 - p4))) at hfail
        convert hfail using 1 <;> ring)
      (fun β_hi K hβhi hK h4K hbern hβ => by
        have hne : s_ab ≠ 0 := hsab_pos.ne'
        have h1b : 1 - p3 * (1 - p1) / s_ab = a / s_ab := by
          rw [sub_eq_iff_eq_add, ← add_div, show a + p3 * (1 - p1) = s_ab by unfold s_ab a b; ring, div_self hne]
        have h1a : 1 - a / s_ab = b / s_ab := by
          rw [sub_eq_iff_eq_add, ← add_div, show b + a = s_ab by unfold s_ab a b; ring, div_self hne]
        have hrew_β : (p3 * (1 - p1) / s_ab) * (1 - p3 * (1 - p1) / s_ab) = (a / s_ab) * (1 - a / s_ab) := by
          rw [h1b, h1a]; unfold b; ring
        rw [hrew_β] at hβ
        rw [show p3 * p1 * A ^ 2 / s_ab = P * A ^ 2 / s_ab by unfold P; ring]
        exact hPA_le_of β_hi K hβhi hK h4K hbern hβ)

/-! ## Case 3: `Bowtie` with all-AND -/

/-- Exact Titu/Cauchy-Schwarz elimination of `a` and `b` for symmetric Bowtie all-AND. -/
private lemma bowtie_titu {u v a b mK mL : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (_ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hK_nn : 0 ≤ mK) (hL_nn : 0 ≤ mL)
    (hK : u ^ 2 * v ^ 2 * (1 - u ^ 2 * v ^ 2) ^ 2 ≤
      4 * (2 * u * (1 - u) + u ^ 2 * (1 - v ^ 2)) * mK)
    (hL : u * v ^ 2 * (1 - v) ^ 2 ≤ 4 * (2 - u) * mL)
    (hfin : b * (1 - b) * mK + b ^ 2 * mL ≤ 188 / 10000) :
    u ^ 2 * v ^ 2 * a * b * ((1 - a) * (1 - b) * (1 - u ^ 2 * v ^ 2) +
      a * (1 - b) * (1 - u) ^ 2 + (1 - a) * b * (1 - v) ^ 2 +
      a * b * (1 - u) ^ 2 * (1 - v) ^ 2) ≤ 188 / 10000 := by
  set X1 := 1 - u ^ 2 * v ^ 2
  set X2 := 2 * u * (1 - u) + u ^ 2 * (1 - v ^ 2)
  set Y1 := (1 - v) ^ 2
  set Y2 := (1 - v) ^ 2 * u * (2 - u)
  have hX2_nn : 0 ≤ X2 := by
    have := hu.1; have := sub_nonneg.mpr hu.2; have : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    positivity
  have hY2_nn : 0 ≤ Y2 :=
    mul_nonneg (mul_nonneg (sq_nonneg (1 - v)) hu.1) (by linarith only [hu.2])
  set C1 := (1 - b) * X1 + b * Y1
  set C2 := (1 - b) * X2 + b * Y2
  have hT_eq : (1 - a) * (1 - b) * (1 - u ^ 2 * v ^ 2) +
      a * (1 - b) * (1 - u) ^ 2 + (1 - a) * b * (1 - v) ^ 2 +
      a * b * (1 - u) ^ 2 * (1 - v) ^ 2 = C1 - C2 * a := by
    unfold C1 C2 X1 X2 Y1 Y2; ring
  rw [hT_eq]
  have hstep1 : u ^ 2 * v ^ 2 * a * b * (C1 - C2 * a) =
      b * (1 - b) * (u ^ 2 * v ^ 2 * (X1 * a - X2 * a ^ 2)) +
      b ^ 2 * (u ^ 2 * v ^ 2 * (Y1 * a - Y2 * a ^ 2)) := by
    unfold C1 C2; ring
  rw [hstep1]
  have hterm1 : u ^ 2 * v ^ 2 * (X1 * a - X2 * a ^ 2) ≤ mK := by
    by_cases hX20 : X2 = 0
    · have : u = 0 ∨ (u = 1 ∧ v = 1) := by
        have h1 : 2 * u * (1 - u) = 0 := by
          unfold X2 at hX20
          have := hu.1; have := sub_nonneg.mpr hu.2; have : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
          nlinarith
        have h2 : u ^ 2 * (1 - v ^ 2) = 0 := by unfold X2 at hX20; linarith
        rcases mul_eq_zero.mp h1 with h2u | hu1
        · left; linarith
        · have hu1' : u = 1 := by linarith
          have : 1 - v ^ 2 = 0 := by rw [hu1'] at h2; linarith
          exact .inr ⟨hu1', by nlinarith [hv.1, hv.2]⟩
      rcases this with rfl | ⟨rfl, rfl⟩
      · simpa using hK_nn
      · simpa [X1, X2] using hK_nn
    · have hX2p : 0 < X2 := hX2_nn.lt_of_ne' hX20
      have hq := quad_max_le (A := X1) (B := X2) (x := a) hX2p.le
      have h1 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ u ^ 2 * v ^ 2)
      have h2 : 4 * X2 * (u ^ 2 * v ^ 2 * (X1 * a - X2 * a ^ 2)) ≤ 4 * X2 * mK := by
        calc 4 * X2 * (u ^ 2 * v ^ 2 * (X1 * a - X2 * a ^ 2))
            = u ^ 2 * v ^ 2 * (4 * X2 * (X1 * a - X2 * a ^ 2)) := by ring
          _ ≤ u ^ 2 * v ^ 2 * X1 ^ 2 := h1
          _ ≤ 4 * X2 * mK := hK
      exact le_of_mul_le_mul_left h2 (by positivity)
  have hterm2 : u ^ 2 * v ^ 2 * (Y1 * a - Y2 * a ^ 2) ≤ mL := by
    by_cases hY20 : Y2 = 0
    · have : v = 1 ∨ u = 0 := by
        unfold Y2 at hY20
        rcases mul_eq_zero.mp hY20 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h11 | h12
          · exact .inl (by have := sq_eq_zero_iff.mp h11; linarith)
          · exact .inr h12
        · linarith [hu.2]
      rcases this with rfl | rfl <;> simpa [Y1, Y2] using hL_nn
    · have hY2p : 0 < Y2 := hY2_nn.lt_of_ne' hY20
      have hq := quad_max_le (A := Y1) (B := Y2) (x := a) hY2p.le
      have h1 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ u ^ 2 * v ^ 2)
      have h2 : 4 * Y2 * (u ^ 2 * v ^ 2 * (Y1 * a - Y2 * a ^ 2)) ≤ 4 * Y2 * mL := by
        calc 4 * Y2 * (u ^ 2 * v ^ 2 * (Y1 * a - Y2 * a ^ 2))
            = u ^ 2 * v ^ 2 * (4 * Y2 * (Y1 * a - Y2 * a ^ 2)) := by ring
          _ ≤ u ^ 2 * v ^ 2 * Y1 ^ 2 := h1
          _ = (1 - v) ^ 2 * u * (u * v ^ 2 * (1 - v) ^ 2) := by unfold Y1; ring
          _ ≤ (1 - v) ^ 2 * u * (4 * (2 - u) * mL) :=
              mul_le_mul_of_nonneg_left hL (by have := hu.1; positivity)
          _ = 4 * Y2 * mL := by unfold Y2; ring
      exact le_of_mul_le_mul_left h2 (by positivity)
  have ht1 := mul_le_mul_of_nonneg_left hterm1 (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))
  have ht2 := mul_le_mul_of_nonneg_left hterm2 (sq_nonneg b)
  linarith

private lemma lift_bow_K {u v mK : ℝ} (hu0 : 0 ≤ u)
    (h : 0 ≤ 4 * (2 * (1 - u) + u * (1 - v ^ 2)) * mK - u * v ^ 2 * (1 - u ^ 2 * v ^ 2) ^ 2) :
    u ^ 2 * v ^ 2 * (1 - u ^ 2 * v ^ 2) ^ 2 ≤ 4 * (2 * u * (1 - u) + u ^ 2 * (1 - v ^ 2)) * mK := by
  have := mul_nonneg hu0 h; linarith

private lemma bowtie_and_case5 {u' v' a' b' : ℝ}
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb' : b' ∈ Set.Icc (0 : ℝ) 1)
    (hv90 : 90 / 100 < v') (hb_hi : b' ≤ 65 / 100)
    (hu_lo : 56 / 100 ≤ u') (hu_hi : u' ≤ 72 / 100)
    (hdom : (1 - b') * triT u' u' a' < v' ^ 2 *
      ((1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
        (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2)) :
    u' ^ 2 * v' ^ 2 * a' * b' *
      ((1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
        (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2) ≤ 188 / 10000 := by
  have hT'_eq : (1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
      (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2 =
      (1 - b') * (triT u' u' a' + (1 - a') * u' ^ 2 * (1 - v' ^ 2)) +
      b' * (1 - v') ^ 2 * (1 - a' * u' * (2 - u')) := by unfold triT; ring
  set T' := (1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
      (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2
  by_cases ha_lo : a' ≤ 48 / 100
  · rw [hT'_eq]
    have hT3_eq : triT u' u' a' = (1 - u' ^ 2) - 2 * a' * u' * (1 - u') := by unfold triT; ring
    have hT3_bd : u' ^ 2 * a' * triT u' u' a' ≤ 74 / 1000 := by
      rw [hT3_eq]
      have hder : 0 ≤ (1 - u' ^ 2) - 2 * (a' + 48 / 100) * u' * (1 - u') := by
        have hup : u' * (1 - u') ≤ 1 / 4 := by
          have : (1 / 4 : ℝ) - u' * (1 - u') = (u' - 1 / 2) ^ 2 := by ring
          linarith only [this, sq_nonneg (u' - 1 / 2)]
        have hu1n : 0 ≤ u' * (1 - u') := mul_nonneg hu'.1 (sub_nonneg.mpr hu'.2)
        have ha1 : 2 * (a' + 48 / 100) ≤ 192 / 100 := by linarith only [ha_lo]
        have hm1 : 2 * (a' + 48 / 100) * (u' * (1 - u')) ≤ (192 / 100) * (1 / 4) :=
          mul_le_mul ha1 hup hu1n (by norm_num)
        have hu2' : u' ^ 2 ≤ (72 / 100) ^ 2 := pow_le_pow_left₀ hu'.1 hu_hi 2
        linarith only [hm1, hu2']
      have h1 : a' * (1 - u' ^ 2 - 2 * a' * u' * (1 - u')) ≤
          (48 / 100) * (1 - u' ^ 2 - 2 * (48 / 100) * u' * (1 - u')) := by
        have hm := mul_nonneg (show 0 ≤ 48 / 100 - a' by linarith only [ha_lo]) hder
        linarith only [hm]
      have hpu : u' ^ 2 * ((48 / 100) * (1 - u' ^ 2 - 2 * (48 / 100) * u' * (1 - u'))) ≤ 74 / 1000 := by
        have heq : (48 / 100 : ℝ) * (1 - u' ^ 2 - 2 * (48 / 100) * u' * (1 - u')) =
            (48 / 100) * (1 - (96 / 100) * u' - (4 / 100) * u' ^ 2) := by ring
        rw [heq]
        have hcube : u' ^ 2 * (1 - (96 / 100) * u' - (4 / 100) * u' ^ 2) ≤ 74 / 480 := by
          exact sub_nonneg.mp (SixEdgeBern.bow_5a_cube (by linarith only [hu_lo]) (by linarith only [hu_hi]))
        linarith only [hcube]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg u')
      linarith only [hm, hpu]
    have hsum_v : v' ^ 2 * ((1 / 4) * (74 / 1000) + (1 / 4) * (1 / 4) * (72 / 100) ^ 4 * (1 - v' ^ 2) +
        (65 / 100) ^ 2 * (72 / 100) ^ 2 * (48 / 100) * (1 - v') ^ 2) ≤ 188 / 10000 := by
      set s := 1 - v'
      have hs0 : 0 ≤ s := sub_nonneg.mpr hv'.2
      have hs1 : s ≤ 1 / 10 := by linarith only [hv90]
      have h1v2_eq : 1 - v' ^ 2 = 2 * s - s ^ 2 := by unfold s; ring
      have h1v2_nn : 0 ≤ 1 - v' ^ 2 := by linarith only [pow_le_pow_left₀ hv'.1 hv'.2 2]
      have ha_c := mul_le_mul_of_nonneg_right
        (by norm_num : (1 / 4 : ℝ) * (1 / 4) * (72 / 100) ^ 4 ≤ 168 / 10000) h1v2_nn
      have hb_c := mul_le_mul_of_nonneg_right
        (by norm_num : (65 / 100 : ℝ) ^ 2 * (72 / 100) ^ 2 * (48 / 100) ≤ 1052 / 10000) (sq_nonneg s)
      have h1 : (1 / 4 : ℝ) * (74 / 1000) + (1 / 4) * (1 / 4) * (72 / 100) ^ 4 * (1 - v' ^ 2) +
          (65 / 100) ^ 2 * (72 / 100) ^ 2 * (48 / 100) * s ^ 2 ≤
          185 / 10000 + (168 / 10000) * (2 * s - s ^ 2) + (1052 / 10000) * s ^ 2 := by
        rw [h1v2_eq] at ha_c ⊢
        linarith only [ha_c, hb_c]
      have h2 : v' ^ 2 * (185 / 10000 + (168 / 10000) * (2 * s - s ^ 2) + (1052 / 10000) * s ^ 2) =
          (185 + s * (397 * s - 34) + s ^ 3 * (884 * s - 1432)) / 10000 := by unfold s; ring
      have h3 : s * (397 * s - 34) ≤ 3 := by
        have := mul_le_mul_of_nonneg_left (show 397 * s - 34 ≤ 57 / 10 by linarith only [hs1]) hs0
        linarith only [this, hs1]
      have h4 : s ^ 3 * (884 * s - 1432) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 3) (by linarith only [hs1])
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg v')
      linarith only [hm, h2, h3, h4]
    have hb4 : b' * (1 - b') ≤ 1 / 4 := by
      have hid : (1 / 4 : ℝ) - b' * (1 - b') = (b' - 1 / 2) ^ 2 := by ring
      linarith only [hid, sq_nonneg (b' - 1 / 2)]
    have ha4 : a' * (1 - a') ≤ 1 / 4 := by
      have hid : (1 / 4 : ℝ) - a' * (1 - a') = (a' - 1 / 2) ^ 2 := by ring
      linarith only [hid, sq_nonneg (a' - 1 / 2)]
    have hu4 : u' ^ 4 ≤ (72 / 100) ^ 4 := pow_le_pow_left₀ hu'.1 hu_hi 4
    have hu2' : u' ^ 2 ≤ (72 / 100) ^ 2 := pow_le_pow_left₀ hu'.1 hu_hi 2
    have h1v2 : 0 ≤ 1 - v' ^ 2 := by linarith only [pow_le_pow_left₀ hv'.1 hv'.2 2]
    have ht1 : b' * (1 - b') * (u' ^ 2 * a' * triT u' u' a') ≤ (1 / 4) * (74 / 1000) :=
      mul_le_mul hb4 hT3_bd (mul_nonneg (mul_nonneg (sq_nonneg u') ha'.1) (triT_nonneg hu' hu' ha')) (by norm_num)
    have ht2 : b' * (1 - b') * (a' * (1 - a')) * u' ^ 4 * (1 - v' ^ 2) ≤
        (1 / 4) * (1 / 4) * (72 / 100) ^ 4 * (1 - v' ^ 2) := by
      have hba := mul_le_mul hb4 ha4 (mul_nonneg ha'.1 (sub_nonneg.mpr ha'.2)) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hba hu4 (pow_nonneg hu'.1 4) (by norm_num)) h1v2
    have ht3 : b' ^ 2 * u' ^ 2 * a' * (1 - a' * u' * (2 - u')) * (1 - v') ^ 2 ≤
        (65 / 100) ^ 2 * (72 / 100) ^ 2 * (48 / 100) * (1 - v') ^ 2 := by
      have hb2 : b' ^ 2 ≤ (65 / 100) ^ 2 := pow_le_pow_left₀ hb'.1 hb_hi 2
      have h1au : 1 - a' * u' * (2 - u') ≤ 1 := by
        have h0 : 0 ≤ a' * u' * (2 - u') := mul_nonneg (mul_nonneg ha'.1 hu'.1) (by linarith only [hu'.2])
        linarith only [h0]
      have hbu := mul_le_mul hb2 hu2' (sq_nonneg u') (by norm_num)
      have hbua := mul_le_mul hbu ha_lo ha'.1 (by norm_num)
      have hprod : b' ^ 2 * u' ^ 2 * a' * (1 - a' * u' * (2 - u')) ≤
          (65 / 100) ^ 2 * (72 / 100) ^ 2 * (48 / 100) := by
        have := mul_le_mul_of_nonneg_left h1au (mul_nonneg (mul_nonneg (sq_nonneg b') (sq_nonneg u')) ha'.1)
        linarith only [this, hbua]
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg (1 - v'))
    have hcomb : u' ^ 2 * v' ^ 2 * a' * b' * ((1 - b') * (triT u' u' a' + (1 - a') * u' ^ 2 * (1 - v' ^ 2)) +
        b' * (1 - v') ^ 2 * (1 - a' * u' * (2 - u'))) =
        v' ^ 2 * (b' * (1 - b') * (u' ^ 2 * a' * triT u' u' a') +
          b' * (1 - b') * (a' * (1 - a')) * u' ^ 4 * (1 - v' ^ 2) +
          b' ^ 2 * u' ^ 2 * a' * (1 - a' * u' * (2 - u')) * (1 - v') ^ 2) := by ring
    rw [hcomb]
    have hsum_t : b' * (1 - b') * (u' ^ 2 * a' * triT u' u' a') +
        b' * (1 - b') * (a' * (1 - a')) * u' ^ 4 * (1 - v' ^ 2) +
        b' ^ 2 * u' ^ 2 * a' * (1 - a' * u' * (2 - u')) * (1 - v') ^ 2 ≤
        (1 / 4) * (74 / 1000) + (1 / 4) * (1 / 4) * (72 / 100) ^ 4 * (1 - v' ^ 2) +
        (65 / 100) ^ 2 * (72 / 100) ^ 2 * (48 / 100) * (1 - v') ^ 2 :=
      by linarith only [ht1, ht2, ht3]
    have := mul_le_mul_of_nonneg_left hsum_t (sq_nonneg v')
    linarith only [this, hsum_v]
  · push Not at ha_lo
    by_cases hv1 : v' = 1
    · subst hv1; rw [hT'_eq] at hdom; simp at hdom
    have hv_lt : 0 < 1 - v' := sub_pos.mpr (hv'.2.lt_of_ne hv1)
    have h1au : 1 - a' * u' * (2 - u') ≤ 62 / 100 := by
      have hsq : (1 - u') ^ 2 ≤ (44 / 100) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hu'.2) (by linarith only [hu_lo]) 2
      have hu2u : 8064 / 10000 ≤ u' * (2 - u') := by
        have hid : u' * (2 - u') = 1 - (1 - u') ^ 2 := by ring
        linarith only [hid, hsq]
      have hm := mul_le_mul ha_lo.le hu2u (by norm_num : (0 : ℝ) ≤ 8064 / 10000) ha'.1
      linarith only [hm]
    have h1aun : 0 ≤ 1 - a' * u' * (2 - u') := by
      have hu2u : u' * (2 - u') ≤ 1 := by
        have hid : 1 - u' * (2 - u') = (1 - u') ^ 2 := by ring
        linarith only [hid, sq_nonneg (1 - u')]
      have hm := mul_le_mul ha'.2 hu2u (mul_nonneg hu'.1 (by linarith only [hu'.2])) (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [hm]
    have hrel : (1 - v') * ((1 - b') * (1 + v') * (triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2) -
        v' ^ 2 * b' * (1 - v') * (1 - a' * u' * (2 - u'))) =
        (1 - b') * triT u' u' a' - v' ^ 2 * T' := by rw [hT'_eq]; ring
    have hstep (vlo vhi g : ℝ) (hvlo : vlo ≤ v') (hvhi : v' ≤ vhi)
        (hvlo0 : 0 ≤ vlo) (hvhi_ge : 93 / 100 ≤ vhi)
        (hg_def : g ≤ (52 / 100) * (1 - (1 + vhi ^ 2) * (72 / 100) ^ 2) + (48 / 100) * (1 - 72 / 100) ^ 2)
        (hg_nn : 0 ≤ g)
        (hcmp : vhi ^ 2 * (65 / 100) * (1 - vlo) * (62 / 100) ≤ (35 / 100) * (1 + vlo) * g) :
        v' ^ 2 * b' * (1 - v') * (1 - a' * u' * (2 - u')) ≤
          (1 - b') * (1 + v') * (triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2) := by
      have hid : triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2 =
          (1 - a') * (1 - (1 + v' ^ 2) * u' ^ 2) + a' * (1 - u') ^ 2 := by unfold triT; ring
      have h1 : 1 - (1 + vhi ^ 2) * (72 / 100) ^ 2 ≤ 1 - (1 + v' ^ 2) * u' ^ 2 := by
        have hv2 : v' ^ 2 ≤ vhi ^ 2 := pow_le_pow_left₀ hv'.1 hvhi 2
        have hu2 : u' ^ 2 ≤ (72 / 100) ^ 2 := pow_le_pow_left₀ hu'.1 hu_hi 2
        have hm := mul_le_mul (add_le_add_left hv2 1) hu2 (sq_nonneg u') (by linarith only [sq_nonneg vhi])
        linarith only [hm]
      have h2 : (1 - 72 / 100) ^ 2 ≤ (1 - u') ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hu_hi]) 2
      have h3 : (1 - (1 + vhi ^ 2) * (72 / 100) ^ 2) ≤ (1 - 72 / 100) ^ 2 := by
        have h93 : (93 / 100 : ℝ) ^ 2 ≤ vhi ^ 2 := pow_le_pow_left₀ (by norm_num) hvhi_ge 2
        linarith only [h93]
      have hgap : g ≤ triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2 := by
        rw [hid]
        have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha'.2)
        have hm2 := mul_le_mul_of_nonneg_left h2 ha'.1
        have hm3 := mul_nonneg (show 0 ≤ a' - 48 / 100 by linarith only [ha_lo]) (sub_nonneg.mpr h3)
        linarith only [hg_def, hm1, hm2, hm3]
      have hL : (35 / 100) * (1 + vlo) * g ≤
          (1 - b') * (1 + v') * (triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2) := by
        have h12 := mul_le_mul (show (35 / 100 : ℝ) ≤ 1 - b' by linarith only [hb_hi])
          (show 1 + vlo ≤ 1 + v' by linarith only [hvlo]) (by linarith only [hvlo0]) (sub_nonneg.mpr hb'.2)
        exact mul_le_mul h12 hgap hg_nn (mul_nonneg (sub_nonneg.mpr hb'.2) (by linarith only [hv'.1]))
      have hR : v' ^ 2 * b' * (1 - v') * (1 - a' * u' * (2 - u')) ≤
          vhi ^ 2 * (65 / 100) * (1 - vlo) * (62 / 100) := by
        have hv2 : v' ^ 2 ≤ vhi ^ 2 := pow_le_pow_left₀ hv'.1 hvhi 2
        have hvb := mul_le_mul hv2 hb_hi hb'.1 (sq_nonneg vhi)
        have hvbl := mul_le_mul hvb (show 1 - v' ≤ 1 - vlo by linarith only [hvlo]) hv_lt.le
          (mul_nonneg (sq_nonneg vhi) (by norm_num))
        exact mul_le_mul hvbl h1au h1aun (mul_nonneg (mul_nonneg (sq_nonneg vhi) (by norm_num)) (by linarith only [hvlo, hv_lt]))
      linarith only [hL, hR, hcmp]
    have hLHS_RHS : v' ^ 2 * b' * (1 - v') * (1 - a' * u' * (2 - u')) ≤
        (1 - b') * (1 + v') * (triT u' u' a' - v' ^ 2 * (1 - a') * u' ^ 2) := by
      by_cases hv93 : v' ≤ 93 / 100
      · exact hstep (90 / 100) (93 / 100) (549 / 10000) hv90.le hv93 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      push Not at hv93
      by_cases hv96 : v' ≤ 96 / 100
      · exact hstep (93 / 100) (96 / 100) (396 / 10000) hv93.le hv96 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      push Not at hv96
      by_cases hv975 : v' ≤ 975 / 1000
      · exact hstep (96 / 100) (975 / 1000) (318 / 10000) hv96.le hv975 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      push Not at hv975
      exact hstep (975 / 1000) 1 (184 / 10000) hv975.le hv'.2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hge : 0 ≤ (1 - b') * triT u' u' a' - v' ^ 2 * T' := by
      rw [← hrel]; exact mul_nonneg hv_lt.le (sub_nonneg.mpr hLHS_RHS)
    linarith only [hdom, hge]

private lemma bowtie_and_case6 {u' v' a' b' : ℝ}
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb' : b' ∈ Set.Icc (0 : ℝ) 1)
    (huv : u' ≤ v') (hv90 : 90 / 100 < v')
    (hL_bd : ∀ vlo ≤ v', ∀ uhi, u' ≤ uhi → 1 / 2 ≤ vlo → uhi < 2 →
      u' * v' ^ 2 * (1 - v') ^ 2 ≤ 4 * (2 - u') * (uhi * vlo ^ 2 * (1 - vlo) ^ 2 / (4 * (2 - uhi))))
    (hu_out : u' < 56 / 100 ∨ 72 / 100 < u') :
    u' ^ 2 * v' ^ 2 * a' * b' *
      ((1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
        (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2) ≤ 188 / 10000 := by
  have hL_fin (vlo uhi mL : ℝ) (hvlo : vlo ≤ v') (huhi : u' ≤ uhi) (hvlo2 : 1 / 2 ≤ vlo) (huhi2 : uhi < 2)
      (hc : uhi * vlo ^ 2 * (1 - vlo) ^ 2 / (4 * (2 - uhi)) ≤ mL) :
      u' * v' ^ 2 * (1 - v') ^ 2 ≤ 4 * (2 - u') * mL := by
    have h1 := hL_bd vlo hvlo uhi huhi hvlo2 huhi2
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * (2 - u') by linarith only [hu'.2])
    linarith only [h1, hm]
  by_cases hv95 : v' ≤ 95 / 100
  · rcases hu_out with hu56 | hu72
    · refine bowtie_titu hu' hv' ha' hb' (mK := 29 / 400) (mL := 10 / 10000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (90 / 100) (56 / 100) (10 / 10000) hv90.le hu56.le (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u57_v95 hu'.1 (by linarith only [hu56])
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 90 / 100) hv90.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv95 2; linarith only [h]))
    · refine bowtie_titu hu' hv' ha' hb' (mK := 183 / 2500) (mL := 185 / 100000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (90 / 100) (95 / 100) (185 / 100000) hv90.le (huv.trans hv95) (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u72_v95 (by linarith only [hu72]) (by linarith only [huv, hv95])
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 90 / 100) hv90.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv95 2; linarith only [h]))
  push Not at hv95
  by_cases hv97 : v' ≤ 97 / 100
  · rcases hu_out with hu56 | hu72
    · refine bowtie_titu hu' hv' ha' hb' (mK := 37 / 500) (mL := 3 / 10000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (95 / 100) (56 / 100) (3 / 10000) hv95.le hu56.le (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u57_v97 hu'.1 (by linarith only [hu56])
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 95 / 100) hv95.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv97 2; linarith only [h]))
    · refine bowtie_titu hu' hv' ha' hb' (mK := 371 / 5000) (mL := 6 / 10000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (95 / 100) 1 (6 / 10000) hv95.le hu'.2 (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u72_v97 (by linarith only [hu72]) hu'.2
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 95 / 100) hv95.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv97 2; linarith only [h]))
  push Not at hv97
  rcases hu_out with hu56 | hu72
  · refine bowtie_titu hu' hv' ha' hb' (mK := 3 / 40) (mL := 9 / 100000)
      (by norm_num) (by norm_num) ?_
      (hL_fin (97 / 100) (56 / 100) (9 / 100000) hv97.le hu56.le (by norm_num) (by norm_num) (by norm_num))
      (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u57_v1 hu'.1 (by linarith only [hu56])
      (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 97 / 100) hv97.le 2; linarith only [h])
      (by have h := pow_le_pow_left₀ hv'.1 hv'.2 2; linarith only [h]))
  · by_cases hv985 : v' ≤ 985 / 1000
    · refine bowtie_titu hu' hv' ha' hb' (mK := 373 / 5000) (mL := 22 / 100000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (97 / 100) 1 (22 / 100000) hv97.le hu'.2 (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u72_v985 (by linarith only [hu72]) hu'.2
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 97 / 100) hv97.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv985 2; linarith only [h]))
    · push Not at hv985
      refine bowtie_titu hu' hv' ha' hb' (mK := 3 / 40) (mL := 6 / 100000)
        (by norm_num) (by norm_num) ?_
        (hL_fin (985 / 1000) 1 (6 / 100000) hv985.le hu'.2 (by norm_num) (by norm_num) (by norm_num))
        (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_u72_v1 (by linarith only [hu72]) hu'.2
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 985 / 1000) hv985.le 2; linarith only [h])
        (by have h := pow_le_pow_left₀ hv'.1 hv'.2 2; linarith only [h]))
-- Apply `hmain` with `u ≤ v` or `v ≤ u`!


private lemma bowtie_and_main {u' v' a' b' : ℝ}
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb' : b' ∈ Set.Icc (0 : ℝ) 1) (huv : u' ≤ v') :
    let T' := (1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) +
      a' * (1 - b') * (1 - u') ^ 2 + (1 - a') * b' * (1 - v') ^ 2 +
      a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2
    u' ^ 2 * v' ^ 2 * a' * b' * T' ≤ 188 / 10000 ∨
    v' ^ 2 * T' ≤ (1 - b') * triT u' u' a' := by
  intro T'
  have hsym_T_eq (u' v' a' b' : ℝ) :
      (1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
      (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2 =
      (1 - b') * (triT u' u' a' + (1 - a') * u' ^ 2 * (1 - v' ^ 2)) +
      b' * (1 - v') ^ 2 * (1 - a' * u' * (2 - u')) := by unfold triT; ring
  by_cases hdom : v' ^ 2 * T' ≤ (1 - b') * triT u' u' a'
  · exact .inr hdom
  left
  push Not at hdom
  have hT'_eq : T' = (1 - b') * (triT u' u' a' + (1 - a') * u' ^ 2 * (1 - v' ^ 2)) +
      b' * (1 - v') ^ 2 * (1 - a' * u' * (2 - u')) := hsym_T_eq u' v' a' b'
  have hL_bd (vlo : ℝ) (hvl : vlo ≤ v') (uhi : ℝ) (huh : u' ≤ uhi) (hvlo0 : 1 / 2 ≤ vlo) (huhi2 : uhi < 2) :
      u' * v' ^ 2 * (1 - v') ^ 2 ≤ 4 * (2 - u') * (uhi * vlo ^ 2 * (1 - vlo) ^ 2 / (4 * (2 - uhi))) := by
    have h1 : u' * (2 - uhi) ≤ uhi * (2 - u') := by linarith only [huh]
    have hv_dec : v' * (1 - v') ≤ vlo * (1 - vlo) := by
      have hd : vlo * (1 - vlo) - v' * (1 - v') = (v' - vlo) * (v' + vlo - 1) := by ring
      linarith only [hd, mul_nonneg (sub_nonneg.mpr hvl) (by linarith only [hvl, hvlo0] : 0 ≤ v' + vlo - 1)]
    have hv2_dec : v' ^ 2 * (1 - v') ^ 2 ≤ vlo ^ 2 * (1 - vlo) ^ 2 := by
      have hnn : 0 ≤ v' * (1 - v') := mul_nonneg hv'.1 (sub_nonneg.mpr hv'.2)
      have hsq := pow_le_pow_left₀ hnn hv_dec 2
      linarith only [hsq]
    have hpos : 0 < 2 - uhi := by linarith only [huhi2]
    have h2 : u' * (vlo ^ 2 * (1 - vlo) ^ 2) ≤ uhi / (2 - uhi) * (2 - u') * (vlo ^ 2 * (1 - vlo) ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
      have hnn : 0 ≤ vlo ^ 2 * (1 - vlo) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h1 hnn
      linarith only [this]
    have h3 : u' * v' ^ 2 * (1 - v') ^ 2 ≤ u' * (vlo ^ 2 * (1 - vlo) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hv2_dec hu'.1
      linarith only [this]
    have h4 : 4 * (2 - u') * (uhi * vlo ^ 2 * (1 - vlo) ^ 2 / (4 * (2 - uhi))) =
        uhi / (2 - uhi) * (2 - u') * (vlo ^ 2 * (1 - vlo) ^ 2) := by field_simp [hpos.ne']
    linarith only [h2, h3, h4]
  have hL_of_85 (hv85 : v' ≤ 85 / 100) : u' * v' ^ 2 * (1 - v') ^ 2 ≤ 4 * (2 - u') * (63 / 10000) := by
    have hb := SixEdgeBern.bow_L_diag hv'.1 (by linarith only [hv85])
    have hmono : u' * (2 - v') ≤ v' * (2 - u') := by linarith only [huv]
    have h1 : u' * (v' ^ 2 * (1 - v') ^ 2) * (2 - v') ≤ v' * (v' ^ 2 * (1 - v') ^ 2) * (2 - u') := by
      have hnn : 0 ≤ v' ^ 2 * (1 - v') ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hmono hnn
      linarith only [this]
    have h2 : v' ^ 3 * (1 - v') ^ 2 ≤ 4 * (2 - v') * (63 / 10000) := by linarith only [hb]
    have h3 : (2 - v') * (u' * v' ^ 2 * (1 - v') ^ 2) ≤ (2 - v') * (4 * (2 - u') * (63 / 10000)) := by
      have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 - u' by linarith only [hu'.2])
      linarith only [h1, h4]
    exact le_of_mul_le_mul_left h3 (by linarith only [hv'.2])
  -- Case 1: v' ≤ 78/100
  by_cases hv78 : v' ≤ 78 / 100
  · refine bowtie_titu hu' hv' ha' hb' (mK := 13 / 200) (mL := 63 / 10000)
      (by norm_num) (by norm_num) ?_ (hL_of_85 (by linarith only [hv78]))
      (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_v78 hu'.1 (by linarith only [huv, hv78]) (sq_nonneg v')
      (by have := pow_le_pow_left₀ hv'.1 hv78 2; linarith only [this]))
  push Not at hv78
  -- Case 2: 78/100 < v' ≤ 85/100
  by_cases hv85 : v' ≤ 85 / 100
  · refine bowtie_titu hu' hv' ha' hb' (mK := 17 / 250) (mL := 63 / 10000)
      (by norm_num) (by norm_num) ?_ (hL_of_85 hv85)
      (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_v78_85 hu'.1 (by linarith only [huv, hv85])
      (by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 78 / 100) hv78.le 2; linarith only [this])
      (by have := pow_le_pow_left₀ hv'.1 hv85 2; linarith only [this]))
  push Not at hv85
  -- Case 3: 85/100 < v' ≤ 90/100
  by_cases hv90 : v' ≤ 90 / 100
  · refine bowtie_titu hu' hv' ha' hb' (mK := 141 / 2000) (mL := 34 / 10000)
      (by norm_num) (by norm_num) ?_ ?_
      (max_b_titu hb' (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact lift_bow_K hu'.1 (SixEdgeBern.bow_K_v85_90 hu'.1 (by linarith only [huv, hv90])
        (by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 85 / 100) hv85.le 2; linarith only [this])
        (by have := pow_le_pow_left₀ hv'.1 hv90 2; linarith only [this]))
    · have h1 := hL_bd (85 / 100) hv85.le (90 / 100) (huv.trans hv90) (by norm_num) (by norm_num)
      have h2 : (90 / 100 : ℝ) * (85 / 100) ^ 2 * (1 - 85 / 100) ^ 2 / (4 * (2 - 90 / 100)) ≤ 34 / 10000 := by
        norm_num
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (2 - u') by linarith only [hu'.2])]
  push Not at hv90
  -- Case 4: v' > 90/100, b' ∉ (37/100, 65/100)
  by_cases hb_out : b' ≤ 37 / 100 ∨ 65 / 100 ≤ b'
  · have hK_775 : u' ^ 2 * v' ^ 2 * (1 - u' ^ 2 * v' ^ 2) ^ 2 ≤
        4 * (2 * u' * (1 - u') + u' ^ 2 * (1 - v' ^ 2)) * (775 / 10000) := by
      have hz0 : 0 ≤ u' * v' := mul_nonneg hu'.1 hv'.1
      have hz1 : u' * v' ≤ 1 := by
        have := mul_le_mul hu'.2 hv'.2 hv'.1 (by norm_num : (0 : ℝ) ≤ 1); linarith only [this]
      have hpoly : (u' * v') * (1 - u' * v') * (1 + u' * v') ^ 2 ≤ 62 / 100 := by
        linarith only [SixEdgeBern.bow_z62 hz0 hz1]
      have h1 : 2 * u' * v' - 2 * u' ^ 2 * v' ^ 2 ≤ 2 * u' * (1 - u') + u' ^ 2 * (1 - v' ^ 2) := by
        have hid : 2 * u' * (1 - u') + u' ^ 2 * (1 - v' ^ 2) - (2 * u' * v' - 2 * u' ^ 2 * v' ^ 2) =
            u' * (1 - v') * (2 - u' * (1 + v')) := by ring
        have h2 : 0 ≤ 2 - u' * (1 + v') := by
          have := mul_le_mul hu'.2 (show 1 + v' ≤ 2 by linarith only [hv'.2]) (by linarith only [hv'.1]) (by norm_num : (0 : ℝ) ≤ 1)
          linarith only [this]
        have h3 : 0 ≤ u' * (1 - v') := mul_nonneg hu'.1 (sub_nonneg.mpr hv'.2)
        linarith only [hid, mul_nonneg h3 h2]
      have hmul : u' ^ 2 * v' ^ 2 * (1 - u' ^ 2 * v' ^ 2) ^ 2 ≤
          (31 / 100) * (2 * u' * v' - 2 * u' ^ 2 * v' ^ 2) := by
        have hid : u' ^ 2 * v' ^ 2 * (1 - u' ^ 2 * v' ^ 2) ^ 2 =
            (u' * v') * (1 - u' * v') * ((u' * v') * (1 - u' * v') * (1 + u' * v') ^ 2) := by ring
        rw [hid]
        have hnn : 0 ≤ (u' * v') * (1 - u' * v') := mul_nonneg hz0 (sub_nonneg.mpr hz1)
        have := mul_le_mul_of_nonneg_left hpoly hnn; linarith only [this]
      linarith only [h1, hmul]
    refine bowtie_titu hu' hv' ha' hb' (mK := 775 / 10000) (mL := 25 / 10000)
      (by norm_num) (by norm_num) hK_775 ?_ ?_
    · have h1 := hL_bd (90 / 100) hv90.le 1 hu'.2 (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) * (90 / 100) ^ 2 * (1 - 90 / 100) ^ 2 / (4 * (2 - 1)) ≤ 25 / 10000 := by norm_num
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (2 - u') by linarith only [hu'.2])]
    · rcases hb_out with hb37 | hb65
      · have hb4 : b' * (1 - b') ≤ (37 / 100) * (63 / 100) := by
          have hid : (37 / 100 : ℝ) * (63 / 100) - b' * (1 - b') = (37 / 100 - b') * (63 / 100 - b') := by ring
          linarith only [hid, mul_nonneg (sub_nonneg.mpr hb37) (by linarith only [hb37] : 0 ≤ 63 / 100 - b')]
        have hb2 : b' ^ 2 ≤ (37 / 100) ^ 2 := pow_le_pow_left₀ hb'.1 hb37 2
        linarith only [hb4, hb2]
      · have hid : ((65 / 100 : ℝ) * (35 / 100) * (775 / 10000) + (65 / 100) ^ 2 * (25 / 10000)) -
            (b' * (1 - b') * (775 / 10000) + b' ^ 2 * (25 / 10000)) =
            (b' - 65 / 100) * ((b' + 65 / 100) * (750 / 10000) - 775 / 10000) := by ring
        have hnn : 0 ≤ (b' - 65 / 100) * ((b' + 65 / 100) * (750 / 10000) - 775 / 10000) :=
          mul_nonneg (sub_nonneg.mpr hb65) (by linarith only [hb65])
        linarith only [hid, hnn]
  push Not at hb_out
  by_cases h5 : 56 / 100 ≤ u' ∧ u' ≤ 72 / 100
  · exact bowtie_and_case5 hu' hv' ha' hb' hv90 hb_out.2.le h5.1 h5.2 hdom
  · push Not at h5
    have hu_out : u' < 56 / 100 ∨ 72 / 100 < u' := by by_contra! hh; exact (h5 hh.1).not_ge hh.2
    exact bowtie_and_case6 hu' hv' ha' hb' huv hv90 hL_bd hu_out

theorem bowtie_and_bound {p0 p1 p2 p3 a b : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let H := p0 * p1 * p2 * p3 * a * b
    let T := (1 - a) * (1 - b) * (1 - p0 * p1 * p2 * p3) +
      a * (1 - b) * (1 - p0) * (1 - p1) +
      (1 - a) * b * (1 - p2) * (1 - p3) +
      a * b * (1 - p0) * (1 - p1) * (1 - p2) * (1 - p3)
    H * T ≤ 188 / 10000 ∨
    (∃ u ∈ Set.Icc (0 : ℝ) 1, H ≤ b * (u * u * a) ∧ H * T ≤ (b * (u * u * a)) * ((1 - b) * triT u u a)) ∨
    (∃ v ∈ Set.Icc (0 : ℝ) 1, H ≤ a * (v * v * b) ∧ H * T ≤ (a * (v * v * b)) * ((1 - a) * triT v v b)) := by
  intro H T
  set u := Real.sqrt (p0 * p1)
  set v := Real.sqrt (p2 * p3)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hp0 hp1
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hp2 hp3
  have hu2 : u ^ 2 = p0 * p1 := Real.sq_sqrt (mul_nonneg hp0.1 hp1.1)
  have hv2 : v ^ 2 = p2 * p3 := Real.sq_sqrt (mul_nonneg hp2.1 hp3.1)
  have hsub01 := prod_sub_le_sq_sub_sqrt hp0.1 hp1.1
  have hsub23 := prod_sub_le_sq_sub_sqrt hp2.1 hp3.1
  have hT_le_sym : T ≤ (1 - a) * (1 - b) * (1 - u ^ 2 * v ^ 2) +
      a * (1 - b) * (1 - u) ^ 2 + (1 - a) * b * (1 - v) ^ 2 +
      a * b * (1 - u) ^ 2 * (1 - v) ^ 2 := by
    have a1 : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
    have a2 : 0 ≤ (1 - a) * b := mul_nonneg (sub_nonneg.mpr ha.2) hb.1
    have a3 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
    have h23nn : 0 ≤ (1 - p2) * (1 - p3) := mul_nonneg (sub_nonneg.mpr hp2.2) (sub_nonneg.mpr hp3.2)
    have hmul : ((1 - p0) * (1 - p1)) * ((1 - p2) * (1 - p3)) ≤ (1 - u) ^ 2 * (1 - v) ^ 2 :=
      mul_le_mul hsub01 hsub23 h23nn (sq_nonneg _)
    unfold T; rw [hu2, hv2]
    nlinarith [mul_le_mul_of_nonneg_left hsub01 a1,
      mul_le_mul_of_nonneg_left hsub23 a2, mul_le_mul_of_nonneg_left hmul a3]
  have hsym_T_eq (u' v' a' b' : ℝ) :
      (1 - a') * (1 - b') * (1 - u' ^ 2 * v' ^ 2) + a' * (1 - b') * (1 - u') ^ 2 +
      (1 - a') * b' * (1 - v') ^ 2 + a' * b' * (1 - u') ^ 2 * (1 - v') ^ 2 =
      (1 - b') * (triT u' u' a' + (1 - a') * u' ^ 2 * (1 - v' ^ 2)) +
      b' * (1 - v') ^ 2 * (1 - a' * u' * (2 - u')) := by unfold triT; ring
  have hmain := @bowtie_and_main
  by_cases huv : u ≤ v
  · rcases hmain hu hv ha hb huv with hlow | hdom
    · left
      have hHe : H = u ^ 2 * v ^ 2 * a * b := by unfold H; rw [hu2, hv2]; ring
      rw [hHe]
      exact (mul_le_mul_of_nonneg_left hT_le_sym
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg v)) ha.1) hb.1)).trans hlow
    · right; left
      refine ⟨u, hu, ?_, ?_⟩
      · have hHe : H = u ^ 2 * v ^ 2 * a * b := by unfold H; rw [hu2, hv2]; ring
        rw [hHe]
        have hv2_1 : v ^ 2 ≤ 1 := by linarith only [pow_le_pow_left₀ hv.1 hv.2 2]
        have hm := mul_le_mul_of_nonneg_right hv2_1 (mul_nonneg (sq_nonneg u) (mul_nonneg ha.1 hb.1))
        linarith only [hm]
      · have hHe : H = u ^ 2 * v ^ 2 * a * b := by unfold H; rw [hu2, hv2]; ring
        rw [hHe]
        calc u ^ 2 * v ^ 2 * a * b * T
            ≤ u ^ 2 * v ^ 2 * a * b * _ :=
              mul_le_mul_of_nonneg_left hT_le_sym
                (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg v)) ha.1) hb.1)
          _ = (b * (u * u * a)) * (v ^ 2 * _) := by ring
          _ ≤ (b * (u * u * a)) * ((1 - b) * triT u u a) :=
              mul_le_mul_of_nonneg_left hdom (mul_nonneg hb.1 (mul_nonneg (mul_nonneg hu.1 hu.1) ha.1))
  · push Not at huv
    rcases hmain hv hu hb ha huv.le with hlow | hdom
    · left
      have hHe : H = v ^ 2 * u ^ 2 * b * a := by unfold H; rw [hu2, hv2]; ring
      rw [hHe]
      have hsym_swap : (1 - a) * (1 - b) * (1 - u ^ 2 * v ^ 2) +
          a * (1 - b) * (1 - u) ^ 2 + (1 - a) * b * (1 - v) ^ 2 +
          a * b * (1 - u) ^ 2 * (1 - v) ^ 2 =
          (1 - b) * (1 - a) * (1 - v ^ 2 * u ^ 2) +
          b * (1 - a) * (1 - v) ^ 2 + (1 - b) * a * (1 - u) ^ 2 +
          b * a * (1 - v) ^ 2 * (1 - u) ^ 2 := by ring
      rw [hsym_swap] at hT_le_sym
      exact (mul_le_mul_of_nonneg_left hT_le_sym
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg v) (sq_nonneg u)) hb.1) ha.1)).trans hlow
    · right; right
      refine ⟨v, hv, ?_, ?_⟩
      · have hHe : H = v ^ 2 * u ^ 2 * b * a := by unfold H; rw [hu2, hv2]; ring
        rw [hHe]
        have hu2_1 : u ^ 2 ≤ 1 := by linarith only [pow_le_pow_left₀ hu.1 hu.2 2]
        have hm := mul_le_mul_of_nonneg_right hu2_1 (mul_nonneg (sq_nonneg v) (mul_nonneg ha.1 hb.1))
        linarith only [hm]
      · have hHe : H = v ^ 2 * u ^ 2 * b * a := by unfold H; rw [hu2, hv2]; ring
        have hsym_swap : (1 - a) * (1 - b) * (1 - u ^ 2 * v ^ 2) +
            a * (1 - b) * (1 - u) ^ 2 + (1 - a) * b * (1 - v) ^ 2 +
            a * b * (1 - u) ^ 2 * (1 - v) ^ 2 =
            (1 - b) * (1 - a) * (1 - v ^ 2 * u ^ 2) +
            b * (1 - a) * (1 - v) ^ 2 + (1 - b) * a * (1 - u) ^ 2 +
            b * a * (1 - v) ^ 2 * (1 - u) ^ 2 := by ring
        rw [hsym_swap] at hT_le_sym
        rw [hHe]
        calc v ^ 2 * u ^ 2 * b * a * T
            ≤ v ^ 2 * u ^ 2 * b * a * _ :=
              mul_le_mul_of_nonneg_left hT_le_sym
                (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg v) (sq_nonneg u)) hb.1) ha.1)
          _ = (a * (v * v * b)) * (u ^ 2 * _) := by ring
          _ ≤ (a * (v * v * b)) * ((1 - a) * triT v v b) :=
              mul_le_mul_of_nonneg_left hdom (mul_nonneg ha.1 (mul_nonneg (mul_nonneg hv.1 hv.1) hb.1))

end
end OMA.S_matching_pennies_pairwise_shared_dice.SixEdgePoly