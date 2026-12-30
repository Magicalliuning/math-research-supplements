import CycleFive
import K3WGM
import SixEdgePoly

/-!
Complete classification and elimination of all 5-player 6-edge graphs (`C₅ + chord` and `Bowtie`)
and all 7-player 2-regular 7-edge graphs (`C₇` and `C₃ + C₄`), proving:
- `five_liveIn_ge_seven`: for all odd `n = 5 + 2k ≥ 5`, every 5-player witness beating
  `max groupPairsValues ((n - 3) / 2)` is Hall-free, has min live degree ≥ 2, and `7 ≤ |liveIn p S|`.
- `seven_counter_edges_ge_eight`: every strict 7-player counterexample to
  `value 7 = max groupPairsValues 2` is Hall-free and has `8 ≤ |live p|`.
- `seven_five_pair_window_seven`: tightens the 7-player `5+2` optimal window to
  `8 ≤ |live p| ≤ 11`, `7 ≤ |shared d u| ≤ 10`, `|live p| ≤ |shared d u| + 1`,
  `HallFree u d.valᶜ`, and min degree ≥ 2 inside `d.valᶜ`.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SixEdge

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdgePoly

noncomputable section

/-! ## 1. Dominance predicate `DomK3`, `c5c_0212` weighted dominance, and product barriers -/

/-- Direct `c5c_0212` dominance (note: `T` is the `AND` side, `H` is the `triT` side). -/
def DomC5c0212 (H T : ℝ) : Prop :=
  ∃ p0 p1 p2 p3 p4 p5 : ℝ,
    p0 ∈ Set.Icc (0 : ℝ) 1 ∧ p1 ∈ Set.Icc (0 : ℝ) 1 ∧ p2 ∈ Set.Icc (0 : ℝ) 1 ∧
    p3 ∈ Set.Icc (0 : ℝ) 1 ∧ p4 ∈ Set.Icc (0 : ℝ) 1 ∧ p5 ∈ Set.Icc (0 : ℝ) 1 ∧
    H ≤ p2 * p4 * p5 * triT (1 - p0) (1 - p1) (1 - p3) ∧
    T ≤ (1 - p1) * (1 - p3) * ((1 - p0) * (1 - p5) +
      (1 - (1 - p0) * (1 - p5)) * (1 - p2) * (1 - p4))

/-- `DomK3 H T` holds when `(H, T)` is below `188/10000`, dominated (in either orientation)
by a `K₃ + K₂` profile, or dominated (in either orientation) by `c5c_0212`. -/
def DomK3 (H T : ℝ) : Prop :=
  H * T ≤ 188 / 10000 ∨
  (∃ a x0 x1 x2 : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ x0 ∈ Set.Icc (0 : ℝ) 1 ∧
    x1 ∈ Set.Icc (0 : ℝ) 1 ∧ x2 ∈ Set.Icc (0 : ℝ) 1 ∧
    H ≤ a * (x0 * x1 * x2) ∧ H * T ≤ (a * (x0 * x1 * x2)) * ((1 - a) * triT x0 x1 x2)) ∨
  (∃ a x0 x1 x2 : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ x0 ∈ Set.Icc (0 : ℝ) 1 ∧
    x1 ∈ Set.Icc (0 : ℝ) 1 ∧ x2 ∈ Set.Icc (0 : ℝ) 1 ∧
    T ≤ a * (x0 * x1 * x2) ∧ H * T ≤ (a * (x0 * x1 * x2)) * ((1 - a) * triT x0 x1 x2)) ∨
  DomC5c0212 H T ∨
  DomC5c0212 T H

lemma DomK3.swap {H T : ℝ} (h : DomK3 H T) : DomK3 T H := by
  rcases h with h | h | h | h | h
  · exact .inl (by rwa [mul_comm])
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, hH, hHT⟩
    exact .inr (.inr (.inl ⟨a, x0, x1, x2, ha, h0, h1, h2, hH, by rwa [mul_comm]⟩))
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, hT, hHT⟩
    exact .inr (.inl ⟨a, x0, x1, x2, ha, h0, h1, h2, hT, by rwa [mul_comm]⟩)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

lemma DomK3.mono {H T H' T' : ℝ} (hH0 : 0 ≤ H) (hT0 : 0 ≤ T)
    (hH : H ≤ H') (hT : T ≤ T') (hd : DomK3 H' T') : DomK3 H T := by
  have hmul : H * T ≤ H' * T' := mul_le_mul hH hT hT0 (hH0.trans hH)
  rcases hd with h | h | h | h | h
  · exact .inl (hmul.trans h)
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, h1', h2'⟩
    exact .inr (.inl ⟨a, x0, x1, x2, ha, h0, h1, h2, hH.trans h1', hmul.trans h2'⟩)
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, h1', h2'⟩
    exact .inr (.inr (.inl ⟨a, x0, x1, x2, ha, h0, h1, h2, hT.trans h1', hmul.trans h2'⟩))
  · rcases h with ⟨p0, p1, p2, p3, p4, p5, h0, h1, h2, h3, h4, h5, hH', hT'⟩
    exact .inr (.inr (.inr (.inl ⟨p0, p1, p2, p3, p4, p5, h0, h1, h2, h3, h4, h5,
      hH.trans hH', hT.trans hT'⟩)))
  · rcases h with ⟨p0, p1, p2, p3, p4, p5, h0, h1, h2, h3, h4, h5, hT', hH'⟩
    exact .inr (.inr (.inr (.inr ⟨p0, p1, p2, p3, p4, p5, h0, h1, h2, h3, h4, h5,
      hT.trans hT', hH.trans hH'⟩)))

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

/-- For every `m ≥ 1` and balanced root `r ∈ (0, 1)`, `pairBias r < 511 / 1000`. -/
lemma pairBias_lt_511 {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hb : headScore m r (pairBias r) = tailScore m r (pairBias r)) :
    pairBias r < 511 / 1000 := by
  set q := pairBias r
  have hqr : q ∈ Set.Ioo (0 : ℝ) 1 := bias_range hr
  have hq_half : (1 : ℝ) / 2 < q := pairBias_gt_half hm hr hb
  by_contra! hge
  have hr_gt : (649 / 1000 : ℝ) < r := by
    by_contra! hr_le
    have hpos : 0 < 1 + r := by linarith [hr.1]
    have hq_le : 2000 * r ^ 2 - 511 * r - 511 ≥ 0 := by
      have := (le_div_iff₀ hpos).mp (show (511 / 1000 : ℝ) ≤ 2 * r ^ 2 / (1 + r) from hge)
      linarith
    have hfac : 2000 * r ^ 2 - 511 * r - 511 =
        (r - 649 / 1000) * (2000 * (r + 649 / 1000) - 511) - 237 / 1000 := by ring
    have hnp : (r - 649 / 1000) * (2000 * (r + 649 / 1000) - 511) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr.1])
    linarith
  have hq0 : (5108 / 10000 : ℝ) < q := by
    have hpos : 0 < 1 + r := by linarith [hr.1]
    rw [show q = 2 * r ^ 2 / (1 + r) from rfl, lt_div_iff₀ hpos]
    have hfac : 2 * r ^ 2 - (5108 / 10000) * (1 + r) =
        (r - 649 / 1000) * (2 * (r + 649 / 1000) - 5108 / 10000) + 116 / 1250000 := by ring
    have hnn := mul_nonneg (show 0 ≤ r - 649 / 1000 by linarith)
      (show 0 ≤ 2 * (r + 649 / 1000) - 5108 / 10000 by linarith)
    linarith
  have hr3_gt : (649 / 1000 : ℝ) ^ 3 < r ^ 3 :=
    pow_lt_pow_left₀ hr_gt (by norm_num) (by decide)
  have ht_lt : (1 - r) ^ 2 * (1 + 2 * r) < (1 - 649 / 1000 : ℝ) ^ 2 * (1 + 2 * (649 / 1000)) := by
    have hid : (1 - 649 / 1000 : ℝ) ^ 2 * (1 + 2 * (649 / 1000)) - (1 - r) ^ 2 * (1 + 2 * r) =
        (r - 649 / 1000) * (3 * (r + 649 / 1000) - 2 * (r ^ 2 + r * (649 / 1000) + (649 / 1000) ^ 2)) := by
      ring
    have hp1 : 0 < r - 649 / 1000 := by linarith
    have hp2 : 0 < 3 * (r + 649 / 1000) - 2 * (r ^ 2 + r * (649 / 1000) + (649 / 1000) ^ 2) := by
      have h1 : r ^ 2 < r := by nlinarith [hr.1, hr.2]
      have h2 : r * (649 / 1000) < 649 / 1000 := by nlinarith [hr.2]
      have h3 : (649 / 1000 : ℝ) ^ 2 < 649 / 1000 := by norm_num
      linarith
    linarith only [hid, mul_pos hp1 hp2]
  have h1_lt : (1 - q) * ((1 - r) ^ 2 * (1 + 2 * r)) < q * r ^ 3 := by
    have hq_sub : 1 - q < 1 - 5108 / 10000 := by linarith
    have h1 : (1 - q) * ((1 - r) ^ 2 * (1 + 2 * r)) <
        (1 - 5108 / 10000) * ((1 - 649 / 1000 : ℝ) ^ 2 * (1 + 2 * (649 / 1000))) :=
      mul_lt_mul hq_sub ht_lt.le (by have := hr.1; have := hr.2; positivity) (by norm_num)
    have h2 : (5108 / 10000 : ℝ) * (649 / 1000) ^ 3 < q * r ^ 3 :=
      mul_lt_mul hq0 hr3_gt.le (by positivity) hqr.1.le
    have hnum : (1 - 5108 / 10000 : ℝ) * ((1 - 649 / 1000) ^ 2 * (1 + 2 * (649 / 1000))) <
        (5108 / 10000) * (649 / 1000) ^ 3 := by norm_num
    linarith
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hpow : (1 - q) ^ m' ≤ q ^ m' :=
    pow_le_pow_left₀ (sub_nonneg.mpr hqr.2.le) (by linarith) m'
  have hgt : tailScore (m' + 1) r q < headScore (m' + 1) r q := by
    unfold tailScore headScore
    rw [pow_succ (1 - q) m', pow_succ q m']
    calc (1 - r) ^ 2 * (1 + 2 * r) * ((1 - q) ^ m' * (1 - q))
        = (1 - q) ^ m' * ((1 - q) * ((1 - r) ^ 2 * (1 + 2 * r))) := by ring
      _ < (1 - q) ^ m' * (q * r ^ 3) :=
          mul_lt_mul_of_pos_left h1_lt (pow_pos (sub_pos.mpr hqr.2) m')
      _ ≤ q ^ m' * (q * r ^ 3) :=
          mul_le_mul_of_nonneg_right hpow (by have := hr.1; have := hqr.1; positivity)
      _ = r ^ 3 * (q ^ m' * q) := by ring
  exact hgt.ne' hb

private lemma c5c0212_bern_poly {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 2 * (1 + 7 * (1 - u) ^ 2) * (1 + 7 / 20 * (1 - u) ^ 2) ≤ 1 := by
  set s := 1 - u
  have hs0 : 0 ≤ s := sub_nonneg.mpr hu.2
  have hs1 : s ≤ 1 := sub_le_self _ hu.1
  have hid : 1 - u ^ 2 * (1 + 7 * s ^ 2) * (1 + 7 / 20 * s ^ 2) =
      s / 20 * (40 - 167 * s + 294 * s ^ 2 - 196 * s ^ 3 + 98 * s ^ 4 - 49 * s ^ 5) := by
    have : u = 1 - s := by unfold s; ring
    rw [this]; ring
  suffices hQ : 0 ≤ 40 - 167 * s + 294 * s ^ 2 - 196 * s ^ 3 + 98 * s ^ 4 - 49 * s ^ 5 by
    have := mul_nonneg (div_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 20)) hQ
    linarith only [hid, this]
  by_cases hh : s ≤ 1 / 2
  · set y := 2 * s
    have hy0 : 0 ≤ y := by unfold y; linarith only [hs0]
    have hy1 : 0 ≤ 1 - y := by unfold y; linarith only [hh]
    have hb : 32 * (40 - 167 * s + 294 * s ^ 2 - 196 * s ^ 3 + 98 * s ^ 4 - 49 * s ^ 5) =
        1280 * (1 - y) ^ 5 + 3728 * y * (1 - y) ^ 4 + 4464 * y ^ 2 * (1 - y) ^ 3 +
        3040 * y ^ 3 * (1 - y) ^ 2 + 1396 * y ^ 4 * (1 - y) + 323 * y ^ 5 := by
      have : s = y / 2 := by unfold y; ring
      rw [this]; ring
    have hnn : 0 ≤ 1280 * (1 - y) ^ 5 + 3728 * y * (1 - y) ^ 4 + 4464 * y ^ 2 * (1 - y) ^ 3 +
        3040 * y ^ 3 * (1 - y) ^ 2 + 1396 * y ^ 4 * (1 - y) + 323 * y ^ 5 := by positivity
    linarith only [hb, hnn]
  · set y := 2 * s - 1
    have hy0 : 0 ≤ y := by unfold y; linarith only [hh]
    have hy1 : 0 ≤ 1 - y := by unfold y; linarith only [hs1]
    have hb : 32 * (40 - 167 * s + 294 * s ^ 2 - 196 * s ^ 3 + 98 * s ^ 4 - 49 * s ^ 5) =
        323 * (1 - y) ^ 5 + 1834 * y * (1 - y) ^ 4 + 4792 * y ^ 2 * (1 - y) ^ 3 +
        6112 * y ^ 3 * (1 - y) ^ 2 + 3520 * y ^ 4 * (1 - y) + 640 * y ^ 5 := by
      have : s = (y + 1) / 2 := by unfold y; ring
      rw [this]; ring
    have hnn : 0 ≤ 323 * (1 - y) ^ 5 + 1834 * y * (1 - y) ^ 4 + 4792 * y ^ 2 * (1 - y) ^ 3 +
        6112 * y ^ 3 * (1 - y) ^ 2 + 3520 * y ^ 4 * (1 - y) + 640 * y ^ 5 := by positivity
    linarith only [hb, hnn]

set_option maxHeartbeats 600000 in
private lemma c5c0212_dom_floorPay_le {m k : ℕ} (hmk : m = k + 1) (hm : 0 < m)
    {w H T : ℝ} {b : I} (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hd : DomC5c0212 H T) :
    min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ≤ w := by
  obtain ⟨p0, p1, p2, p3, p4, p5, hp0, hp1, hp2, hp3, hp4, hp5, hHle, hTle⟩ := hd
  set q0 := 1 - p0; set q1 := 1 - p1; set q3 := 1 - p3; set q5 := 1 - p5
  have hq0 : q0 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp0.2, sub_le_self _ hp0.1⟩
  have hq1 : q1 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp1.2, sub_le_self _ hp1.1⟩
  have hq3 : q3 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp3.2, sub_le_self _ hp3.1⟩
  have hq5 : q5 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp5.2, sub_le_self _ hp5.1⟩
  set H' := p2 * p4 * p5 * triT q0 q1 q3
  set T' := q1 * q3 * (q0 * q5 + (1 - q0 * q5) * (1 - p2) * (1 - p4))
  have hH'0 : 0 ≤ H' :=
    mul_nonneg (mul_nonneg (mul_nonneg hp2.1 hp4.1) hp5.1) (triT_nonneg hq0 hq1 hq3)
  have hT'0 : 0 ≤ T' := by
    have ha1 : q0 * q5 ≤ 1 := mul_le_one₀ hq0.2 hq5.1 hq5.2
    have h1a : 0 ≤ 1 - q0 * q5 := sub_nonneg.mpr ha1
    have h2 : 0 ≤ 1 - p2 := sub_nonneg.mpr hp2.2
    have h4 : 0 ≤ 1 - p4 := sub_nonneg.mpr hp4.2
    have := hq0.1; have := hq1.1; have := hq3.1; have := hq5.1
    positivity
  set a := q0 * q5
  have ha0 : 0 ≤ a := mul_nonneg hq0.1 hq5.1
  have ha1 : a ≤ 1 := mul_le_one₀ hq0.2 hq5.1 hq5.2
  have hHT_le : H * T ≤ H' * T' := mul_le_mul hHle hTle hT hH'0
  by_cases ha_small : a ≤ 1 / 8
  · refine (mul_le_188_lt hmk hw hH hT ?_).le
    refine hHT_le.trans ?_
    rcases c5c_0212_bound hp0 hp1 hp2 hp3 hp4 hp5 with h188 | ⟨_, hHT_k3⟩
    · have heq : p2 * p4 * p5 * (1 - (1 - p1) * (1 - p3) -
          (1 - p0) * ((1 - p1) * (1 - (1 - p3)) + (1 - p3) * (1 - (1 - p1)))) *
          ((1 - p1) * (1 - p3) * ((1 - p0) * (1 - p5) +
            (1 - (1 - p0) * (1 - p5)) * (1 - p2) * (1 - p4))) = H' * T' := by
        unfold H' T' triT q0 q1 q3 q5; ring
      linarith only [h188, heq]
    · have hHT_k3' : H' * T' ≤ (p5 * triT q0 q1 q3) * ((1 - p5) * (q0 * q1 * q3)) := by
        have htri : 1 - q1 * q3 - q0 * (q1 * (1 - q3) + q3 * (1 - q1)) = triT q0 q1 q3 := by
          unfold triT; ring
        have heq1 : p2 * p4 * p5 * (1 - (1 - p1) * (1 - p3) -
            (1 - p0) * ((1 - p1) * (1 - (1 - p3)) + (1 - p3) * (1 - (1 - p1)))) *
            ((1 - p1) * (1 - p3) * ((1 - p0) * (1 - p5) +
              (1 - (1 - p0) * (1 - p5)) * (1 - p2) * (1 - p4))) = H' * T' := by
          unfold H' T' triT q0 q1 q3 q5; ring
        have heq2 : (p5 * (1 - (1 - p1) * (1 - p3) -
            (1 - p0) * ((1 - p1) * (1 - (1 - p3)) + (1 - p3) * (1 - (1 - p1))))) *
            ((1 - p5) * ((1 - p0) * (1 - p1) * (1 - p3))) =
            (p5 * triT q0 q1 q3) * ((1 - p5) * (q0 * q1 * q3)) := by
          unfold triT q0 q1 q3; ring
        linarith only [hHT_k3, heq1, heq2]
      refine hHT_k3'.trans ?_
      have hrw : (p5 * triT q0 q1 q3) * ((1 - p5) * (q0 * q1 * q3)) =
          (q5 * (1 - q5)) * (q0 * q1 * q3 * triT q0 q1 q3) := by unfold q5; ring
      rw [hrw]
      by_cases hq0_half : q0 ≤ 1 / 2
      · set t := Real.sqrt (q1 * q3)
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hq1 hq3
        have ht2 : t ^ 2 = q1 * q3 := Real.sq_sqrt (mul_nonneg hq1.1 hq3.1)
        have hsum : 2 * t - 2 * t ^ 2 ≤ q1 * (1 - q3) + q3 * (1 - q1) := by
          have : 0 ≤ (Real.sqrt q1 - Real.sqrt q3) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt hq1.1, Real.sq_sqrt hq3.1,
              show 2 * Real.sqrt q1 * Real.sqrt q3 = 2 * t by
                rw [mul_assoc, ← Real.sqrt_mul hq1.1]] at this
          linarith only [this, ht2]
        have htr : triT q0 q1 q3 ≤ 1 - t ^ 2 - 2 * q0 * t * (1 - t) := by
          unfold triT
          have hm := mul_le_mul_of_nonneg_left hsum hq0.1
          linarith only [hm, ht2]
        have hqt : q0 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) ≤ (1 / 2) * (1 - t) := by
          have hid : (1 / 2) * (1 - t) - q0 * (1 - t ^ 2 - 2 * q0 * t * (1 - t)) =
              (1 / 2 - q0) * ((1 - t) ^ 2 + (1 - 2 * q0) * t * (1 - t)) := by ring
          have hnn : 0 ≤ (1 / 2 - q0) * ((1 - t) ^ 2 + (1 - 2 * q0) * t * (1 - t)) :=
            mul_nonneg (by linarith only [hq0_half])
              (add_nonneg (sq_nonneg _)
                (mul_nonneg (mul_nonneg (by linarith only [hq0_half]) ht.1) (sub_nonneg.mpr ht.2)))
          linarith only [hid, hnn]
        have hcub : t ^ 2 * (1 - t) ≤ 4 / 27 := by
          have hid : (4 / 27 : ℝ) - t ^ 2 * (1 - t) = (3 * t - 2) ^ 2 * (3 * t + 1) / 27 := by ring
          have hnn : 0 ≤ (3 * t - 2) ^ 2 * (3 * t + 1) / 27 := by
            have := ht.1; positivity
          linarith only [hid, hnn]
        have hprod : q0 * q1 * q3 * triT q0 q1 q3 ≤ 2 / 27 := by
          calc q0 * q1 * q3 * triT q0 q1 q3
              = t ^ 2 * (q0 * triT q0 q1 q3) := by rw [ht2]; ring
            _ ≤ t ^ 2 * (q0 * (1 - t ^ 2 - 2 * q0 * t * (1 - t))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr hq0.1) (sq_nonneg t)
            _ ≤ t ^ 2 * ((1 / 2) * (1 - t)) := mul_le_mul_of_nonneg_left hqt (sq_nonneg t)
            _ = (1 / 2) * (t ^ 2 * (1 - t)) := by ring
            _ ≤ (1 / 2) * (4 / 27) := by linarith only [hcub]
            _ = 2 / 27 := by norm_num
        have hq5b : q5 * (1 - q5) ≤ 1 / 4 := by
          have hid : (1 / 4 : ℝ) - q5 * (1 - q5) = (q5 - 1 / 2) ^ 2 := by ring
          linarith only [hid, sq_nonneg (q5 - 1 / 2)]
        have hpnn : 0 ≤ q0 * q1 * q3 * triT q0 q1 q3 :=
          mul_nonneg (mul_nonneg (mul_nonneg hq0.1 hq1.1) hq3.1) (triT_nonneg hq0 hq1 hq3)
        exact (mul_le_mul hq5b hprod hpnn (by norm_num)).trans (by norm_num)
      · push Not at hq0_half
        have hq5_le : q5 ≤ 1 / 4 := by linarith only [mul_le_mul_of_nonneg_right hq0_half.le hq5.1, ha_small]
        have hq5b : q5 * (1 - q5) ≤ 3 / 16 := by
          have hid : (3 / 16 : ℝ) - q5 * (1 - q5) = (1 / 4 - q5) * (3 / 4 - q5) := by ring
          have := mul_nonneg (show 0 ≤ 1 / 4 - q5 by linarith only [hq5_le])
            (show 0 ≤ 3 / 4 - q5 by linarith only [hq5_le])
          linarith only [hid, this]
        set x := (q0 * q1 * q3) ^ ((1 : ℝ) / 3)
        have hx0 : 0 ≤ x := Real.rpow_nonneg (by have := hq0.1; have := hq1.1; have := hq3.1; positivity) _
        have hx1 : x ≤ 1 := Real.rpow_le_one (by have := hq0.1; have := hq1.1; have := hq3.1; positivity)
          (mul_le_one₀ (mul_le_one₀ hq0.2 hq1.1 hq1.2) hq3.1 hq3.2) (by norm_num)
        have hx3 : x ^ 3 = q0 * q1 * q3 := by
          rw [show x ^ 3 = ((q0 * q1 * q3) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
              ← Real.rpow_mul (by have := hq0.1; have := hq1.1; have := hq3.1; positivity)]
          norm_num
        have hsym : q0 * q1 * q3 * triT q0 q1 q3 ≤ x ^ 3 * ((1 - x) ^ 2 * (1 + 2 * x)) := by
          rw [hx3]
          exact mul_le_mul_of_nonneg_left (triT_le_sym hq0.1 hq1.1 hq3.1)
            (mul_nonneg (mul_nonneg hq0.1 hq1.1) hq3.1)
        have h10 : x ^ 3 * ((1 - x) ^ 2 * (1 + 2 * x)) ≤ 1 / 10 := by
          by_cases hx34 : x ≤ 3 / 4
          · have ha' : x * (1 - x) ≤ 1 / 4 := by linarith only [sq_nonneg (x - 1 / 2)]
            have hb' : x ^ 2 * (1 - x) ≤ 4 / 27 := by
              have hid : (4 / 27 : ℝ) - x ^ 2 * (1 - x) = (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by ring
              have hnn : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by positivity
              linarith only [hid, hnn]
            have h1 : x * (1 - x) * (x ^ 2 * (1 - x)) ≤ (1 / 4) * (4 / 27) :=
              mul_le_mul ha' hb' (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)) (by norm_num)
            have h2 := mul_le_mul h1 (show 1 + 2 * x ≤ 5 / 2 by linarith only [hx34])
              (by linarith only [hx0]) (by norm_num)
            linarith only [h2]
          · have h1 : x ^ 3 * (1 - x) ≤ 27 / 256 := by
              have hid : (27 / 256 : ℝ) - x ^ 3 * (1 - x) =
                  (4 * x - 3) ^ 2 * (16 * x ^ 2 + 8 * x + 3) / 256 := by ring
              have hnn : 0 ≤ (4 * x - 3) ^ 2 * (16 * x ^ 2 + 8 * x + 3) / 256 := by positivity
              linarith only [hid, hnn]
            have h2 : (1 - x) * (1 + 2 * x) ≤ 3 / 4 := by
              have := mul_le_mul (show 1 - x ≤ 1 / 4 by linarith only [hx34])
                (show 1 + 2 * x ≤ 3 by linarith only [hx1]) (by linarith only [hx0]) (by norm_num)
              linarith only [this]
            have hm := mul_le_mul h1 h2 (mul_nonneg (sub_nonneg.mpr hx1) (by linarith only [hx0])) (by norm_num)
            linarith only [hm]
        have hpnn : 0 ≤ q0 * q1 * q3 * triT q0 q1 q3 :=
          mul_nonneg (mul_nonneg (mul_nonneg hq0.1 hq1.1) hq3.1) (triT_nonneg hq0 hq1 hq3)
        exact (mul_le_mul hq5b (hsym.trans h10) hpnn (by norm_num)).trans (by norm_num)
  · -- Main branch: `1 / 8 < a = q0 * q5`.
    push Not at ha_small
    obtain ⟨r, hr, hbal⟩ := balanced_root m hm
    set q := pairBias r
    have hqr : q ∈ Set.Ioo (0 : ℝ) 1 := bias_range hr
    have hq_511 : q < 511 / 1000 := pairBias_lt_511 hm hr hbal
    have hw_eq : w = headScore m r q := by
      have hmem : headScore m r q ∈ groupPairsValues m := by
        refine ⟨1 - r, ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩, q, Set.Ioo_subset_Icc_self hqr, ?_⟩
        rw [show 1 - (1 - r) = r by ring,
            show 3 * (1 - r) ^ 2 - 2 * (1 - r) ^ 3 = (1 - r) ^ 2 * (1 + 2 * r) by ring]
        change headScore m r q = min (headScore m r q) (tailScore m r q)
        rw [hbal, min_self]
      refine le_antisymm ?_ (hw.2 hmem)
      obtain ⟨a', ha', p', hp', hwe⟩ := hw.1
      rw [hwe]
      have hd' := balanced_dominates hm hr rfl hbal
        (x := 1 - a') ⟨sub_nonneg.mpr ha'.2, sub_le_self _ ha'.1⟩ hp'
      unfold headScore tailScore at hd'
      rw [show (1 - (1 - a')) ^ 2 * (1 + 2 * (1 - a')) = 3 * a' ^ 2 - 2 * a' ^ 3 by ring] at hd'
      exact hd'
    have hw_pos : 0 < w := by rw [hw_eq]; unfold headScore; have := hr.1; have := hqr.1; positivity
    by_contra! hgt
    have hH_gt : w < (b : ℝ) ^ k * H := hgt.trans_le (min_le_left _ _)
    have hT_gt : w < (1 - (b : ℝ)) ^ k * T := hgt.trans_le (min_le_right _ _)
    have hH_pos : 0 < H := by
      by_contra! hle; rw [le_antisymm hle hH, mul_zero] at hH_gt; linarith
    have hT_pos : 0 < T := by
      by_contra! hle; rw [le_antisymm hle hT, mul_zero] at hT_gt; linarith
    have hH'_pos : 0 < H' := hH_pos.trans_le hHle
    have hT'_pos : 0 < T' := hT_pos.trans_le hTle
    have hp24_pos : 0 < p2 * p4 := by
      have hH'eq : H' = (p2 * p4) * (p5 * triT q0 q1 q3) := by unfold H'; ring
      rw [hH'eq] at hH'_pos
      exact pos_of_mul_pos_left hH'_pos (mul_nonneg hp5.1 (triT_nonneg hq0 hq1 hq3))
    have hp5_pos : 0 < p5 := by
      by_contra! hle; have : p5 = 0 := le_antisymm hle hp5.1
      have : H' = 0 := by unfold H'; simp [this]
      linarith
    have htri_pos : 0 < triT q0 q1 q3 := by
      by_contra! hle; have : triT q0 q1 q3 = 0 := le_antisymm hle (triT_nonneg hq0 hq1 hq3)
      have : H' = 0 := by unfold H'; simp [this]
      linarith
    have hq5_pos : 0 < q5 := pos_of_mul_pos_right (show 0 < a by linarith) hq0.1
    have hq0_pos : 0 < q0 := pos_of_mul_pos_left (show 0 < a by linarith) hq5.1
    have hq13_pos : 0 < q1 * q3 := pos_of_mul_pos_left hT'_pos (by
      have := mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg (sub_nonneg.mpr hp2.2) (sub_nonneg.mpr hp4.2))
      linarith)
    have hq013_pos : 0 < q0 * q1 * q3 := by
      have : q0 * q1 * q3 = q0 * (q1 * q3) := by ring
      rw [this]; exact mul_pos hq0_pos hq13_pos
    set u := Real.sqrt (p2 * p4)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := sqrt_mul_mem hp2 hp4
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hp24_pos
    have hu2 : u ^ 2 = p2 * p4 := Real.sq_sqrt hp24_pos.le
    set fac := 1 + 7 * (1 - u) ^ 2
    have hfac_ge1 : 1 ≤ fac := by unfold fac; linarith [sq_nonneg (1 - u)]
    have hfac_pos : 0 < fac := by linarith
    have hT_bd : T ≤ (q5 * (q0 * q1 * q3)) * fac := by
      have h1 : (1 - a) / a ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : a + (1 - a) * (1 - p2) * (1 - p4) ≤ a + (1 - a) * (1 - u) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (prod_sub_le_sq_sub_sqrt hp2.1 hp4.1) (sub_nonneg.mpr ha1)
        linarith
      have h3 : a + (1 - a) * (1 - u) ^ 2 ≤ a * fac := by
        unfold fac
        have := mul_le_mul_of_nonneg_right (show 1 - a ≤ 7 * a by linarith) (sq_nonneg (1 - u))
        linarith
      calc T ≤ T' := hTle
        _ = q1 * q3 * (a + (1 - a) * (1 - p2) * (1 - p4)) := rfl
        _ ≤ q1 * q3 * (a * fac) := mul_le_mul_of_nonneg_left (h2.trans h3) hq13_pos.le
        _ = (q5 * (q0 * q1 * q3)) * fac := by unfold a; ring
    have hlog_fac : (1 - q) * Real.log (u ^ 2) + q * Real.log fac ≤ 0 := by
      have hq1_pos : 0 < 1 - q := sub_pos.mpr hqr.2
      have hratio : q / (1 - q) ≤ 21 / 20 := by
        rw [div_le_iff₀ hq1_pos]; linarith only [hq_511]
      have hbern20 : fac ≤ (1 + (7 / 20 : ℝ) * (1 - u) ^ 2) ^ 20 := by
        have h := one_add_mul_le_pow (by nlinarith [sq_nonneg (1 - u)] : (-2 : ℝ) ≤ (7 / 20) * (1 - u) ^ 2) 20
        unfold fac; linarith
      have hlog_pow : Real.log fac ≤ 20 * Real.log (1 + 7 / 20 * (1 - u) ^ 2) := by
        calc Real.log fac ≤ Real.log ((1 + 7 / 20 * (1 - u) ^ 2) ^ 20) :=
              Real.log_le_log hfac_pos hbern20
          _ = 20 * Real.log (1 + 7 / 20 * (1 - u) ^ 2) := by rw [Real.log_pow]; norm_num
      have hlog_f0 : 0 ≤ Real.log fac := Real.log_nonneg hfac_ge1
      have h1 : (q / (1 - q)) * Real.log fac ≤ (21 / 20) * Real.log fac :=
        mul_le_mul_of_nonneg_right hratio hlog_f0
      have h2 : (21 / 20) * Real.log fac ≤ Real.log fac + Real.log (1 + 7 / 20 * (1 - u) ^ 2) := by
        linarith
      have h3 : Real.log (u ^ 2) + Real.log fac + Real.log (1 + 7 / 20 * (1 - u) ^ 2) =
          Real.log (u ^ 2 * fac * (1 + 7 / 20 * (1 - u) ^ 2)) := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 hu_pos.ne') hfac_pos.ne') (by positivity),
            Real.log_mul (pow_ne_zero 2 hu_pos.ne') hfac_pos.ne']
      have h4 : Real.log (u ^ 2 * fac * (1 + 7 / 20 * (1 - u) ^ 2)) ≤ 0 :=
        Real.log_nonpos (by positivity) (c5c0212_bern_poly hu)
      have hdiv : Real.log (u ^ 2) + (q / (1 - q)) * Real.log fac ≤ 0 := by linarith
      have hm := mul_le_mul_of_nonneg_left hdiv hq1_pos.le
      have hrw : (1 - q) * (Real.log (u ^ 2) + (q / (1 - q)) * Real.log fac) =
          (1 - q) * Real.log (u ^ 2) + q * Real.log fac := by field_simp
      linarith
    have hb_log_le : q * (k * Real.log (1 - (b : ℝ))) + (1 - q) * (k * Real.log (b : ℝ)) ≤
        q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q)) := by
      cases k with
      | zero => simp
      | succ k' =>
        have hb_pos : 0 < (b : ℝ) := by
          by_contra! hle; rw [le_antisymm hle b.property.1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt
          linarith
        have h1b_pos : 0 < 1 - (b : ℝ) := by
          by_contra! hle
          rw [le_antisymm hle (sub_nonneg.mpr b.property.2), zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt
          linarith
        have hpl := pair_log_le hqr ⟨h1b_pos, by linarith⟩
        rw [show 1 - (1 - (b : ℝ)) = (b : ℝ) by ring,
            Real.log_div h1b_pos.ne' hqr.1.ne',
            Real.log_div hb_pos.ne' (sub_pos.mpr hqr.2).ne'] at hpl
        have hm := mul_le_mul_of_nonneg_left hpl (Nat.cast_nonneg (k' + 1))
        linarith
    have hlog_bH : Real.log ((b : ℝ) ^ k * H) = k * Real.log (b : ℝ) + Real.log H := by
      cases k with
      | zero => simp
      | succ k' =>
        have hb_pos : 0 < (b : ℝ) := by
          by_contra! hle; rw [le_antisymm hle b.property.1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt
          linarith
        rw [Real.log_mul (pow_ne_zero _ hb_pos.ne') hH_pos.ne', Real.log_pow]
    have hlog_bT : Real.log ((1 - (b : ℝ)) ^ k * T) = k * Real.log (1 - (b : ℝ)) + Real.log T := by
      cases k with
      | zero => simp
      | succ k' =>
        have h1b_pos : 0 < 1 - (b : ℝ) := by
          by_contra! hle
          rw [le_antisymm hle (sub_nonneg.mpr b.property.2), zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt
          linarith
        rw [Real.log_mul (pow_ne_zero _ h1b_pos.ne') hT_pos.ne', Real.log_pow]
    have hlhs_gt : Real.log w <
        q * (k * Real.log (1 - (b : ℝ)) + Real.log T) +
        (1 - q) * (k * Real.log (b : ℝ) + Real.log H) := by
      have h1 := Real.log_lt_log hw_pos hT_gt
      have h2 := Real.log_lt_log hw_pos hH_gt
      rw [← hlog_bT, ← hlog_bH]
      have hq0' := hqr.1; have hq1' := sub_pos.mpr hqr.2
      have hqw : q * Real.log w + (1 - q) * Real.log w = Real.log w := by ring
      linarith only [hqw, mul_lt_mul_of_pos_left h1 hq0', mul_lt_mul_of_pos_left h2 hq1']
    have hlog_H_le : Real.log H ≤ Real.log (u ^ 2) + Real.log p5 + Real.log (triT q0 q1 q3) := by
      have h1 : H ≤ u ^ 2 * (p5 * triT q0 q1 q3) := by
        calc H ≤ H' := hHle
          _ = (p2 * p4) * (p5 * triT q0 q1 q3) := by unfold H'; ring
          _ = u ^ 2 * (p5 * triT q0 q1 q3) := by rw [hu2]
      calc Real.log H ≤ Real.log (u ^ 2 * (p5 * triT q0 q1 q3)) := Real.log_le_log hH_pos h1
        _ = Real.log (u ^ 2) + Real.log (p5 * triT q0 q1 q3) :=
            Real.log_mul (pow_ne_zero 2 hu_pos.ne') (mul_pos hp5_pos htri_pos).ne'
        _ = Real.log (u ^ 2) + Real.log p5 + Real.log (triT q0 q1 q3) := by
            rw [Real.log_mul hp5_pos.ne' htri_pos.ne']; ring
    have hlog_T_le : Real.log T ≤ Real.log q5 + Real.log (q0 * q1 * q3) + Real.log fac := by
      calc Real.log T ≤ Real.log ((q5 * (q0 * q1 * q3)) * fac) := Real.log_le_log hT_pos hT_bd
        _ = Real.log (q5 * (q0 * q1 * q3)) + Real.log fac :=
            Real.log_mul (mul_pos hq5_pos hq013_pos).ne' hfac_pos.ne'
        _ = Real.log q5 + Real.log (q0 * q1 * q3) + Real.log fac := by
            rw [Real.log_mul hq5_pos.ne' hq013_pos.ne']
    have hq5_log := pair_log_le hqr ⟨hq5_pos, by linarith⟩
    rw [show 1 - q5 = p5 by unfold q5; ring,
        Real.log_div hq5_pos.ne' hqr.1.ne',
        Real.log_div hp5_pos.ne' (sub_pos.mpr hqr.2).ne'] at hq5_log
    have hk3 := k3_log_le hr hq0 hq1 hq3 hq013_pos htri_pos
    have hlog_w : Real.log w =
        q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) +
        (q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q))) +
        (q * Real.log q + (1 - q) * Real.log (1 - q)) := by
      have h1' : Real.log w = Real.log (headScore m r q) := by rw [hw_eq]
      have h2' : Real.log w = Real.log (tailScore m r q) := by rw [hw_eq, hbal]
      have hq_ne := hqr.1.ne'; have h1q_ne := (sub_pos.mpr hqr.2).ne'
      have hr_ne := hr.1.ne'; have h1r_ne := (sub_pos.mpr hr.2).ne'
      have h12r_ne : (1 + 2 * r) ≠ 0 := by linarith only [hr.1]
      unfold headScore at h1'; unfold tailScore at h2'
      rw [Real.log_mul (pow_ne_zero 3 hr_ne) (pow_ne_zero m hq_ne), Real.log_pow q m] at h1'
      rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 h1r_ne) h12r_ne) (pow_ne_zero m h1q_ne),
          Real.log_pow (1 - q) m] at h2'
      have hmc : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hmk
      calc Real.log w = q * Real.log w + (1 - q) * Real.log w := by ring
        _ = q * (Real.log (r ^ 3) + m * Real.log q) +
            (1 - q) * (Real.log ((1 - r) ^ 2 * (1 + 2 * r)) + m * Real.log (1 - q)) :=
              congrArg₂ (· + ·) (by rw [h1']) (by rw [h2'])
        _ = _ := by rw [hmc]; ring
    have hq_nn := hqr.1.le; have h1q_nn := (sub_pos.mpr hqr.2).le
    have hHT_comb : q * Real.log T + (1 - q) * Real.log H ≤
        (q * Real.log q + (1 - q) * Real.log (1 - q)) +
        (q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r))) := by
      have mT := mul_le_mul_of_nonneg_left hlog_T_le hq_nn
      have mH := mul_le_mul_of_nonneg_left hlog_H_le h1q_nn
      have hk3' : q * Real.log (q0 * q1 * q3) + (1 - q) * Real.log (triT q0 q1 q3) ≤
          q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) := hk3
      linarith only [mT, mH, hlog_fac, hq5_log, hk3']
    linarith only [hlhs_gt, hlog_w, hb_log_le, hHT_comb]

theorem DomK3_floorPay_le {m k : ℕ} (hmk : m = k + 1) (hm : 0 < m)
    {w H T : ℝ} {b : I} (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hd : DomK3 H T) :
    min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ≤ w := by
  rcases hd with h | h | h | h | h
  · exact (mul_le_188_lt hmk hw hH hT h).le
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, h1', h2'⟩
    exact wgm_dom_floorPay_le hmk hm hw hH hT ha h0 h1 h2 h1' h2'
  · rcases h with ⟨a, x0, x1, x2, ha, h0, h1, h2, h1', h2'⟩
    let b' : I := ⟨1 - (b : ℝ), sub_nonneg.mpr b.property.2, sub_le_self _ b.property.1⟩
    have hres := wgm_dom_floorPay_le hmk hm hw hT hH ha h0 h1 h2 h1' (by rwa [mul_comm]) (b := b')
    have hrew : min ((b' : ℝ) ^ k * T) ((1 - (b' : ℝ)) ^ k * H) =
        min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) := by
      dsimp only [b']; rw [show (1 : ℝ) - (1 - (b : ℝ)) = (b : ℝ) by ring, min_comm]
    rwa [hrew] at hres
  · exact c5c0212_dom_floorPay_le hmk hm hw hH hT h
  · let b' : I := ⟨1 - (b : ℝ), sub_nonneg.mpr b.property.2, sub_le_self _ b.property.1⟩
    have hres := c5c0212_dom_floorPay_le hmk hm hw hT hH h (b := b')
    have hrew : min ((b' : ℝ) ^ k * T) ((1 - (b' : ℝ)) ^ k * H) =
        min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) := by
      dsimp only [b']; rw [show (1 : ℝ) - (1 - (b : ℝ)) = (b : ℝ) by ring, min_comm]
    rwa [hrew] at hres

/-- Cross-term inequality: `a (1 - b(1-t)) · b (1 - at) ≤ 1/4` on `[0, 1]³`. -/
lemma cross_le_quarter {a b t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (a * (1 - b * (1 - t))) * (b * (1 - a * t)) ≤ 1 / 4 := by
  have h1 : ∀ {x y s : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      s ∈ Set.Icc (0 : ℝ) 1 → s ≤ 1 / 2 → (x * (1 - x * s)) * (y * (1 - y * (1 - s))) ≤ 1 / 4 := by
    intro x y s hx hy hs hs2
    have hxs : x * (1 - x * s) ≤ 1 - s := by
      have hid : (1 - s) - x * (1 - x * s) = (1 - x) * (1 - s - x * s) := by ring
      have h2 : 0 ≤ 1 - s - x * s := by
        have := mul_le_mul_of_nonneg_right hx.2 hs.1; linarith only [this, hs2]
      linarith only [hid, mul_nonneg (sub_nonneg.mpr hx.2) h2]
    have hys : 4 * (1 - s) * (y * (1 - y * (1 - s))) ≤ 1 := by
      have hid : 1 - 4 * (1 - s) * (y * (1 - y * (1 - s))) = (2 * y * (1 - s) - 1) ^ 2 := by ring
      linarith only [hid, sq_nonneg (2 * y * (1 - s) - 1)]
    have hy0 : 0 ≤ y * (1 - y * (1 - s)) :=
      mul_nonneg hy.1 (by have := mul_le_one₀ hy.2 (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1); linarith only [this])
    have hm := mul_le_mul_of_nonneg_right hxs hy0
    linarith only [hm, hys]
  have heq : (a * (1 - b * (1 - t))) * (b * (1 - a * t)) =
      (a * (1 - a * t)) * (b * (1 - b * (1 - t))) := by ring
  rw [heq]
  by_cases ht2 : t ≤ 1 / 2
  · exact h1 ha hb ht ht2
  · have := h1 hb ha ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ (by linarith only [ht2])
    rw [show 1 - (1 - t) = t by ring] at this
    linarith only [this]

private lemma pq_le_quarter {x : ℝ} : x * (1 - x) ≤ 1 / 4 := by
  have hid : (1 / 4 : ℝ) - x * (1 - x) = (x - 1 / 2) ^ 2 := by ring
  linarith only [hid, sq_nonneg (x - 1 / 2)]

lemma aoo1_le_64 {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (p 0 * p 1 * p 2 * (1 - (1 - p 3) * (1 - p 4))) *
      ((1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 1)) ≤ 188 / 10000 := by
  have h01 := pq_le_quarter (x := p 0 * p 1)
  have h2 := pq_le_quarter (x := p 2)
  have h34 := pq_le_quarter (x := (1 - p 3) * (1 - p 4))
  have n2 : 0 ≤ p 2 * (1 - p 2) := mul_nonneg (hp 2).1 (sub_nonneg.mpr (hp 2).2)
  have n34 : 0 ≤ (1 - p 3) * (1 - p 4) * (1 - (1 - p 3) * (1 - p 4)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp 3).2) (sub_nonneg.mpr (hp 4).2))
      (sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ (hp 3).1) (sub_nonneg.mpr (hp 4).2) (sub_le_self _ (hp 4).1)))
  have heq : (p 0 * p 1 * p 2 * (1 - (1 - p 3) * (1 - p 4))) *
      ((1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 1)) =
      (p 0 * p 1 * (1 - p 0 * p 1)) * (p 2 * (1 - p 2)) *
      ((1 - p 3) * (1 - p 4) * (1 - (1 - p 3) * (1 - p 4))) := by ring
  rw [heq]
  have m1 := mul_le_mul h01 h2 n2 (by norm_num)
  have m2 := mul_le_mul m1 h34 n34 (by norm_num)
  exact m2.trans (by norm_num)

lemma aoo2_le_64 {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (p 0 * p 1 * (p 4 * (1 - (1 - p 2) * (1 - p 3)) + (1 - p 4) * p 3 * p 5)) *
      ((1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 5)) ≤ 188 / 10000 := by
  have h1 := pq_le_quarter (x := p 1)
  have h23 := pq_le_quarter (x := (1 - p 2) * (1 - p 3))
  have h4 := pq_le_quarter (x := p 4)
  have hc := cross_le_quarter (hp 0) ⟨sub_nonneg.mpr (hp 4).2, sub_le_self _ (hp 4).1⟩ (hp 5)
  have hp05 : p 0 * (1 - p 0 * p 5) ≤ 1 := by
    have h0 : 0 ≤ p 0 * p 5 := mul_nonneg (hp 0).1 (hp 5).1
    have := mul_le_of_le_one_right (hp 0).1 (by linarith only [h0] : 1 - p 0 * p 5 ≤ 1)
    linarith only [this, (hp 0).2]
  have htermB : (p 0 * (1 - p 0 * p 5)) * (p 4 * (1 - p 4)) ≤ 1 / 4 := by
    have hnn := mul_nonneg (hp 4).1 (sub_nonneg.mpr (hp 4).2)
    exact (mul_le_mul hp05 h4 hnn (by norm_num)).trans (by norm_num)
  have hrew : (p 0 * p 1 * (p 4 * (1 - (1 - p 2) * (1 - p 3)) + (1 - p 4) * p 3 * p 5)) *
      ((1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 5)) =
      (p 1 * (1 - p 1)) *
        ((1 - p 2) * (p 3 * (1 - p 3)) *
          ((p 0 * (1 - (1 - p 4) * (1 - p 5))) * ((1 - p 4) * (1 - p 0 * p 5))) +
         ((1 - p 2) * p 2 * (1 - p 3) ^ 2) *
          ((p 0 * (1 - p 0 * p 5)) * (p 4 * (1 - p 4)))) := by ring
  rw [hrew]
  have hq2nn : 0 ≤ 1 - p 2 := sub_nonneg.mpr (hp 2).2
  have hp3q3 : 0 ≤ p 3 * (1 - p 3) := mul_nonneg (hp 3).1 (sub_nonneg.mpr (hp 3).2)
  have hq2p2 : 0 ≤ (1 - p 2) * p 2 * (1 - p 3) ^ 2 :=
    mul_nonneg (mul_nonneg hq2nn (hp 2).1) (sq_nonneg _)
  have ht1 := mul_le_mul_of_nonneg_left hc (mul_nonneg hq2nn hp3q3)
  have ht2 := mul_le_mul_of_nonneg_left htermB hq2p2
  have hsum : (1 - p 2) * (p 3 * (1 - p 3)) * (1 / 4) +
      ((1 - p 2) * p 2 * (1 - p 3) ^ 2) * (1 / 4) =
      ((1 - p 2) * (1 - p 3) * (1 - (1 - p 2) * (1 - p 3))) * (1 / 4) := by ring
  have hmid : (1 - p 2) * (p 3 * (1 - p 3)) *
        ((p 0 * (1 - (1 - p 4) * (1 - p 5))) * ((1 - p 4) * (1 - p 0 * p 5))) +
       ((1 - p 2) * p 2 * (1 - p 3) ^ 2) *
        ((p 0 * (1 - p 0 * p 5)) * (p 4 * (1 - p 4))) ≤ 1 / 16 := by
    have h2 := mul_le_mul_of_nonneg_right h23 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith only [ht1, ht2, hsum, h2]
  have hmid_nn : 0 ≤ (1 - p 2) * (p 3 * (1 - p 3)) *
        ((p 0 * (1 - (1 - p 4) * (1 - p 5))) * ((1 - p 4) * (1 - p 0 * p 5))) +
       ((1 - p 2) * p 2 * (1 - p 3) ^ 2) *
        ((p 0 * (1 - p 0 * p 5)) * (p 4 * (1 - p 4))) := by
    have h1a : 0 ≤ 1 - (1 - p 4) * (1 - p 5) :=
      sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ (hp 4).1) (sub_nonneg.mpr (hp 5).2) (sub_le_self _ (hp 5).1))
    have h1b : 0 ≤ 1 - p 0 * p 5 := sub_nonneg.mpr (mul_le_one₀ (hp 0).2 (hp 5).1 (hp 5).2)
    have h1' : 0 ≤ (p 0 * (1 - (1 - p 4) * (1 - p 5))) * ((1 - p 4) * (1 - p 0 * p 5)) :=
      mul_nonneg (mul_nonneg (hp 0).1 h1a) (mul_nonneg (sub_nonneg.mpr (hp 4).2) h1b)
    have h2' : 0 ≤ (p 0 * (1 - p 0 * p 5)) * (p 4 * (1 - p 4)) :=
      mul_nonneg (mul_nonneg (hp 0).1 h1b) (mul_nonneg (hp 4).1 (sub_nonneg.mpr (hp 4).2))
    linarith only [mul_nonneg (mul_nonneg hq2nn hp3q3) h1', mul_nonneg hq2p2 h2']
  exact (mul_le_mul h1 hmid hmid_nn (by norm_num)).trans (by norm_num)

/-! ## 2. Exact 6-bit probability evaluator and the 8 template functions -/

def mu6 (p : Fin 6 → ℝ) (z : Fin 6 → Bool) : ℝ :=
  ∏ i : Fin 6, if z i then p i else 1 - p i

def eval6 (p : Fin 6 → ℝ) (f : (Fin 6 → Bool) → Bool) : ℝ :=
  ∑ z : Fin 6 → Bool, mu6 p z * (if f z then 1 else 0)

lemma sum_bool6 (F : (Fin 6 → Bool) → ℝ) :
    ∑ z : Fin 6 → Bool, F z =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool,
        F ![b0, b1, b2, b3, b4, b5] := by
  let e : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ (Fin 6 → Bool) :=
    { toFun := fun ⟨b0, b1, b2, b3, b4, b5⟩ => ![b0, b1, b2, b3, b4, b5]
      invFun := fun z => (z 0, z 1, z 2, z 3, z 4, z 5)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun z => funext fun i => by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

lemma mu6_nn {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (z : Fin 6 → Bool) :
    0 ≤ mu6 p z :=
  Finset.prod_nonneg fun i _ => by
    cases z i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact sub_nonneg.mpr (hp i).2
    · simp only [↓reduceIte]; exact (hp i).1

lemma eval6_nn {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : (Fin 6 → Bool) → Bool) :
    0 ≤ eval6 p f :=
  Finset.sum_nonneg fun z _ => mul_nonneg (mu6_nn hp z) (by split_ifs <;> norm_num)

lemma eval6_mono {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin 6 → Bool) → Bool} (hfg : ∀ z, f z = true → g z = true) :
    eval6 p f ≤ eval6 p g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (by
    cases hf : f z
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · rw [hfg z hf]) (mu6_nn hp z)

lemma eval6_reidx (p : Fin 6 → ℝ) (perm : Fin 6 ≃ Fin 6) (flip : Fin 6 → Bool)
    (f : (Fin 6 → Bool) → Bool) :
    eval6 p (fun z => f (fun j => xor (z (perm j)) (flip j))) =
      eval6 (fun j => if flip j then 1 - p (perm j) else p (perm j)) f := by
  let e : (Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
    { toFun := fun z j => xor (z (perm j)) (flip j)
      invFun := fun w i => xor (w (perm.symm i)) (flip (perm.symm i))
      left_inv := fun z => funext fun i => by
        dsimp only; rw [perm.apply_symm_apply]
        cases flip (perm.symm i) <;> cases z i <;> rfl
      right_inv := fun w => funext fun j => by
        dsimp only; rw [perm.symm_apply_apply]
        cases flip j <;> cases w j <;> rfl }
  unfold eval6
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl; intro w _
  have he : e (e.symm w) = w := e.apply_symm_apply w
  change mu6 p (e.symm w) * (if f (e (e.symm w)) then 1 else 0) = _
  rw [he]
  congr 1
  unfold mu6
  rw [← Equiv.prod_comp perm (fun i => if e.symm w i then p i else 1 - p i)]
  apply Finset.prod_congr rfl; intro j _
  have hval : e.symm w (perm j) = xor (w j) (flip j) := by
    change xor (w (perm.symm (perm j))) (flip (perm.symm (perm j))) = _
    simp
  rw [hval]
  cases hw : w j <;> cases hfl : flip j <;> simp [hfl]

lemma eval6_pull_domK3 {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {H T : (Fin 6 → Bool) → Bool}
    (perm : Fin 6 ≃ Fin 6) (flip : Fin 6 → Bool)
    (tH tT : (Fin 6 → Bool) → Bool)
    (hdom : DomK3 (eval6 (fun j => if flip j then 1 - p (perm j) else p (perm j)) tH)
                  (eval6 (fun j => if flip j then 1 - p (perm j) else p (perm j)) tT))
    (hH : ∀ z, H z = true → tH (fun j => xor (z (perm j)) (flip j)) = true)
    (hT : ∀ z, T z = true → tT (fun j => xor (z (perm j)) (flip j)) = true) :
    DomK3 (eval6 p H) (eval6 p T) := by
  refine DomK3.mono (eval6_nn hp H) (eval6_nn hp T) ?_ ?_ hdom
  · rw [← eval6_reidx]; exact eval6_mono hp hH
  · rw [← eval6_reidx]; exact eval6_mono hp hT

lemma eval6_pull_domK3_swap {p : Fin 6 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {H T : (Fin 6 → Bool) → Bool}
    (perm : Fin 6 ≃ Fin 6) (flip : Fin 6 → Bool)
    (tH tT : (Fin 6 → Bool) → Bool)
    (hdom : DomK3 (eval6 (fun j => if flip j then 1 - p (perm j) else p (perm j)) tH)
                  (eval6 (fun j => if flip j then 1 - p (perm j) else p (perm j)) tT))
    (hH : ∀ z, H z = true → tT (fun j => xor (z (perm j)) (flip j)) = true)
    (hT : ∀ z, T z = true → tH (fun j => xor (z (perm j)) (flip j)) = true) :
    DomK3 (eval6 p H) (eval6 p T) := by
  refine DomK3.mono (eval6_nn hp H) (eval6_nn hp T) ?_ ?_ hdom.swap
  · rw [← eval6_reidx]; exact eval6_mono hp hH
  · rw [← eval6_reidx]; exact eval6_mono hp hT

-- The 8 template pairs `(tplH, tplT)` on `Fin 6 → Bool`
def tplC5c0212H (z : Fin 6 → Bool) : Bool :=
  z 2 && z 4 && z 5 && ((z 0 && z 1) || (z 0 && z 3) || (z 1 && z 3))
def tplC5c0212T (z : Fin 6 → Bool) : Bool :=
  (!z 1) && (!z 3) && ((!z 0 && !z 5) || (!z 2 && !z 4))

def tplC5cAndH (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && z 3 && z 4 && z 5
def tplC5cAndT (z : Fin 6 → Bool) : Bool :=
  !(z 1 && z 3) && !(z 0 && z 1 && z 2) && !(z 0 && z 3 && z 4) && !(z 2 && z 5) && !(z 4 && z 5)

def tplBowAndH (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && z 3 && z 4 && z 5
def tplBowAndT (z : Fin 6 → Bool) : Bool :=
  !(z 0 && z 1 && z 2 && z 3) && !(z 0 && z 4) && !(z 1 && z 4) && !(z 2 && z 5) && !(z 3 && z 5)

def tplC5AAAAA_H (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && z 3 && z 4
def tplC5AAAAA_T (z : Fin 6 → Bool) : Bool :=
  !(z 0 && z 1) && !(z 1 && z 2) && !(z 2 && z 3) && !(z 3 && z 4) && !(z 4 && z 0)

def tplC5AAAOO_H (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && z 4
def tplC5AAAOO_T (z : Fin 6 → Bool) : Bool :=
  (!z 2) && (!z 3) && (!z 4) && !(z 0 && z 1)

def tplK3K2H (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && z 3 && z 4
def tplK3K2T (z : Fin 6 → Bool) : Bool :=
  (!z 0) && !(z 1 && z 2) && !(z 1 && z 3 && z 4) && !(z 2 && z 3 && z 4)

def tplAOO1H (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && z 2 && (z 3 || z 4)
def tplAOO1T (z : Fin 6 → Bool) : Bool :=
  (!z 2) && (!z 3) && (!z 4) && !(z 0 && z 1)

def tplAOO2H (z : Fin 6 → Bool) : Bool :=
  z 0 && z 1 && ((z 4 && (z 2 || z 3)) || (!z 4 && z 3 && z 5))
def tplAOO2T (z : Fin 6 → Bool) : Bool :=
  (!z 1) && (!z 2) && (!z 3) && (!z 4) && !(z 0 && z 5)

private lemma eval6_mu_simp (p : Fin 6 → ℝ) (f : (Fin 6 → Bool) → Bool) :
    eval6 p f =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool,
        (if b0 then p 0 else 1 - p 0) * (if b1 then p 1 else 1 - p 1) *
        (if b2 then p 2 else 1 - p 2) * (if b3 then p 3 else 1 - p 3) *
        (if b4 then p 4 else 1 - p 4) * (if b5 then p 5 else 1 - p 5) *
        (if f ![b0, b1, b2, b3, b4, b5] then 1 else 0) := by
  unfold eval6; rw [sum_bool6]
  apply Finset.sum_congr rfl; intro b0 _
  apply Finset.sum_congr rfl; intro b1 _
  apply Finset.sum_congr rfl; intro b2 _
  apply Finset.sum_congr rfl; intro b3 _
  apply Finset.sum_congr rfl; intro b4 _
  apply Finset.sum_congr rfl; intro b5 _
  congr 1; unfold mu6; rw [Fin.prod_univ_six]; rfl

private lemma eval6_c5c0212_H (p : Fin 6 → ℝ) :
    eval6 p tplC5c0212H =
      p 2 * p 4 * p 5 * triT (1 - p 0) (1 - p 1) (1 - p 3) := by
  rw [eval6_mu_simp]; unfold triT; simp only [tplC5c0212H, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_c5c0212_T (p : Fin 6 → ℝ) :
    eval6 p tplC5c0212T =
      (1 - p 1) * (1 - p 3) * ((1 - p 0) * (1 - p 5) +
        (1 - (1 - p 0) * (1 - p 5)) * (1 - p 2) * (1 - p 4)) := by
  rw [eval6_mu_simp]; simp only [tplC5c0212T, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_c5cAnd_H (p : Fin 6 → ℝ) :
    eval6 p tplC5cAndH = p 0 * p 1 * p 2 * p 3 * p 4 * p 5 := by
  rw [eval6_mu_simp]; simp only [tplC5cAndH, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_c5cAnd_T (p : Fin 6 → ℝ) :
    eval6 p tplC5cAndT = c5cAndT (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) := by
  rw [eval6_mu_simp]; unfold c5cAndT; simp only [tplC5cAndT, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_bowAnd_H (p : Fin 6 → ℝ) :
    eval6 p tplBowAndH = p 0 * p 1 * p 2 * p 3 * p 4 * p 5 := by
  rw [eval6_mu_simp]; simp only [tplBowAndH, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_bowAnd_T (p : Fin 6 → ℝ) :
    eval6 p tplBowAndT =
      (1 - p 4) * (1 - p 5) * (1 - p 0 * p 1 * p 2 * p 3) +
      p 4 * (1 - p 5) * (1 - p 0) * (1 - p 1) +
      (1 - p 4) * p 5 * (1 - p 2) * (1 - p 3) +
      p 4 * p 5 * (1 - p 0) * (1 - p 1) * (1 - p 2) * (1 - p 3) := by
  rw [eval6_mu_simp]; simp only [tplBowAndT, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_c5AAAAA_H (p : Fin 6 → ℝ) :
    eval6 p tplC5AAAAA_H = c5H_AAAAA (fun i : Fin 5 => p i.castSucc) := by
  rw [eval6_mu_simp]; unfold c5H_AAAAA; rw [Fin.prod_univ_five]
  simp only [tplC5AAAAA_H, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [show ((0 : Fin 5).castSucc : Fin 6) = 0 from rfl,
    show ((1 : Fin 5).castSucc : Fin 6) = 1 from rfl,
    show ((2 : Fin 5).castSucc : Fin 6) = 2 from rfl,
    show ((3 : Fin 5).castSucc : Fin 6) = 3 from rfl,
    show ((4 : Fin 5).castSucc : Fin 6) = 4 from rfl]; ring

private lemma eval6_c5AAAAA_T (p : Fin 6 → ℝ) :
    eval6 p tplC5AAAAA_T = c5T_AAAAA (fun i : Fin 5 => p i.castSucc) := by
  rw [eval6_mu_simp, c5T_AAAAA_expand]
  simp only [tplC5AAAAA_T, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  simp only [show ((0 : Fin 5).castSucc : Fin 6) = 0 from rfl,
    show ((1 : Fin 5).castSucc : Fin 6) = 1 from rfl,
    show ((2 : Fin 5).castSucc : Fin 6) = 2 from rfl,
    show ((3 : Fin 5).castSucc : Fin 6) = 3 from rfl,
    show ((4 : Fin 5).castSucc : Fin 6) = 4 from rfl]; ring

private lemma eval6_c5AAAOO_H (p : Fin 6 → ℝ) :
    eval6 p tplC5AAAOO_H = p 0 * p 1 * p 2 * p 4 := by
  rw [eval6_mu_simp]; simp only [tplC5AAAOO_H, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_c5AAAOO_T (p : Fin 6 → ℝ) :
    eval6 p tplC5AAAOO_T = (1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 1) := by
  rw [eval6_mu_simp]; simp only [tplC5AAAOO_T, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_k3k2_H (p : Fin 6 → ℝ) :
    eval6 p tplK3K2H = p 0 * (p 1 * p 2 * (p 3 * p 4)) := by
  rw [eval6_mu_simp]; simp only [tplK3K2H, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_k3k2_T (p : Fin 6 → ℝ) :
    eval6 p tplK3K2T = (1 - p 0) * triT (p 1) (p 2) (p 3 * p 4) := by
  rw [eval6_mu_simp]; unfold triT; simp only [tplK3K2T, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_aoo1_H (p : Fin 6 → ℝ) :
    eval6 p tplAOO1H = p 0 * p 1 * p 2 * (1 - (1 - p 3) * (1 - p 4)) := by
  rw [eval6_mu_simp]; simp only [tplAOO1H, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_aoo1_T (p : Fin 6 → ℝ) :
    eval6 p tplAOO1T = (1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 1) := by
  rw [eval6_mu_simp]; simp only [tplAOO1T, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_aoo2_H (p : Fin 6 → ℝ) :
    eval6 p tplAOO2H = p 0 * p 1 * (p 4 * (1 - (1 - p 2) * (1 - p 3)) + (1 - p 4) * p 3 * p 5) := by
  rw [eval6_mu_simp]; simp only [tplAOO2H, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; ring

private lemma eval6_aoo2_T (p : Fin 6 → ℝ) :
    eval6 p tplAOO2T = (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) * (1 - p 0 * p 5) := by
  rw [eval6_mu_simp]; simp only [tplAOO2T, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring

lemma domK3_c5c0212 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplC5c0212H) (eval6 p tplC5c0212T) := by
  rw [eval6_c5c0212_H, eval6_c5c0212_T]
  exact .inr (.inr (.inr (.inl ⟨p 0, p 1, p 2, p 3, p 4, p 5,
    hp 0, hp 1, hp 2, hp 3, hp 4, hp 5, le_rfl, le_rfl⟩)))

lemma domK3_c5cAnd (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplC5cAndH) (eval6 p tplC5cAndT) := by
  rw [eval6_c5cAnd_H, eval6_c5cAnd_T]
  rcases c5c_and_bound (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) with h | ⟨hH, hHT⟩
  · exact .inl h
  · exact .inr (.inl ⟨p 5, p 0, p 1, p 3, hp 5, hp 0, hp 1, hp 3, hH, hHT⟩)

lemma domK3_bowAnd (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplBowAndH) (eval6 p tplBowAndT) := by
  rw [eval6_bowAnd_H, eval6_bowAnd_T]
  rcases bowtie_and_bound (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) with
    h | ⟨u, hu, hH, hHT⟩ | ⟨v, hv, hH, hHT⟩
  · exact .inl h
  · exact .inr (.inl ⟨p 5, u, u, p 4, hp 5, hu, hu, hp 4, hH, hHT⟩)
  · exact .inr (.inl ⟨p 4, v, v, p 5, hp 4, hv, hv, hp 5, hH, hHT⟩)

lemma domK3_c5AAAAA (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplC5AAAAA_H) (eval6 p tplC5AAAAA_T) := by
  rw [eval6_c5AAAAA_H, eval6_c5AAAAA_T]
  exact .inl ((c5_aaaaa_bound (fun i : Fin 5 => p i.castSucc) (fun i => hp i.castSucc)).trans (by norm_num))

lemma domK3_c5AAAOO (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplC5AAAOO_H) (eval6 p tplC5AAAOO_T) := by
  rw [eval6_c5AAAOO_H, eval6_c5AAAOO_T]
  exact .inl ((c5_aaaoo_bound (p 0) (p 1) (p 2) (p 3) (p 4)
    (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)).trans (by norm_num))

lemma domK3_k3k2 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplK3K2H) (eval6 p tplK3K2T) := by
  rw [eval6_k3k2_H, eval6_k3k2_T]
  exact .inr (.inl ⟨p 0, p 1, p 2, p 3 * p 4, hp 0, hp 1, hp 2,
    ⟨mul_nonneg (hp 3).1 (hp 4).1, mul_le_one₀ (hp 3).2 (hp 4).1 (hp 4).2⟩, le_rfl, le_rfl⟩)

lemma domK3_aoo1 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplAOO1H) (eval6 p tplAOO1T) := by
  rw [eval6_aoo1_H, eval6_aoo1_T]; exact .inl (aoo1_le_64 hp)

lemma domK3_aoo2 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    DomK3 (eval6 p tplAOO2H) (eval6 p tplAOO2T) := by
  rw [eval6_aoo2_H, eval6_aoo2_T]; exact .inl (aoo2_le_64 hp)

/-! ## 3. Lifting a 5-player binary profile, peeling ignored edges, and `Fin 6` reduction -/

private def embed5 (n : ℕ) (hn : 5 ≤ n) (i : Fin 5) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩

private lemma embed5_inj {n : ℕ} (hn : 5 ≤ n) : Function.Injective (embed5 n hn) :=
  fun _ _ h => Fin.ext (by simpa [embed5] using congrArg Fin.val h)

private def die5ToN {n : ℕ} (hn : 5 ≤ n) (d : Die 5) : Die n :=
  ⟨d.val.image (embed5 n hn), by rw [Finset.card_image_of_injective _ (embed5_inj hn), d.property]⟩

private lemma die5ToN_inj {n : ℕ} (hn : 5 ≤ n) : Function.Injective (die5ToN hn) := by
  intro d e h
  have := congrArg Subtype.val h
  exact Subtype.ext (Finset.image_injective (embed5_inj hn) this)

set_option maxHeartbeats 600000 in
/-- Any binary 5-player profile `(q, t)` with `|live q| ≤ 5` scores at most `w_m`. -/
lemma floorPay_le_of_live_le_five {m k : ℕ} (hmk : m = k + 1)
    {w : ℝ} (hw : IsGreatest (groupPairsValues m) w)
    (q : Die 5 → I) (t : Table 5) (hq5 : (live q).card ≤ 5) (b : I) :
    min ((b : ℝ) ^ k * headPoly q t) ((1 - (b : ℝ)) ^ k * tailPoly q t) ≤ w := by
  set n := 5 + 2 * k
  have hn5 : 5 ≤ n := by omega
  have ho : Odd n := ⟨k + 2, by omega⟩
  let S : Finset (Fin n) := Finset.univ.image (embed5 n hn5)
  have hS5 : S.card = 5 := by rw [Finset.card_image_of_injective _ (embed5_inj hn5)]; simp
  let pN : Die n → I := fun d =>
    if h : ∃ d5 : Die 5, die5ToN hn5 d5 = d then q h.choose else 0
  have hpN_live : liveIn pN S ⊆ (live q).image (die5ToN hn5) := by
    intro d hd
    have hdl : d ∈ live pN := (Finset.mem_filter.mp hd).1
    have hsub : d.val ⊆ S := (Finset.mem_filter.mp hd).2
    have hex : ∃ d5 : Die 5, die5ToN hn5 d5 = d := by
      let s5 : Finset (Fin 5) := Finset.univ.filter fun i => embed5 n hn5 i ∈ d.val
      have himg : s5.image (embed5 n hn5) = d.val := by
        apply Finset.Subset.antisymm
        · intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
        · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      have hcard : s5.card = 2 := by
        rw [← Finset.card_image_of_injective _ (embed5_inj hn5), himg, d.property]
      exact ⟨⟨s5, hcard⟩, Subtype.ext himg⟩
    obtain ⟨d5, hd5⟩ := hex
    refine Finset.mem_image.mpr ⟨d5, ?_, hd5⟩
    rw [mem_live] at hdl ⊢
    have hch : pN d = q d5 := by
      dsimp only [pN]; rw [dif_pos (⟨d5, hd5⟩ : ∃ x : Die 5, die5ToN hn5 x = d)]
      congr 1; exact die5ToN_inj hn5 ((Exists.choose_spec (⟨d5, hd5⟩ : ∃ x : Die 5, die5ToN hn5 x = d)).trans hd5.symm)
    rwa [hch] at hdl
  have hcard_le : (liveIn pN S).card ≤ 5 :=
    (Finset.card_le_card hpN_live).trans ((Finset.card_image_le).trans hq5)
  let tN : Table n := fun i v =>
    if hi : i.val < 5 then
      t ⟨i.val, hi⟩ (fun d5 => v ⟨die5ToN hn5 d5.val,
        Finset.mem_image_of_mem (embed5 n hn5) d5.property⟩)
    else 0
  have hcol_eq (bl : Bool) : col pN tN S bl = (if bl then headPoly q t else tailPoly q t) := by
    have h1 : col pN tN S bl = avg q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) := by
      unfold col avg
      let E5 : Finset (Die n) := Finset.univ.image (die5ToN hn5)
      let eD : (Outcome 5) × (↥(Finset.univ \ E5) → Bool) ≃ Outcome n :=
        { toFun := fun ⟨z5, zr⟩ d =>
            if h : ∃ d5 : Die 5, die5ToN hn5 d5 = d then z5 h.choose
            else zr ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
              obtain ⟨d5, _, hd5⟩ := Finset.mem_image.mp hm; exact h ⟨d5, hd5⟩⟩⟩
          invFun := fun z => (fun d5 => z (die5ToN hn5 d5), fun r => z r.1)
          left_inv := fun ⟨z5, zr⟩ => by
            apply Prod.ext
            · funext d5; dsimp only; rw [dif_pos (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5)]
              congr 1; exact die5ToN_inj hn5 (Exists.choose_spec (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5))
            · funext ⟨d, hd⟩; dsimp only; rw [dif_neg (fun ⟨d5, hd5⟩ =>
                (Finset.mem_sdiff.mp hd).2 (Finset.mem_image.mpr ⟨d5, Finset.mem_univ _, hd5⟩))]
          right_inv := fun z => funext fun d => by
            dsimp only; split_ifs with h
            · rw [Exists.choose_spec h]
            · rfl }
      rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      have hterm (z5 : Outcome 5) (zr : ↥(Finset.univ \ E5) → Bool) :
          mass pN (eD (z5, zr)) * unanimous tN S bl (eD (z5, zr)) =
          (mass q z5 * ∏ i : Fin 5, face bl (t i fun d => z5 d.val)) *
          (∏ r : ↥(Finset.univ \ E5), prob (pN r.1) (zr r)) := by
        have hmu : mass pN (eD (z5, zr)) = mass q z5 * ∏ r : ↥(Finset.univ \ E5), prob (pN r.1) (zr r) := by
          rw [mass_at, mass_at]
          have hsplit : (∏ d : Die n, prob (pN d) (eD (z5, zr) d)) =
              (∏ d ∈ E5, prob (pN d) (eD (z5, zr) d)) *
              (∏ d ∈ Finset.univ \ E5, prob (pN d) (eD (z5, zr) d)) := by
            rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ E5)]
          rw [hsplit]
          refine congrArg₂ (· * ·) ?_ ?_
          · rw [Finset.prod_image (fun _ _ _ _ h => die5ToN_inj hn5 h)]
            apply Finset.prod_congr rfl; intro d5 _
            have hp_eq : pN (die5ToN hn5 d5) = q d5 := by
              dsimp only [pN]; rw [dif_pos (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5)]
              congr 1; exact die5ToN_inj hn5 (Exists.choose_spec (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5))
            have hz_eq : eD (z5, zr) (die5ToN hn5 d5) = z5 d5 := by
              change (if h : ∃ d5' : Die 5, die5ToN hn5 d5' = die5ToN hn5 d5 then z5 h.choose else _) = z5 d5
              rw [dif_pos (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5)]
              congr 1; exact die5ToN_inj hn5 (Exists.choose_spec (⟨d5, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5))
            rw [hp_eq, hz_eq]
          · rw [← Finset.prod_coe_sort (Finset.univ \ E5)]
            apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _
            have hz_eq : eD (z5, zr) d = zr ⟨d, hd⟩ := by
              change (if h : ∃ d5 : Die 5, die5ToN hn5 d5 = d then z5 h.choose else zr ⟨d, _⟩) = zr ⟨d, hd⟩
              rw [dif_neg (fun ⟨d5, hd5⟩ =>
                (Finset.mem_sdiff.mp hd).2 (Finset.mem_image.mpr ⟨d5, Finset.mem_univ _, hd5⟩))]
            rw [hz_eq]
        have hu : unanimous tN S bl (eD (z5, zr)) = ∏ i : Fin 5, face bl (t i fun d => z5 d.val) := by
          unfold unanimous
          rw [Finset.prod_image (fun _ _ _ _ h => embed5_inj hn5 h)]
          apply Finset.prod_congr rfl; intro i _
          have hi : (embed5 n hn5 i).val < 5 := i.isLt
          dsimp only [tN]; rw [dif_pos hi]
          congr 2; funext d5
          change (if h : ∃ d5' : Die 5, die5ToN hn5 d5' = die5ToN hn5 d5.val then z5 h.choose else _) = z5 d5.val
          rw [dif_pos (⟨d5.val, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5.val)]
          congr 1; exact die5ToN_inj hn5 (Exists.choose_spec (⟨d5.val, rfl⟩ : ∃ x : Die 5, die5ToN hn5 x = die5ToN hn5 d5.val))
        rw [hmu, hu]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hone : ∑ zr : ↥(Finset.univ \ E5) → Bool, ∏ r : ↥(Finset.univ \ E5), prob (pN r.1) (zr r) = 1 := by
        rw [← Fintype.prod_sum]
        apply Finset.prod_eq_one; intro r _; simp [prob]
      simp_rw [hone, mul_one]
    rw [h1]
    cases bl <;> simp [avg, headPoly, tailPoly, face]
  by_contra! hlt
  have hgt : w < floorPay pN tN S k b := by
    unfold floorPay; rw [hcol_eq true, hcol_eq false]; exact hlt
  have hm : (n - 3) / 2 = m := by omega
  have h6 := (five_liveIn_ge_six ho hn5 pN tN (by omega) hS5 b (hm ▸ hw) hgt).2.2
  omega

private lemma pin_eq_ite {n : ℕ} (p : Die n → I) (d : Die n) (b : Bool) (x : Die n) :
    pin p d b x = if x = d then (if b then 1 else 0) else p x := by
  by_cases h : x = d
  · subst x; cases b <;> simp [pin]
  · rw [if_neg h]; exact Function.update_of_ne h _ _

private lemma avg_eq_sum_over_edges {n : ℕ} (E : Finset (Die n)) :
    ∀ (p : Die n → I) (f : Outcome n → ℝ),
      avg p f = ∑ b : E → Bool, (∏ d : E, prob (p d.1) (b d)) *
        avg (fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else p d) f := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro p f
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have huniq : ∀ b : (∅ : Finset (Die n)) → Bool, b = fun x => (Finset.notMem_empty x.1 x.2).elim :=
      fun b => funext fun x => (Finset.notMem_empty x.1 x.2).elim
    rw [Fintype.sum_eq_single (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun b hb => (hb (huniq b)).elim)]
    simp
  | @insert d0 E' hd0 ih =>
    intro p f
    rw [avg_split p d0 f, ih (pin p d0 false) f, ih (pin p d0 true) f]
    let eB : (Bool × (E' → Bool)) ≃ (↥(insert d0 E') → Bool) :=
      { toFun := fun ⟨b0, b'⟩ x =>
          if h : x.1 = d0 then b0
          else b' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun b => (b ⟨d0, Finset.mem_insert_self d0 E'⟩,
          fun x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨b0, b'⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨x, hx⟩; have hne : x ≠ d0 := fun h => hd0 (h ▸ hx); simp [hne]
        right_inv := fun b => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst x; rfl
          · rfl }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (b0 : Bool) :
        prob (p d0) b0 * ∑ b' : E' → Bool, (∏ d : E', prob (pin p d0 b0 d.1) (b' d)) *
          avg (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then 1 else 0) else pin p d0 b0 d) f =
        ∑ b' : E' → Bool, (∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d)) *
          avg (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then 1 else 0) else p d) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      have hprod : ∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d) =
          prob (p d0) b0 * ∏ d : E', prob (pin p d0 b0 d.1) (b' d) := by
        let eOpt : Option E' ≃ ↥(insert d0 E') :=
          { toFun := fun o => match o with
              | none => ⟨d0, Finset.mem_insert_self d0 E'⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun d => if h : d.1 = d0 then none else some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x =>
                have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2)
                simp [hne]
            right_inv := fun ⟨d, hd⟩ => by
              by_cases h : d = d0
              · subst d; simp
              · simp [h] }
        rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
        congr 1
        · dsimp only [eOpt, eB]; simp
        · apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _
          have hne : d ≠ d0 := fun h => hd0 (h ▸ hd)
          dsimp only [eOpt, eB]; simp [pin, hne]
      have hfn : (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then (1 : I) else 0) else pin p d0 b0 d) =
          (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then (1 : I) else 0) else p d) := by
        funext d
        by_cases h1 : d = d0
        · subst d; simp [hd0, eB, pin_eq_ite]
        · by_cases h2 : d ∈ E'
          · simp [h1, h2, eB]
          · simp [h1, h2, pin]
      rw [hprod, hfn]; ring
    have hfl : (1 - (p d0 : ℝ)) = prob (p d0) false := by simp [prob]
    have htr : (p d0 : ℝ) = prob (p d0) true := by simp [prob]
    rw [hfl, htr, hside false, hside true]; ring

private lemma avg_unanimous_indep {n : ℕ} (q : Die n → I) (t : Table n) (S : Finset (Fin n)) (bl : Bool)
    (hindep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Adj q i j) :
    avg q (unanimous t S bl) = ∏ i ∈ S, avg q (fun w => face bl (t i fun d => w d.val)) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold unanimous; simp [avg_one]
  | @insert i0 R hi0 ih =>
    have hEq : unanimous t (insert i0 R) bl =
        fun w => (∏ i ∈ ({i0} : Finset (Fin n)), face bl (t i fun d => w d.val)) *
          (∏ r ∈ R, face bl (t r fun d => w d.val)) := by
      funext w; unfold unanimous; rw [Finset.prod_insert hi0, Finset.prod_singleton]
    rw [hEq, indep_avg q (Finset.disjoint_singleton_left.mpr hi0)
      (fun i hi j hj hadj => by
        simp only [Finset.mem_singleton] at hi hj; exact hadj.ne (hi.trans hj.symm))
      (fun i hi r hr hadj => by
        simp only [Finset.mem_singleton] at hi; subst i
        exact hindep i0 (Finset.mem_insert_self _ _) r (Finset.mem_insert_of_mem hr)
          (fun h => hi0 (h ▸ hr)) hadj)
      (fun i w => face bl (t i fun d => w d.val))
      (fun i _ z u hz => congrArg (face bl) (congrArg (t i) (funext fun d => hz d.val ⟨i, Finset.mem_singleton_self _, d.property⟩)))
      (fun z u hz => Finset.prod_congr rfl fun r hr =>
        congrArg (face bl) (congrArg (t r) (funext fun d => hz d.val ⟨r, hr, d.property⟩)))]
    rw [Finset.prod_singleton, Finset.prod_insert hi0]
    congr 1
    exact ih (fun i hi j hj hne => hindep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)

private lemma avg_face_eq {n : ℕ} (q : Die n → I) (t : Table n) (i : Fin n) (bl : Bool)
    (hbd : avg q (fun w => (t i fun d => w d.val : ℝ)) ∈ Set.Icc (0 : ℝ) 1) :
    avg q (fun w => face bl (t i fun d => w d.val)) =
      face bl (⟨avg q (fun w => (t i fun d => w d.val : ℝ)), hbd⟩ : I) := by
  cases bl
  · simp only [face, Bool.false_eq_true, ↓reduceIte]
    unfold avg; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have h1 : ∑ z, mass q z = 1 := by simpa [avg] using avg_one q
    rw [h1]
  · simp [face]

private lemma avg_agree_on_reads {n : ℕ} {A : Finset (Fin n)} {g : Outcome n → ℝ}
    (hg : ReadsSet A g) {p q : Die n → I}
    (heq : ∀ d : Die n, (∃ i ∈ A, i ∈ d.val) → p d = q d) :
    avg p g = avg q g := by
  classical
  have haux : ∀ (D : Finset (Die n)) (p' : Die n → I),
      (∀ d ∈ D, (∀ i ∈ A, i ∉ d.val)) →
      avg (fun d => if d ∈ D then q d else p' d) g = avg p' g := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro p' _; simp
    | @insert d0 D' hd0 ih =>
      intro p' hdisj
      let p1 : Die n → I := fun d => if d ∈ insert d0 D' then q d else p' d
      let p2 : Die n → I := fun d => if d ∈ D' then q d else p' d
      have hds : Disjoint A d0.val := Finset.disjoint_left.mpr (hdisj d0 (Finset.mem_insert_self _ _))
      have hsplit1 := avg_split p1 d0 g
      have hsplit2 := avg_split p2 d0 g
      rw [reads_pin_avg hg p1 hds false, reads_pin_avg hg p1 hds true] at hsplit1
      rw [reads_pin_avg hg p2 hds false, reads_pin_avg hg p2 hds true] at hsplit2
      have he1 : avg p1 g = avg p2 g := by
        have hpeq : pin p1 d0 false = pin p2 d0 false := funext fun d => by
          by_cases h : d = d0
          · subst d; simp [pin]
          · simp [pin, p1, p2, h]
        have hpeq' : avg p1 g = avg (pin p1 d0 false) g := (reads_pin_avg hg p1 hds false).symm
        have hpeq'' : avg p2 g = avg (pin p2 d0 false) g := (reads_pin_avg hg p2 hds false).symm
        rw [hpeq', hpeq, ← hpeq'']
      exact he1.trans (ih p' (fun d hd => hdisj d (Finset.mem_insert_of_mem hd)))
  let D : Finset (Die n) := Finset.univ.filter fun d => ∀ i ∈ A, i ∉ d.val
  have h1 := haux D p (fun d hd => (Finset.mem_filter.mp hd).2)
  have hpe : (fun d => if d ∈ D then q d else p d) = q := funext fun d => by
    by_cases hd : d ∈ D
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have h := (Finset.mem_filter.not.mp hd)
      simp only [Finset.mem_univ, true_and] at h
      push Not at h
      exact heq d h
  rw [hpe] at h1
  exact h1.symm

set_option maxHeartbeats 600000 in
/-- General-`m` binary reduction on any covering edge set `E : Finset (Die m)`. -/
lemma reduce_to_binK {n m : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (v : Fin m → Fin n) (hv_inj : Function.Injective v) (hSeq : S = Finset.univ.image v)
    (E : Finset (Die m)) (hcovE : BinaryReduction.Sparse.Covers E)
    (hcov : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val) :
    ∃ (q : Die m → I) (tm : Table m), Admissible tm ∧ live q ⊆ E ∧
      col p t S true ≤ headPoly q tm ∧ col p t S false ≤ tailPoly q tm := by
  classical
  let dieV (d : Die m) : Die n :=
    ⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj, d.property]⟩
  have hdieV_inj : Function.Injective dieV := fun d e h =>
    Subtype.ext (Finset.image_injective hv_inj (congrArg Subtype.val h))
  let pm : Die m → I := fun d => p (dieV d)
  let En : Finset (Die n) := E.image dieV
  let pfix (b : Outcome m) : Die n → I := fun d =>
    if h : ∃ dm ∈ E, dieV dm = d then (if b h.choose then 1 else 0) else p d
  let F : Local m := fun i b => avg (pfix b) (fun w => (t (v i) fun d => w d.val : ℝ))
  have hF_bd (i : Fin m) (b : Outcome m) : F i b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨avg_nonneg (fun w => (t (v i) _).property.1) _, ?_⟩
    have hle : F i b ≤ avg (pfix b) (fun _ => 1) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (v i) _).property.2 (mass_good _ w)
    rwa [avg_one] at hle
  have hF_valid : Valid F := by
    refine ⟨hF_bd, fun i b b' hbb' => ?_⟩
    refine avg_agree_on_reads (A := {v i})
      (fun z u hz => congrArg (fun x : I => (x : ℝ)) (congrArg (t (v i)) (funext fun d =>
        hz d.val ⟨v i, Finset.mem_singleton_self _, d.property⟩))) ?_
    intro d ⟨x, hx, hxd⟩
    simp only [Finset.mem_singleton] at hx; subst x
    by_cases h : ∃ dm ∈ E, dieV dm = d
    · simp only [pfix, h, ↓reduceDIte]
      obtain ⟨_, hdeq⟩ := Exists.choose_spec h
      have hmem : v i ∈ (dieV h.choose).val := congrArg Subtype.val hdeq ▸ hxd
      obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hmem
      have := hv_inj hjv; subst j
      rw [hbb' h.choose hj]
    · simp only [pfix, h, ↓reduceDIte]
  have hF_onE : ∀ i b b', (∀ d ∈ E, b d = b' d) → F i b = F i b' := by
    intro i b b' hE
    have hp_eq : pfix b = pfix b' := funext fun d => by
      by_cases h : ∃ dm ∈ E, dieV dm = d
      · simp only [pfix, h, ↓reduceDIte, hE h.choose (Exists.choose_spec h).1]
      · simp only [pfix, h, ↓reduceDIte]
    simp [F, hp_eq]
  have hF_on : ∀ i b b', (∀ d ∈ E, b d = b' d) → (∀ d ∉ live pm, b d = b' d) → F i b = F i b' :=
    fun i b b' hE _ => hF_onE i b b' hE
  obtain ⟨q, tm, htm, hlive, hH, hT⟩ :=
    BinaryReduction.Sparse.binary pm hF_valid hcovE hF_on
  have hcol_eq (bl : Bool) : col p t S bl =
      avg pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I)) := by
    have hind (b : Outcome m) :
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Adj (pfix b) i j := by
      intro i hi j hj hij ⟨d, hd_live, hid, hjd, _⟩
      have hd_sub : d.val ⊆ S := by
        have hde := die_pair_eq hid hjd hij
        intro x hx; rw [hde] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hd_in_p : d ∈ live p := by
        by_cases h : ∃ dm ∈ E, dieV dm = d
        · dsimp only [pfix] at hd_live; rw [mem_live, dif_pos h] at hd_live
          cases hbh : b h.choose <;> simp [hbh] at hd_live
        · dsimp only [pfix] at hd_live; rw [mem_live, dif_neg h] at hd_live; exact mem_live.mpr hd_live
      obtain ⟨dm, hdmE, hdm_eq⟩ := hcov d (Finset.mem_filter.mpr ⟨hd_in_p, hd_sub⟩)
      have hex : ∃ dm ∈ E, dieV dm = d := ⟨dm, hdmE, Subtype.ext hdm_eq⟩
      rw [mem_live] at hd_live; dsimp only [pfix] at hd_live; rw [dif_pos hex] at hd_live
      cases hbh : b hex.choose <;> simp [hbh] at hd_live
    have hprod_eq (b : Outcome m) :
        avg (pfix b) (unanimous t S bl) =
        ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I) := by
      rw [avg_unanimous_indep (pfix b) t S bl (hind b), hSeq,
          Finset.prod_image (fun _ _ _ _ h => hv_inj h)]
      apply Finset.prod_congr rfl; intro i _
      exact avg_face_eq (pfix b) t (v i) bl (hF_bd i b)
    have hstep1 := avg_eq_sum_over_edges En p (unanimous t S bl)
    let eEn : E ≃ En :=
      { toFun := fun dm => ⟨dieV dm.1, Finset.mem_image_of_mem dieV dm.2⟩
        invFun := fun d => ⟨(Finset.mem_image.mp d.2).choose, (Finset.mem_image.mp d.2).choose_spec.1⟩
        left_inv := fun dm => Subtype.ext (hdieV_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem dieV dm.2)).choose_spec.2))
        right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
    let extB (b : E → Bool) : Outcome m := fun dm => if h : dm ∈ E then b ⟨dm, h⟩ else false
    have hstep2 : avg pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I)) =
        ∑ b : E → Bool, (∏ dm : E, prob (pm dm.1) (b dm)) *
          ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
      have h := avg_eq_sum_over_edges E pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I))
      rw [h]
      apply Finset.sum_congr rfl; intro b _
      refine congrArg₂ (· * ·) rfl ?_
      let pmB : Die m → I := fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else pm d
      have hpure : avg pmB (fun b' => ∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
          ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
        have hconst : ∀ b' : Outcome m, 0 < mass pmB b' →
            (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
            ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
          intro b' hb'
          apply Finset.prod_congr rfl; intro i _
          have hfeq := hF_onE i b' (extB b)
            (fun d hd => by
              dsimp only [extB]; simp only [hd, ↓reduceDIte]
              have hs := support.mp hb' d
              dsimp only [pmB] at hs; rw [dif_pos hd] at hs
              cases hbd : b ⟨d, hd⟩ <;> cases hbd' : b' d <;> simp [hbd, hbd', prob] at hs ⊢)
          exact congrArg (face bl) (Subtype.ext hfeq)
        change ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) = _
        have hsum : ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
            ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I)) :=
          Finset.sum_congr rfl fun b' _ => by
            rcases (mass_good pmB b').eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · rw [hconst b' hpos]
        rw [hsum, ← Finset.sum_mul, show ∑ b', mass pmB b' = 1 by simpa [avg] using avg_one pmB, one_mul]
      exact hpure
    change avg p (unanimous t S bl) = _
    rw [hstep1, hstep2]
    let eFun : (En → Bool) ≃ (E → Bool) := Equiv.arrowCongr eEn.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp eFun.symm]
    apply Finset.sum_congr rfl; intro b _
    have hpb : (∏ d : En, prob (p d.1) (eFun.symm b d)) = ∏ dm : E, prob (pm dm.1) (b dm) := by
      rw [← Equiv.prod_comp eEn]
      apply Finset.prod_congr rfl; intro dm _
      have he : eFun.symm b (eEn dm) = b dm := by
        change b (eEn.symm (eEn dm)) = b dm
        rw [eEn.symm_apply_apply]
      rw [he]; rfl
    have hpf : (fun d => if h : d ∈ En then (if eFun.symm b ⟨d, h⟩ then (1 : I) else 0) else p d) =
        pfix (extB b) := by
      funext d; dsimp only [pfix, extB]
      by_cases h : ∃ dm ∈ E, dieV dm = d
      · have hEn : d ∈ En := by obtain ⟨dm, hdm, rfl⟩ := h; exact Finset.mem_image_of_mem dieV hdm
        rw [dif_pos hEn, dif_pos h]
        have hch := (Exists.choose_spec h)
        have hval : eFun.symm b ⟨d, hEn⟩ = b ⟨h.choose, hch.1⟩ := by
          have hsub : eEn ⟨h.choose, hch.1⟩ = ⟨d, hEn⟩ := Subtype.ext hch.2
          change b (eEn.symm ⟨d, hEn⟩) = b ⟨h.choose, hch.1⟩
          rw [← hsub, eEn.symm_apply_apply]
        simp only [hval, hch.1, ↓reduceDIte]
      · have hEn : d ∉ En := fun hm => by
          obtain ⟨dm, hdm, hdeq⟩ := Finset.mem_image.mp hm; exact h ⟨dm, hdm, hdeq⟩
        rw [dif_neg hEn, dif_neg h]
    rw [hpb, hpf, hprod_eq]
  refine ⟨q, tm, htm, hlive, ?_, ?_⟩
  · rw [hcol_eq true]; simpa [BinaryReduction.Rigidity.allProb, face] using hH
  · rw [hcol_eq false]; simpa [BinaryReduction.Rigidity.allProb, face] using hT

/-- Extract concrete monotone Boolean vertex gates `g : Fin 5 → (Fin 6 → Bool) → Bool`
from a binary 5-player profile `(q, t)` supported on 6 distinct edges `e : Fin 6 → Die 5`. -/
lemma bin5_to_eval6 (q : Die 5 → I) (t : Table 5) (ht : Admissible t)
    (e : Fin 6 → Die 5) (he_inj : Function.Injective e) (hlive : live q ⊆ Finset.univ.image e) :
    ∃ g : Fin 5 → (Fin 6 → Bool) → Bool,
      (∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true) ∧
      (∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z') ∧
      headPoly q t = eval6 (fun j => (q (e j) : ℝ)) (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ∧
      tailPoly q t = eval6 (fun j => (q (e j) : ℝ)) (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
  classical
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let E : Finset (Die 5) := Finset.univ.image e
  let base (b : Fin 6 → Bool) : Outcome 5 := fun d =>
    if h : ∃ j : Fin 6, e j = d then b h.choose else z0 d
  let g (i : Fin 5) (b : Fin 6 → Bool) : Bool :=
    decide ((t i fun d => base b d.val : ℝ) = 1)
  have hbase_e (b : Fin 6 → Bool) (j : Fin 6) : base b (e j) = b j := by
    dsimp only [base]; rw [dif_pos (⟨j, rfl⟩ : ∃ k, e k = e j)]; congr 1
    exact he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ k, e k = e j))
  have hbase_out (b : Fin 6 → Bool) (d : Die 5) (hd : d ∉ E) : base b d = z0 d := by
    dsimp only [base]; rw [dif_neg fun ⟨j, hj⟩ => hd (hj ▸ Finset.mem_image_of_mem e (Finset.mem_univ j))]
  have hbase_agree (z : Outcome 5) (hz : 0 < mass q z) : base (fun j => z (e j)) = z := by
    funext d; by_cases hd : d ∈ E
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd; exact hbase_e (fun j => z (e j)) j
    · rw [hbase_out (fun j => z (e j)) d hd]
      exact Classical.byContradiction fun hne => (fun h => hd (hlive h)) (difference hz0 hz hne)
  have hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true := by
    intro i z z' hle hg
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hm := @ht.1 i (fun d => base z d.val) (fun d => base z' d.val) (fun d => by
      by_cases h : ∃ j : Fin 6, e j = d.val
      · simp only [base, h, ↓reduceDIte]
        cases hz : z h.choose
        · exact Bool.false_le _
        · rw [hle h.choose hz]
      · simp only [base, h, ↓reduceDIte]; exact le_rfl)
    exact le_antisymm (t i _).property.2 (hg ▸ hm)
  have hg_seen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z' := by
    intro i z z' hs
    dsimp only [g]
    have hteq : (t i fun d => base z d.val) = t i fun d => base z' d.val :=
      congrArg (t i) (funext fun d => by
        by_cases h : ∃ j : Fin 6, e j = d.val
        · simp only [base, h, ↓reduceDIte]
          exact hs h.choose ((Exists.choose_spec h).symm ▸ d.property)
        · simp only [base, h, ↓reduceDIte])
    rw [hteq]
  have heval_eq (bl : Bool) :
      avg q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
      eval6 (fun j => (q (e j) : ℝ))
        (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                  else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
    have hstep := avg_eq_sum_over_edges E q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val))
    rw [hstep]
    let eE : (Fin 6 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]; unfold eval6
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (q d.1) (eE b d)) = mu6 (fun j => (q (e j) : ℝ)) b := by
      let eIdx : Fin 6 ≃ E :=
        { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]
      unfold mu6; apply Finset.prod_congr rfl; intro j _
      have hv : eE b (eIdx j) = b j := by
        dsimp only [eE, eIdx]; exact congrArg b (he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2))
      rw [hv]; cases b j <;> simp [prob, eIdx]
    let qB : Die 5 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else q d
    have hprod_b : avg qB (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
        if (if bl then g 0 b && g 1 b && g 2 b && g 3 b && g 4 b
            else (!g 0 b) && (!g 1 b) && (!g 2 b) && (!g 3 b) && (!g 4 b)) then 1 else 0 := by
      have hconst (z : Outcome 5) (hz : 0 < mass qB z) : z = base b := by
        funext d; by_cases hd : d ∈ E
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          rw [hbase_e]
          have hs := support.mp hz (e j)
          dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eE b ⟨e j, hd⟩ = b j := by
            dsimp only [eE]; exact congrArg b (he_inj ((Finset.mem_image.mp hd).choose_spec.2))
          rw [hv] at hs; cases hb : b j <;> cases hz' : z (e j) <;> simp [hb, hz', prob] at hs ⊢
        · rw [hbase_out _ d hd]
          have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q := fun hl => hd (hlive hl)
          rw [mem_live] at hdead; push Not at hdead
          rcases (q d).property.1.eq_or_lt with h0 | h0
          · have hz0f : z0 d = false := by
              have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have hzf : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [hzf, hz0f]
          · have h1 : (q d : ℝ) = 1 := le_antisymm (q d).property.2 (hdead h0)
            have hz0t : z0 d = true := by
              have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have hzt : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [hzt, hz0t]
      change ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => z d.val)) = _
      have hsum : ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => z d.val)) =
          ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => base b d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · rw [hconst z hpos]
      rw [hsum, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [Fin.prod_univ_five]
      have hfi (i : Fin 5) : (t i fun d => base b d.val : ℝ) = if g i b then 1 else 0 := by
        rcases ht.2 i (fun d => base b d.val) with h0 | h1
        · simp [g, h0]
        · simp [g, h1]
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfi] <;>
        cases g 0 b <;> cases g 1 b <;> cases g 2 b <;> cases g 3 b <;> cases g 4 b <;> norm_num
    rw [hmu, hprod_b]
  refine ⟨g, hg_mono, hg_seen, ?_, ?_⟩
  · simpa [avg, headPoly, face] using heval_eq true
  · simpa [avg, tailPoly, face] using heval_eq false

/-- Peel an ignored edge `e j0` from a 6-edge binary profile `(p, g)` (where `i0, k0` are the two
endpoints of `e j0`, vertex `i0` ignores bit `j0`, and `E.erase (e j0)` still covers `Fin 5`). -/
lemma peel_eval6_edge (p : Fin 6 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 6 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 6 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 6)
    (hpair : (e j0).val = {i0, k0})
    (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true))
    (hcov' : BinaryReduction.Sparse.Covers ((Finset.univ.image e).erase (e j0))) :
    ∃ (q' : Die 5 → I) (t' : Table 5), Admissible t' ∧
      (live q').card ≤ 5 ∧
      eval6 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤ headPoly q' t' ∧
      eval6 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤ tailPoly q' t' := by
  classical
  let E : Finset (Die 5) := Finset.univ.image e
  let E' : Finset (Die 5) := E.erase (e j0)
  let q0 : Die 5 → I := fun d =>
    if h : ∃ j : Fin 6, e j = d then ⟨p h.choose, hp h.choose⟩ else 0
  let to6 (z : Outcome 5) : Fin 6 → Bool := fun j => z (e j)
  let F : Local 5 := fun i z =>
    if i = k0 then
      (1 - p j0) * (if g i (Function.update (to6 z) j0 false) then 1 else 0) +
      p j0 * (if g i (Function.update (to6 z) j0 true) then 1 else 0)
    else
      if g i (Function.update (to6 z) j0 false) then 1 else 0
  have hF_bd (i : Fin 5) (z : Outcome 5) : F i z ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : i = k0
    · simp only [F, hi, ↓reduceIte]
      have hp0 := (hp j0).1; have hp1 := (hp j0).2
      split_ifs <;> constructor <;> linarith
    · simp only [F, hi, ↓reduceIte]
      split_ifs <;> norm_num
  have hF_valid : Valid F := by
    refine ⟨hF_bd, fun i z u hzu => ?_⟩
    have hupd (b : Bool) : g i (Function.update (to6 z) j0 b) = g i (Function.update (to6 u) j0 b) :=
      hseen i _ _ fun j hj => by
        by_cases hjj : j = j0
        · subst j; simp
        · simp only [Function.update_of_ne hjj, to6]; exact hzu (e j) hj
    dsimp only [F]; simp only [hupd]
  have hF_on : ∀ i z u, (∀ d ∈ E', z d = u d) → (∀ d ∉ live q0, z d = u d) → F i z = F i u := by
    intro i z u hE' _
    have hupd (b : Bool) : g i (Function.update (to6 z) j0 b) = g i (Function.update (to6 u) j0 b) :=
      hseen i _ _ fun j _ => by
        by_cases hjj : j = j0
        · subst j; simp
        · simp only [Function.update_of_ne hjj, to6]
          exact hE' (e j) (Finset.mem_erase.mpr ⟨fun he => hjj (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)
    dsimp only [F]; simp only [hupd]
  obtain ⟨q', t', ht', hlive', hH', hT'⟩ :=
    BinaryReduction.Sparse.binary q0 hF_valid hcov' hF_on
  have hcard5 : (live q').card ≤ 5 := by
    have h1 := Finset.card_le_card hlive'
    have h2 : ((Finset.univ.image e).erase (e j0)).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    omega
  have havg_eq (bl : Bool) :
      eval6 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                        else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
      avg q0 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) := by
    let eB : (Fin 6 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    have hgi_const (i : Fin 5) (hi : i ≠ k0) (b : Fin 6 → Bool) :
        g i b = g i (Function.update b j0 false) := by
      by_cases hi0 : i = i0
      · subst i
        cases hb : b j0
        · conv_lhs => rw [show b = Function.update b j0 false by funext j; by_cases h : j = j0 <;> simp [h, hb]]
        · conv_lhs => rw [show b = Function.update b j0 true by funext j; by_cases h : j = j0 <;> simp [h, hb], ← hign]
      · exact hseen i b _ fun j hj => by
          by_cases hjj : j = j0
          · subst j; rw [hpair] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact (hi0 rfl).elim
            · exact (hi rfl).elim
          · simp [hjj]
    have hrhs_sum : avg q0 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) =
        ∑ b : Fin 6 → Bool, mu6 p b *
          ∏ i : Fin 5, face bl (if i = k0 then
            ⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
              p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
                have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
                constructor <;> split_ifs <;> linarith⟩
            else (if g i (Function.update b j0 false) then (1 : I) else 0)) := by
      rw [avg_eq_sum_over_edges E q0, ← Equiv.sum_comp eB]
      apply Finset.sum_congr rfl; intro b _
      have hmu : (∏ d : E, prob (q0 d.1) (eB b d)) = mu6 p b := by
        let eIdx : Fin 6 ≃ E :=
          { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
            invFun := fun d => (Finset.mem_image.mp d.2).choose
            left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
            right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
        rw [← Equiv.prod_comp eIdx]
        unfold mu6; apply Finset.prod_congr rfl; intro j _
        have hv : eB b (eIdx j) = b j := by
          dsimp only [eB, eIdx]; exact congrArg b (he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2))
        have hq_e : q0 (e j) = ⟨p j, hp j⟩ := by
          dsimp only [q0]; rw [dif_pos (⟨j, rfl⟩ : ∃ k, e k = e j)]; apply Subtype.ext
          exact congrArg p (he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ k, e k = e j)))
        change prob (q0 (e j)) (eB b (eIdx j)) = _
        rw [hv, hq_e]; cases b j <;> simp [prob]
      let qB : Die 5 → I := fun d => if h : d ∈ E then (if eB b ⟨d, h⟩ then 1 else 0) else q0 d
      let rhs : ℝ :=
        ∏ i : Fin 5, face bl (if i = k0 then
          ⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
            p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
              have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
              constructor <;> split_ifs <;> linarith⟩
          else (if g i (Function.update b j0 false) then (1 : I) else 0))
      have hpure : avg qB (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs := by
        have hc (z : Outcome 5) (hz : 0 < mass qB z) :
            (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs := by
          have hz_e (j : Fin 6) : z (e j) = b j := by
            have hd : e j ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ j)
            have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hd] at hs
            have hv : eB b ⟨e j, hd⟩ = b j := by
              change b (Finset.mem_image.mp hd).choose = b j
              congr 1; exact he_inj ((Finset.mem_image.mp hd).choose_spec.2)
            rw [hv] at hs; cases hb : b j <;> cases hzj : z (e j) <;> simp [hb, hzj, prob] at hs ⊢
          have ht6 : to6 z = b := funext hz_e
          dsimp only [rhs]
          apply Finset.prod_congr rfl; intro i _
          congr 1; apply Subtype.ext; dsimp only [F]; rw [ht6]
          by_cases hi : i = k0
          · simp only [hi, ↓reduceIte]
          · simp only [hi, ↓reduceIte]
            cases g i (Function.update b j0 false) <;> simp
        change ∑ z, mass qB z * (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs
        have hs : ∑ z, mass qB z * (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) =
            ∑ z, mass qB z * rhs :=
          Finset.sum_congr rfl fun z _ => by
            rcases (mass_good qB z).eq_or_lt with h0 | hp'
            · rw [← h0, zero_mul, zero_mul]
            · rw [hc z hp']
        rw [hs, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [hmu, hpure]
    rw [hrhs_sum]
    -- Split `j0` in both sums!
    have hface_aff (i : Fin 5) (b : Fin 6 → Bool) (hi : i = k0) :
        face bl (⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
                  p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
                    have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
                    constructor <;> split_ifs <;> linarith⟩ : I) =
        (1 - p j0) * face bl (if g i (Function.update b j0 false) then (1 : I) else 0) +
        p j0 * face bl (if g i (Function.update b j0 true) then (1 : I) else 0) := by
      cases bl <;> cases g i (Function.update b j0 false) <;> cases g i (Function.update b j0 true) <;>
        simp [face]
    let fB (i : Fin 5) (b : Fin 6 → Bool) : ℝ := face bl (if g i b then (1 : I) else 0)
    have hlhs_f : eval6 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                                    else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
        ∑ b : Fin 6 → Bool, mu6 p b * ∏ i : Fin 5, fB i b := by
      unfold eval6; apply Finset.sum_congr rfl; intro b _; congr 1
      rw [Fin.prod_univ_five]; dsimp only [fB]
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte] <;>
        cases g 0 b <;> cases g 1 b <;> cases g 2 b <;> cases g 3 b <;> cases g 4 b <;> norm_num
    rw [hlhs_f]
    -- Group both sums over `b_rest : {j // j ≠ j0} → Bool`!
    let eS : (Bool × ({j : Fin 6 // j ≠ j0} → Bool)) ≃ (Fin 6 → Bool) :=
      { toFun := fun ⟨b0, br⟩ j => if h : j = j0 then b0 else br ⟨j, h⟩
        invFun := fun b => (b j0, fun j => b j.1)
        left_inv := fun ⟨b0, br⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩; simp [hj]
        right_inv := fun b => funext fun j => by
          by_cases h : j = j0
          · subst j; simp
          · simp [h] }
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    let bF := eS (false, br); let bT := eS (true, br)
    have hupdF (x : Bool) : Function.update (eS (x, br)) j0 false = bF := funext fun j => by
      by_cases h : j = j0 <;> simp [h, bF, eS]
    have hupdT (x : Bool) : Function.update (eS (x, br)) j0 true = bT := funext fun j => by
      by_cases h : j = j0 <;> simp [h, bT, eS]
    have hmu_split (x : Bool) :
        mu6 p (eS (x, br)) = (if x then p j0 else 1 - p j0) *
          ∏ j : {j : Fin 6 // j ≠ j0}, (if br j then p j.1 else 1 - p j.1) := by
      unfold mu6
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if eS (x, br) j then p j else 1 - p j) (Finset.mem_univ j0)]
      congr 1
      · simp [eS]
      · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
        let eErase : {j : Fin 6 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
          { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eErase]
        apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eErase, eS, hj]
    have hprod_split (x : Bool) (y : Bool) :
        (∏ i : Fin 5, fB i (Function.update (eS (x, br)) j0 y)) =
        fB k0 (if y then bT else bF) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      · cases y <;> simp [hupdF, hupdT]
      · apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
        dsimp only [fB]
        rw [hgi_const i hne (Function.update (eS (x, br)) j0 y)]
        have : Function.update (Function.update (eS (x, br)) j0 y) j0 false = bF := by
          rw [Function.update_idem, hupdF]
        rw [this]
    have hL_eq (x : Bool) :
        ∏ i : Fin 5, fB i (eS (x, br)) = fB k0 (if x then bT else bF) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      have : eS (x, br) = Function.update (eS (x, br)) j0 x := funext fun j => by
        by_cases h : j = j0 <;> simp [h, eS]
      rw [this]; exact hprod_split x x
    have hR_eq (x : Bool) :
        (∏ i : Fin 5, face bl (if i = k0 then
          ⟨(1 - p j0) * (if g i (Function.update (eS (x, br)) j0 false) then 1 else 0) +
            p j0 * (if g i (Function.update (eS (x, br)) j0 true) then 1 else 0), by
              have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
              constructor <;> split_ifs <;> linarith⟩
          else (if g i (Function.update (eS (x, br)) j0 false) then (1 : I) else 0))) =
        ((1 - p j0) * fB k0 bF + p j0 * fB k0 bT) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      · rw [if_pos rfl, hface_aff k0 _ rfl, hupdF, hupdT]
      · apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
        rw [if_neg hne, hupdF]
    rw [hmu_split false, hmu_split true, hL_eq false, hL_eq true, hR_eq false, hR_eq true]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  refine ⟨q', t', ht', hcard5, ?_, ?_⟩
  · have h1 := havg_eq true; simp only [↓reduceIte] at h1; rw [h1]; simpa [BinaryReduction.Rigidity.allProb, face] using hH'
  · have h1 := havg_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at h1; rw [h1]; simpa [BinaryReduction.Rigidity.allProb, face] using hT'

end
end OMA.S_matching_pennies_pairwise_shared_dice.SixEdge
