import NoTwoOnes
import FluxSlopeLogCost

/-!
# Unconditional `v = 1` Closure inside Merged `R1.H2.R2.H1` (`two_one_from_rigidity`)

Proves that any `v = 1` ray function `r` satisfying the residue-rigidity bundle of
`OMA.R_oeis_a286297_R1_H2_R2.H1` (`c ≥ 1`, `d > 0`, `hstep`, `hUY`, `hMY`, `|F n - q0 * n| ≤ K`
with `1 ≤ q0`) is **unconditionally impossible (`False`)**, without needing `mc` or `me`!

Mechanism:
1. By `nonpositive_one_Y`, `h₀(i) = r i - i` is an exact bijection `U₀ → ℕ₊` on `U₀(i) ↔ i < r i`.
2. Since `U` (`c_i < c`) differs from `U₀` (`c_i < 0`) on at most `C = c.toNat` indices,
   `Hsum_agree_eventually` + `Hsum_shift_pred` transfer `periodic_hinge_sum` from `(U, Y, d)`
   to `(U₀, Y₀, d + 2 * C)`, and `card_agree_eventually` + `card_shift_pred` transfer `hUY, hMY`
   to `(U₀, M₀, Y₀)`.
3. `flux_eq_Hsum_diff` + `Hsum_linear_interp` + `|F n - q0 * n| ≤ K` give exact `hflux` on `U₀`.
4. `bootstrap_analytic_core` + `l1_log_lower_from_bootstrap` + `NoTwoOnes` (`C = 0`, `K_pos = 0`)
   derive `False`!
-/

namespace OMA.NoTwoOnesRigidity
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open OMA.NoTwoOnes
open OMA.FluxSlopeLogCost
open scoped Classical

section Sec_ShiftTransfer

lemma Hsum_agree_eventually (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (H_eq : ℕ) (h : ∀ x ≥ H_eq, P x ↔ Q x) :
    ∃ (α B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |Hsum P t - Hsum Q t - α * t| ≤ B := by
  let α : ℝ := (((range H_eq).filter P).card : ℝ) - (((range H_eq).filter Q).card : ℝ)
  let B : ℝ := 2 * (H_eq : ℝ) * ((H_eq : ℝ) + 1) + |α| * (H_eq : ℝ) + 2 * (H_eq : ℝ) ^ 2 + 1
  refine ⟨α, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  by_cases hts : t ≤ (H_eq : ℝ)
  · have hP1 := Hsum_nonneg P ht
    have hP2 := Hsum_le_sq P ht
    have hQ1 := Hsum_nonneg Q ht
    have hQ2 := Hsum_le_sq Q ht
    have h1 : t * (t + 1) ≤ (H_eq : ℝ) * ((H_eq : ℝ) + 1) := by nlinarith
    have h2 : |α * t| ≤ |α| * (H_eq : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left hts (abs_nonneg α)
    have h3 : |Hsum P t - Hsum Q t| ≤ (H_eq : ℝ) * ((H_eq : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    have htri := abs_sub (Hsum P t - Hsum Q t) (α * t)
    dsimp [B]; linarith [sq_nonneg (H_eq : ℝ)]
  · push Not at hts
    let N : ℕ := ⌊t⌋₊ + 1
    have hN : ⌊t⌋₊ < N := by dsimp [N]; omega
    have hHN : H_eq ≤ N := by
      have : H_eq ≤ ⌊t⌋₊ := Nat.le_floor hts.le
      dsimp [N]; omega
    rw [Hsum_eq_sum_range_max P ht hN, Hsum_eq_sum_range_max Q ht hN]
    have hsplit (R : ℕ → Prop) [DecidablePred R] :
        ∑ x ∈ (range N).filter R, max 0 (t - (x : ℝ)) =
          (∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ))) +
          (∑ x ∈ (Ico H_eq N).filter R, max 0 (t - (x : ℝ))) := by
      have hu : (range N).filter R = (range H_eq).filter R ∪ (Ico H_eq N).filter R := by
        ext x; simp only [mem_filter, mem_range, mem_union, mem_Ico]
        by_cases hR : R x
        · simp [hR]; omega
        · simp [hR]
      have hd : Disjoint ((range H_eq).filter R) ((Ico H_eq N).filter R) := by
        rw [disjoint_left]; intro x h1 h2
        have := mem_range.mp (mem_filter.mp h1).1
        have := (mem_Ico.mp (mem_filter.mp h2).1).1
        omega
      rw [hu, sum_union hd]
    rw [hsplit P, hsplit Q]
    have htail : (Ico H_eq N).filter P = (Ico H_eq N).filter Q := by
      ext x; simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨hx, (h x hx.1).mp hpx⟩
      · rintro ⟨hx, hqx⟩; exact ⟨hx, (h x hx.1).mpr hqx⟩
    rw [htail]
    have hlin (R : ℕ → Prop) [DecidablePred R] :
        ∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ)) =
          (((range H_eq).filter R).card : ℝ) * t - ∑ x ∈ (range H_eq).filter R, (x : ℝ) := by
      have heq : ∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ)) =
          ∑ x ∈ (range H_eq).filter R, (t - (x : ℝ)) := by
        apply sum_congr rfl; intro x hx
        have hxr : (x : ℝ) ≤ (H_eq : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
        exact max_eq_right (by linarith)
      rw [heq, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hlin P, hlin Q]
    have hbd (R : ℕ → Prop) [DecidablePred R] :
        0 ≤ ∑ x ∈ (range H_eq).filter R, (x : ℝ) ∧
        ∑ x ∈ (range H_eq).filter R, (x : ℝ) ≤ (H_eq : ℝ) ^ 2 := by
      constructor
      · exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      · calc ∑ x ∈ (range H_eq).filter R, (x : ℝ)
            ≤ ∑ _x ∈ (range H_eq).filter R, (H_eq : ℝ) :=
              sum_le_sum (fun x hx => by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le)
          _ = (((range H_eq).filter R).card : ℝ) * (H_eq : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (H_eq : ℝ) * (H_eq : ℝ) := by
              have hc : ((range H_eq).filter R).card ≤ H_eq :=
                (card_le_card (filter_subset _ _)).trans (by rw [card_range])
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
          _ = (H_eq : ℝ) ^ 2 := by ring
    have hP := hbd P; have hQ := hbd Q
    have hdiff : (((range H_eq).filter P).card : ℝ) * t - ∑ x ∈ (range H_eq).filter P, (x : ℝ) +
        ∑ x ∈ (Ico H_eq N).filter Q, max 0 (t - (x : ℝ)) -
        ((((range H_eq).filter Q).card : ℝ) * t - ∑ x ∈ (range H_eq).filter Q, (x : ℝ) +
        ∑ x ∈ (Ico H_eq N).filter Q, max 0 (t - (x : ℝ))) - α * t =
        (∑ x ∈ (range H_eq).filter Q, (x : ℝ)) - (∑ x ∈ (range H_eq).filter P, (x : ℝ)) := by
      dsimp [α]; ring
    rw [hdiff, abs_le]
    dsimp [B]
    have h1 : 0 ≤ 2 * (H_eq : ℝ) * ((H_eq : ℝ) + 1) + |α| * (H_eq : ℝ) := by positivity
    constructor <;> nlinarith [hP.1, hP.2, hQ.1, hQ.2, h1, sq_nonneg (H_eq : ℝ)]

lemma Hsum_shift_pred (Y : ℕ → Prop) [DecidablePred Y] (a : ℕ) :
    ∃ (α B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      |Hsum (fun y => Y (y + a)) t - Hsum Y (t + (a : ℝ)) - α * t| ≤ B := by
  let α : ℝ := -(((range a).filter Y).card : ℝ)
  let B : ℝ := (a : ℝ) ^ 2 + 1
  refine ⟨α, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  let N : ℕ := ⌊t⌋₊ + 1
  have hN1 : ⌊t⌋₊ < N := by dsimp [N]; omega
  have hN2 : ⌊t + (a : ℝ)⌋₊ < N + a := by
    have hlt : t + (a : ℝ) < ((N + a : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one t
      dsimp [N]; push_cast; linarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  rw [Hsum_eq_sum_range_max (fun y => Y (y + a)) ht hN1,
      Hsum_eq_sum_range_max Y (by positivity) hN2]
  have hu : (range (N + a)).filter Y = (range a).filter Y ∪ (Ico a (N + a)).filter Y := by
    ext x; simp only [mem_filter, mem_range, mem_union, mem_Ico]
    by_cases hY : Y x
    · simp [hY]; omega
    · simp [hY]
  have hd : Disjoint ((range a).filter Y) ((Ico a (N + a)).filter Y) := by
    rw [disjoint_left]; intro x h1 h2
    have := mem_range.mp (mem_filter.mp h1).1
    have := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  rw [hu, sum_union hd]
  have hbij : ∑ x ∈ (Ico a (N + a)).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
      ∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ)) := by
    have himg : ((range N).filter (fun y => Y (y + a))).image (fun y => y + a) =
        (Ico a (N + a)).filter Y := by
      ext x; simp only [mem_image, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hy2⟩
      · rintro ⟨⟨hx1, hx2⟩, hxY⟩; exact ⟨x - a, ⟨by omega, by rwa [Nat.sub_add_cancel hx1]⟩, Nat.sub_add_cancel hx1⟩
    rw [← himg, sum_image (fun y1 _ y2 _ h => by omega)]
    apply sum_congr rfl; intro y _; push_cast; ring_nf
  rw [hbij]
  have hhead : ∑ x ∈ (range a).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
      (((range a).filter Y).card : ℝ) * t + ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) := by
    have heq : ∑ x ∈ (range a).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
        ∑ x ∈ (range a).filter Y, (t + ((a : ℝ) - (x : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxa : (x : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
      rw [max_eq_right (by linarith)]; ring
    rw [heq, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hhead]
  have hrem_nn : 0 ≤ ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) :=
    sum_nonneg (fun x hx => by
      have : (x : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
      linarith)
  have hrem_ub : ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) ≤ (a : ℝ) ^ 2 := by
    calc ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ))
        ≤ ∑ _x ∈ (range a).filter Y, (a : ℝ) :=
          sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
      _ = (((range a).filter Y).card : ℝ) * (a : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (a : ℝ) := by
          have hc : ((range a).filter Y).card ≤ a :=
            (card_le_card (filter_subset _ _)).trans (by rw [card_range])
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
      _ = (a : ℝ) ^ 2 := by ring
  have hrew : (∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ))) -
      ((((range a).filter Y).card : ℝ) * t + ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) +
      ∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ))) - α * t =
      - ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) := by
    dsimp [α]; ring
  rw [hrew, abs_neg, abs_of_nonneg hrem_nn]
  dsimp [B]; linarith

lemma card_agree_eventually (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (H_eq : ℕ) (h : ∀ x ≥ H_eq, P x ↔ Q x) (N : ℕ) :
    |(((range N).filter P).card : ℤ) - (((range N).filter Q).card : ℤ)| ≤ (H_eq : ℤ) := by
  have h1 : ((range N).filter P).card ≤ ((range N).filter Q).card + H_eq := by
    have hsub : (range N).filter P ⊆ (range N).filter Q ∪ range H_eq := by
      intro x hx
      obtain ⟨hxN, hxP⟩ := mem_filter.mp hx
      by_cases hlt : x < H_eq
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨hxN, (h x (by omega)).mp hxP⟩)
    calc ((range N).filter P).card ≤ ((range N).filter Q ∪ range H_eq).card := card_le_card hsub
      _ ≤ ((range N).filter Q).card + (range H_eq).card := card_union_le _ _
      _ = ((range N).filter Q).card + H_eq := by rw [card_range]
  have h2 : ((range N).filter Q).card ≤ ((range N).filter P).card + H_eq := by
    have hsub : (range N).filter Q ⊆ (range N).filter P ∪ range H_eq := by
      intro x hx
      obtain ⟨hxN, hxQ⟩ := mem_filter.mp hx
      by_cases hlt : x < H_eq
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨hxN, (h x (by omega)).mpr hxQ⟩)
    calc ((range N).filter Q).card ≤ ((range N).filter P ∪ range H_eq).card := card_le_card hsub
      _ ≤ ((range N).filter P).card + (range H_eq).card := card_union_le _ _
      _ = ((range N).filter P).card + H_eq := by rw [card_range]
  rw [abs_le]; constructor <;> omega

lemma card_shift_pred (Y : ℕ → Prop) [DecidablePred Y] (a N : ℕ) :
    |(((range N).filter (fun y => Y (y + a))).card : ℤ) - (((range N).filter Y).card : ℤ)| ≤ (a : ℤ) := by
  have hbij : ((range N).filter (fun y => Y (y + a))).card = ((Ico a (N + a)).filter Y).card := by
    have himg : ((range N).filter (fun y => Y (y + a))).image (fun y => y + a) =
        (Ico a (N + a)).filter Y := by
      ext x; simp only [mem_image, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hy2⟩
      · rintro ⟨⟨hx1, hx2⟩, hxY⟩; exact ⟨x - a, ⟨by omega, by rwa [Nat.sub_add_cancel hx1]⟩, Nat.sub_add_cancel hx1⟩
    rw [← himg, card_image_of_injective _ (fun y1 y2 h => by omega)]
  rw [hbij]
  have h1 : ((Ico a (N + a)).filter Y).card ≤ ((range N).filter Y).card + a := by
    have hsub : (Ico a (N + a)).filter Y ⊆ (range N).filter Y ∪ Ico N (N + a) := by
      intro x hx
      obtain ⟨hxI, hxY⟩ := mem_filter.mp hx
      have hx1 := (mem_Ico.mp hxI).1; have hx2 := (mem_Ico.mp hxI).2
      by_cases hlt : x < N
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hxY⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hx2⟩)
    calc ((Ico a (N + a)).filter Y).card ≤ ((range N).filter Y ∪ Ico N (N + a)).card := card_le_card hsub
      _ ≤ ((range N).filter Y).card + (Ico N (N + a)).card := card_union_le _ _
      _ = ((range N).filter Y).card + a := by rw [Nat.card_Ico]; omega
  have h2 : ((range N).filter Y).card ≤ ((Ico a (N + a)).filter Y).card + a := by
    have hsub : (range N).filter Y ⊆ (Ico a (N + a)).filter Y ∪ range a := by
      intro x hx
      obtain ⟨hxN, hxY⟩ := mem_filter.mp hx
      have hxn := mem_range.mp hxN
      by_cases hlt : x < a
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hxY⟩)
    calc ((range N).filter Y).card ≤ ((Ico a (N + a)).filter Y ∪ range a).card := card_le_card hsub
      _ ≤ ((Ico a (N + a)).filter Y).card + (range a).card := card_union_le _ _
      _ = ((Ico a (N + a)).filter Y).card + a := by rw [card_range]
  rw [abs_le]; constructor <;> omega

end Sec_ShiftTransfer

-- SPLICE_L1_LOWER_HERE

section Sec_TwoOneRigidity

/-- Step A: transfer `hUY, hMY, hstep` from `c ≥ 1` down to the zero-cut `(U₀, M₀, Y₀)`. -/
lemma two_one_rigidity_transfer (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (d H K : ℕ) (s : ℕ → ℕ)
    (hd : 0 < d)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K) :
    let U₀ (i : ℕ) : Prop := i < r i
    let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
    ∃ (K_rig d₀ : ℕ) (μ₀ B_per0 : ℝ), 0 ≤ B_per0 ∧
      (∀ z : ℕ, |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ z : ℕ, |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ t : ℝ, 0 ≤ t → |Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t)| ≤ B_per0) := by
  intro U₀ M₀ Y₀
  let C : ℕ := c.toNat
  let U (i : ℕ) : Prop := i < r i + C
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + i
  have hex_col (t : ℕ) : ∃ B : ℕ, ∀ i : ℕ, r i ≤ i → i - r i = t → i < B ∧ r i < B ∧ 2 * r i - i < B := by
    by_cases h : ∃ i : ℕ, r i ≤ i ∧ i - r i = t
    · obtain ⟨i₀, hi0_le, hi0_eq⟩ := h
      refine ⟨max i₀ (max (r i₀) (2 * r i₀ - i₀)) + 1, fun i hle heq => ?_⟩
      have hi_eq : i = i₀ := projection_inj_Y r hr i i₀ (Or.inl (by omega))
      subst hi_eq; omega
    · exact ⟨0, fun i hle heq => False.elim (h ⟨i, hle, heq⟩)⟩
  choose B_col hB_col using hex_col
  let H_fin : ℕ := (range C).sup B_col + 1
  have hU_agree (i : ℕ) (hi : H_fin ≤ i) : U i ↔ U₀ i := by
    dsimp [U, U₀]; constructor
    · intro hlt
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).1
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      dsimp [H_fin] at hi; omega
    · intro hlt; omega
  have hM_agree (x : ℕ) (hx : H_fin ≤ x) : M (x + C) ↔ M₀ x := by
    dsimp [M, M₀, U, U₀]; constructor
    · rintro ⟨i, hlt, heq⟩
      refine ⟨i, ?_, by omega⟩
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).2.1
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      dsimp [H_fin] at hx; omega
    · rintro ⟨i, hlt, heq⟩; exact ⟨i, by omega, by omega⟩
  have hY_agree (x : ℕ) (hx : H_fin ≤ x) : Y (x + 2 * C) ↔ Y₀ x := by
    dsimp [Y, Y₀, U, U₀]; constructor
    · rintro ⟨i, hlt, heq⟩
      refine ⟨i, ?_, by omega⟩
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).2.2
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      have := (hr i).1
      dsimp [H_fin] at hx; omega
    · rintro ⟨i, hlt, heq⟩; exact ⟨i, by omega, by omega⟩
  let K_rig : ℕ := K + 3 * H_fin + 6 * C
  have hUY_rig (z : ℕ) : |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig := by
    have h1 := hUY z
    have h2 := card_agree_eventually U U₀ H_fin hU_agree z
    have h3 := card_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree z
    have h4 := card_shift_pred Y (2 * C) z
    have h1' : |(((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - z| ≤ K := by
      simpa [U, Y, C] using h1
    rw [abs_le] at h1' h2 h3 h4 ⊢
    dsimp [K_rig]; constructor <;> omega
  have hMY_rig (z : ℕ) : |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig := by
    have h1 := hMY z
    have h2 := card_agree_eventually (fun x => M (x + C)) M₀ H_fin hM_agree z
    have h3 := card_shift_pred M C z
    have h4 := card_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree z
    have h5 := card_shift_pred Y (2 * C) z
    have h1' : |(((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - z| ≤ K := by
      simpa [M, Y, U, C] using h1
    rw [abs_le] at h1' h2 h3 h4 h5 ⊢
    dsimp [K_rig]; constructor <;> omega
  obtain ⟨μ, B_per, hBper_nn, hper_UY⟩ := periodic_hinge_sum U Y H d hd s hs_per hS_eq (by simpa [U, Y, C] using hstep)
  obtain ⟨α_U, B_U, hBU_nn, hAU⟩ := Hsum_agree_eventually U U₀ H_fin hU_agree
  obtain ⟨α_Y1, B_Y1, hBY1_nn, hAY1⟩ := Hsum_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree
  obtain ⟨α_Y2, B_Y2, hBY2_nn, hAY2⟩ := Hsum_shift_pred Y (2 * C)
  let d₀ : ℕ := d + 2 * C
  let μ₀ : ℝ := μ + 2 * (C : ℝ) - α_U - α_Y1 + α_Y2
  let B_per0 : ℝ := B_per + B_U + B_Y1 + B_Y2 + 2 * (C : ℝ) ^ 2 + |μ| * (2 * (C : ℝ)) + |α_U| * (d₀ : ℝ) + 1
  have hper₀ (t : ℝ) (ht : 0 ≤ t) :
      |Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t)| ≤ B_per0 := by
    have htC : 0 ≤ t + (2 * C : ℕ) := by positivity
    have h1 := hper_UY (t + ((2 * C : ℕ) : ℝ)) htC
    have h2 := hAU (t + (d₀ : ℝ)) (by positivity)
    have h3 := hAY1 t ht
    have h4 := hAY2 t ht
    have harg : t + ((2 * C : ℕ) : ℝ) + (d : ℝ) = t + (d₀ : ℝ) := by dsimp [d₀]; push_cast; ring
    rw [harg] at h1
    have hquad : (t + ((2 * C : ℕ) : ℝ)) ^ 2 / 2 + μ * (t + ((2 * C : ℕ) : ℝ)) =
        t ^ 2 / 2 + (μ + 2 * (C : ℝ)) * t + (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ))) := by
      push_cast; ring
    rw [hquad] at h1
    have hrew : Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t) =
        (Hsum U (t + (d₀ : ℝ)) + Hsum Y (t + ((2 * C : ℕ) : ℝ)) -
          (t ^ 2 / 2 + (μ + 2 * (C : ℝ)) * t + (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ))))) -
        (Hsum U (t + (d₀ : ℝ)) - Hsum U₀ (t + (d₀ : ℝ)) - α_U * (t + (d₀ : ℝ))) -
        (Hsum (fun x => Y (x + 2 * C)) t - Hsum Y₀ t - α_Y1 * t) +
        (Hsum (fun x => Y (x + 2 * C)) t - Hsum Y (t + ((2 * C : ℕ) : ℝ)) - α_Y2 * t) +
        (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ)) - α_U * (d₀ : ℝ)) := by
      dsimp [μ₀]; ring
    rw [hrew, abs_le]
    have ha1 := abs_le.mp h1; have ha2 := abs_le.mp h2
    have ha3 := abs_le.mp h3; have ha4 := abs_le.mp h4
    have hμb := abs_le.mp (le_of_eq (show |μ * (2 * (C : ℝ))| = |μ| * (2 * (C : ℝ)) by
      rw [abs_mul, abs_of_nonneg (a := 2 * (C : ℝ)) (by positivity)]))
    have hαb := abs_le.mp (le_of_eq (show |α_U * (d₀ : ℝ)| = |α_U| * (d₀ : ℝ) by
      rw [abs_mul, abs_of_nonneg (a := (d₀ : ℝ)) (Nat.cast_nonneg _)]))
    have hC2 : 0 ≤ (C : ℝ) ^ 2 := sq_nonneg (C : ℝ)
    dsimp [B_per0]
    constructor <;> linarith only [ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4.1, ha4.2, hμb.1, hμb.2, hαb.1, hαb.2, hC2]
  exact ⟨K_rig, d₀, μ₀, B_per0, by dsimp [B_per0]; positivity, hUY_rig, hMY_rig, hper₀⟩

/-- Helper: transfer `H2R2.H1`'s `v = 1` rigidity bundle from `c ≥ 1` down to the zero-cut
`(U₀, M₀, Y₀, h₀)` and run `bootstrap_analytic_core`. -/
lemma two_one_rigidity_bootstrap (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (d H K : ℕ) (s : ℕ → ℕ) (q0 : ℤ)
    (hd : 0 < d) (hq0 : 1 ≤ q0)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hF : ∀ n : ℕ, |((∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0) : ℤ) - q0 * n| ≤ K) :
    let U₀ (i : ℕ) : Prop := i < r i
    let h₀ (i : ℕ) : ℕ := r i - i
    let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
    ∃ (invJ : ℕ → ℕ) (K_rig : ℕ) (K_A K_B C_e' C_S : ℝ),
      0 ≤ K_A ∧ 0 ≤ K_B ∧ 0 ≤ C_e' ∧ 0 ≤ C_S ∧
      (∀ k, 1 ≤ k → U₀ (invJ k) ∧ h₀ (invJ k) = k) ∧
      (∀ z : ℕ, |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ z : ℕ, |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ n : ℕ, |(((range n).filter U₀).card : ℝ) - (n : ℝ) / s2| ≤ C_e' * Real.sqrt ((n : ℝ) + 1)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
        (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) ∧
        (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) ≤ K_B * (t + 1) ∧
        |(∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) +
          (∑ i ∈ (range N).filter U₀, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (h₀ i : ℝ))) +
          2 * (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) -
          (∑ i ∈ (range N).filter U₀, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (h₀ i : ℝ))) -
          s2 * ((q0 : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1)) := by
  intro U₀ h₀ M₀ Y₀
  -- Step 1: `h₀ : U₀ → ℕ₊` is an exact bijection by `nonpositive_one_Y`
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U₀, h₀] at h1 h2 heq; omega))
  have hinv_ex (k : ℕ) : ∃ i, 1 ≤ k → U₀ i ∧ h₀ i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hkn, hV⟩ := nonpositive_one_Y (-(k : ℤ)) (by omega)
      have hkn' : k ≤ n := by have := abs_le.mp hkn; omega
      let i := n - k
      have hi_le : i ≤ 2 * n := by dsimp [i]; omega
      have ha_eq : a (n * n + i) = 1 := by
        unfold V at hV
        have heq : ((n : ℤ) ^ 2 + (n : ℤ) + -(k : ℤ)).toNat = n * n + i := by
          dsimp [i]; rw [sq]; omega
        rwa [heq] at hV
      have hr_eq : r i = n := actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      exact ⟨i, fun _ => ⟨by dsimp [U₀]; omega, by dsimp [h₀]; omega⟩⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose invJ hinvJ using hinv_ex
  have hM_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + h₀ i₁ = i₂ + h₀ i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U₀, h₀] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M₀ x ↔ ∃ i, U₀ i ∧ i + h₀ i = x := by
    dsimp [M₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  have hY_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + 2 * h₀ i₁ = i₂ + 2 * h₀ i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U₀, h₀] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y₀ x ↔ ∃ i, U₀ i ∧ i + 2 * h₀ i = x := by
    dsimp [Y₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  obtain ⟨K_rig, d₀, μ₀, B_per0, hBper0_nn, hUY_rig, hMY_rig, hper₀⟩ :=
    two_one_rigidity_transfer r hr c d H K s hd hs_per hS_eq hstep hUY hMY
  have hflux₀ (t : ℝ) (ht : 0 ≤ t) :
      |Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t - (q0 : ℝ) * t| ≤ (K : ℝ) := by
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hU := Hsum_linear_interp U₀ ht
    have hM := Hsum_linear_interp M₀ ht
    have hY := Hsum_linear_interp Y₀ ht
    have hEn := flux_eq_Hsum_diff r hr n
    have hEn1 := flux_eq_Hsum_diff r hr (n + 1)
    have hFn : |(Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) - (q0 : ℝ) * (n : ℝ)| ≤ (K : ℝ) := by
      rw [hEn]; exact_mod_cast hF n
    have hFn1 : |(Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) -
        (q0 : ℝ) * ((n + 1 : ℕ) : ℝ)| ≤ (K : ℝ) := by
      rw [hEn1]; exact_mod_cast hF (n + 1)
    have hrew : Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t - (q0 : ℝ) * t =
        (1 - θ) * ((Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) - (q0 : ℝ) * (n : ℝ)) +
        θ * ((Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) -
          (q0 : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; dsimp [θ]; push_cast; ring
    rw [hrew, abs_le]
    have ha := abs_le.mp hFn; have hb := abs_le.mp hFn1
    constructor <;> nlinarith
  let CA (t : ℝ) : ℝ :=
    if 0 ≤ t then
      ∑ i ∈ (range (max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1))).filter U₀,
        tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))
    else 0
  let CB (t : ℝ) : ℝ :=
    if 0 ≤ t then
      ∑ i ∈ (range (max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1))).filter U₀,
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))
    else 0
  have hCA_nn (t : ℝ) : 0 ≤ CA t := by
    dsimp [CA]; split_ifs
    · exact sum_nonneg (fun _ _ => tri_nonneg _ _)
    · exact le_rfl
  have hCB_nn (t : ℝ) : 0 ≤ CB t := by
    dsimp [CB]; split_ifs
    · exact sum_nonneg (fun _ _ => tri_nonneg _ _)
    · exact le_rfl
  have hCA_id (t : ℝ) (ht : 0 ≤ t) : CA t = Hsum U₀ (v0 * t) + FJ (u0 * t) - Hsum M₀ t := by
    dsimp [CA]; rw [if_pos ht]
    exact CA_sum_identity U₀ M₀ h₀ invJ hh_pos hh_inj hinvJ hM_inj hM_iff ht le_rfl
  have hCB_id (t : ℝ) (ht : 0 ≤ t) : CB t = Hsum U₀ (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y₀ t := by
    dsimp [CB]; rw [if_pos ht]
    exact CB_sum_identity U₀ Y₀ h₀ invJ hh_pos hh_inj hinvJ hY_inj hY_iff ht le_rfl
  obtain ⟨K_A, K_B, _K_D, C_e, C_S, hKA_nn, hKB_nn, _hKD_nn, hCe_nn, hCS_nn, hboot_S, hboot_D⟩ :=
    bootstrap_analytic_core U₀ M₀ Y₀ CA CB d₀ q0 hq0 (K : ℝ) μ₀ B_per0 (Nat.cast_nonneg K)
      hBper0_nn hCA_nn hCB_nn hCA_id hCB_id hflux₀ hper₀
  have hCA_eq_any (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) = CA t := by
    rw [hCA_id t ht]; exact CA_sum_identity U₀ M₀ h₀ invJ hh_pos hh_inj hinvJ hM_inj hM_iff ht hN
  have hCB_eq_any (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) = CB t := by
    rw [hCB_id t ht]; exact CB_sum_identity U₀ Y₀ h₀ invJ hh_pos hh_inj hinvJ hY_inj hY_iff ht hN
  have hS_bd (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) ∧
      (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) ≤ K_B * (t + 1) ∧
      |(∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) +
        (∑ i ∈ (range N).filter U₀, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (h₀ i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) -
        (∑ i ∈ (range N).filter U₀, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (h₀ i : ℝ))) -
        s2 * ((q0 : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1) := by
    have hu_t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht
    have hv_t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht
    have hfl_u : ⌊u0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (mul_le_of_le_one_left ht u0_lt_one.le)
    have hfl_v : ⌊v0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (mul_le_of_le_one_left ht v0_lt_one.le)
    have hNu : max (⌊u0 * t⌋₊ + 1) ((Icc 1 (⌊u0 * t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hs := Finset.sup_mono (f := invJ) (Icc_subset_Icc_right (a := 1) (by omega : ⌊u0 * t⌋₊ + 1 ≤ ⌊t⌋₊ + 1))
      exact le_trans (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))) hN
    have hNv : max (⌊v0 * t⌋₊ + 1) ((Icc 1 (⌊v0 * t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hs := Finset.sup_mono (f := invJ) (Icc_subset_Icc_right (a := 1) (by omega : ⌊v0 * t⌋₊ + 1 ≤ ⌊t⌋₊ + 1))
      exact le_trans (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))) hN
    rw [hCA_eq_any t ht N hN, hCB_eq_any t ht N hN, hCA_eq_any (u0 * t) hu_t N hNu, hCB_eq_any (v0 * t) hv_t N hNv]
    exact hboot_S t ht
  have hdiscrU (n : ℕ) : |(((range n).filter U₀).card : ℝ) - (n : ℝ) / s2| ≤ (C_e + 2) * Real.sqrt ((n : ℝ) + 1) := by
    have h1 := (hboot_D (n : ℝ) (Nat.cast_nonneg n)).2
    rw [Nat.floor_natCast] at h1
    have hcard : (((range (n + 1)).filter U₀).card : ℝ) =
        (((range n).filter U₀).card : ℝ) + (if U₀ n then (1 : ℝ) else 0) := by
      rw [range_add_one, filter_insert]; split_ifs
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    rw [hcard] at h1
    have hrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hab := abs_le.mp h1
    rw [abs_le]
    split_ifs at hab <;> constructor <;> nlinarith [hrt1]
  exact ⟨invJ, K_rig, K_A, K_B, C_e + 2, C_S, hKA_nn, hKB_nn, by linarith, hCS_nn,
    hinvJ, hUY_rig, hMY_rig, hdiscrU, hS_bd⟩

/-- **UNCONDITIONAL `v = 1` CLOSURE FOR `H2R2.H1`**:
Any `v = 1` ray function `r` satisfying the residue-rigidity bundle of `R1.H2.R2.H1`
(at any positive cut `c ≥ 1`) is unconditionally impossible, with zero extra hypotheses. -/
theorem two_one_from_rigidity (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (_hc1 : 1 ≤ c) (d H K : ℕ) (s : ℕ → ℕ) (q0 : ℤ)
    (hd : 0 < d) (hq0 : 1 ≤ q0)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hF : ∀ n : ℕ, |((∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0) : ℤ) - q0 * n| ≤ K) :
    False := by
  let U₀ (i : ℕ) : Prop := i < r i
  let h₀ (i : ℕ) : ℕ := r i - i
  let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
  let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
  obtain ⟨invJ, K_rig, K_A, K_B, C_e', C_S, hKA_nn, _hKB_nn, hCe'_nn, hCS_nn,
      hinvJ, hUY_rig, hMY_rig, hdiscrU, hS_bd⟩ :=
    two_one_rigidity_bootstrap r hr c d H K s q0 hd hq0 hs_per hS_eq hstep hUY hMY hF
  -- Step 5: Run `NoTwoOnes` energy absorption at `C = 0` (`U₀, M₀, Y₀`) to get linear `L¹` deviation!
  obtain ⟨x, hx_mono, hx_U, hx_surj, _hUcnt_x, hx_approx⟩ := two_one_enum U₀ C_e' hCe'_nn hdiscrU
  let C_x : ℝ := s2 * C_e' * (2 + 2 * C_e')
  have hCx_nn : 0 ≤ C_x := by dsimp [C_x]; have := s2_pos; positivity
  have hCA_bd (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) :=
    (hS_bd t ht N hN).1
  have hholes := two_one_holes_bound U₀ h₀ invJ x K_A C_x hKA_nn hinvJ hx_mono hx_surj hx_approx hCA_bd
  have hx_U0 : ∀ k, x k < r (x k) + 0 := fun k => by simpa [U₀] using hx_U k
  have hx_surj0 : ∀ i, i < r i + 0 → ∃ k, x k = i := fun i hi => hx_surj i (by simpa [U₀] using hi)
  have hinvJ0 : ∀ k, 1 ≤ k → invJ k < r (invJ k) + 0 ∧ r (invJ k) + 0 - invJ k = k := fun k hk => by
    simpa [U₀, h₀] using hinvJ k hk
  obtain ⟨C_2, hC2_pos, hj_ub⟩ := two_one_j_upper r hr 0 x K_A C_x hKA_nn hCx_nn hx_mono hx_U0 hx_surj0 hholes
  let H_10 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 10 : ℝ)⌉₊
  let H_4 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 4 : ℝ)⌉₊
  let X_pos : ℕ := (Icc 1 0).sup invJ
  let K_pos : ℝ := ((0 : ℕ) : ℝ) * (X_pos : ℝ) * ((X_pos : ℝ) + 1)
  have hKpos_nn : 0 ≤ K_pos := by dsimp [K_pos]; positivity
  let N₀ : ℕ := max 1000
    (⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ + 10)
  have hN0_props := two_one_N0_props x C_x C_2 H_10 H_4 hCx_nn hC2_pos hx_approx
  let C_lin : ℝ := 500 + 2 * K_pos + 100 * (K_rig : ℝ) ^ 2 + 50 * ((H_10 : ℝ) + 4) ^ 2
  have hClin_pos : 0 < C_lin := by dsimp [C_lin]; positivity
  have hmain_energy (N : ℕ) (hN : N₀ ≤ N) :
      let jx : Fin N → ℕ := fun a => r (x a.val) + 0 - x a.val
      let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
      let InvN : ℕ := ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R_N b < R_N a then 1 else 0
      W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤ 3 * C_lin * (N : ℝ) ∧
      (InvN : ℝ) ≤ C_lin * (N : ℝ) := by
    intro jx R_N InvN
    have hN1000 : 1000 ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    obtain ⟨hN_10, _, hx_ub, hcomb_rt, hH10_sm, _⟩ := hN0_props N hN
    have hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, jx a ≠ h)).card ≤ H_10 := by
      have h1 := hholes N (1 / 10) (by omega) (by norm_num) (by norm_num) hN_10
      exact_mod_cast (h1.trans (Nat.le_ceil _))
    have hW_key := two_one_W_key_bound r hr 0 invJ x hx_mono hx_U0 hx_surj0 hinvJ0 N
    obtain ⟨hM'_ub, hW0_ub⟩ := two_one_W0_ub U₀ x hx_mono hx_U hx_surj N hN1000 hx_ub
    let M' : ℕ := max (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊
    have hW1_lb := two_one_W1_lb r hr 0 invJ x C_x C_2 hCx_nn hC2_pos hx_mono hx_U0 hx_surj0 hinvJ0
      hx_approx hj_ub N M' H_10 hN1000 hM'_ub hN_10 hcomb_rt hH10_sm hHoles10
    have habs_3 := two_one_I1_ge_3I0 U₀ M₀ Y₀ K_rig hUY_rig hMY_rig (M' + 1)
    have hM1 : ((M' + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      push_cast; linarith [hM'_ub, hN1000R]
    have hI0_nn : 0 ≤ ∑ z ∈ range (M' + 1), ((((range z).filter U₀).card : ℝ) - (z : ℝ) / s2) ^ 2 :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    have hInv_nn : (0 : ℝ) ≤ (InvN : ℝ) := Nat.cast_nonneg _
    have hW1_lb' : (81 / 100 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M₀).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
        (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) ≤
        W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) := by
      have hMeq (z : ℕ) : (range z).filter (fun t => ∃ i, i < r i + 0 ∧ r i + 0 = t) = (range z).filter M₀ := by
        ext t; simp [M₀, U₀]
      simpa only [hMeq] using hW1_lb
    exact two_one_absorb_energy
      (W_discr s2 (fun a : Fin N => (x a.val : ℝ)))
      (W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2))
      (∑ z ∈ range (M' + 1), ((((range z).filter U₀).card : ℝ) - (z : ℝ) / s2) ^ 2)
      (∑ z ∈ range (M' + 1), ((((range z).filter M₀).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2)
      (InvN : ℝ) (N : ℝ) K_pos (K_rig : ℝ) (H_10 : ℝ) ((M' + 1 : ℕ) : ℝ)
      hI0_nn hInv_nn hN_pos hKpos_nn hW_key hW0_ub hW1_lb' habs_3 hM1 hN1R
  -- Step 6: Contradict `l1_log_lower_from_bootstrap`!
  obtain ⟨c₁, T₀, hc₁, hlog_lb⟩ := l1_log_lower_from_bootstrap U₀ h₀ invJ q0 K_A K_B C_S hq0 hKA_nn hCS_nn hS_bd
  let B_dev : ℝ := 10 * (Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin)
  have hBdev_nn : 0 ≤ B_dev := by dsimp [B_dev]; positivity
  let L₁ : ℕ := ⌈(1 + B_dev) ^ 2 / c₁⌉₊ + 1
  let T : ℕ := max (max T₀ (2 ^ L₁)) (max N₀ 1000)
  have hT_ge0 : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_ge2 : 2 ^ L₁ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_geN0 : N₀ ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow L₁ 2 (by norm_num)) hT_ge2
    exact_mod_cast this
  let N : ℕ := ((range (10 * T)).filter U₀).card
  have hN_ge_N0 : N₀ ≤ N := by
    have hdis := hdiscrU (10 * T)
    have h1 := (abs_le.mp hdis).1
    obtain ⟨hN_10, _, _, _, _, _⟩ := hN0_props T hT_geN0
    have hCe_le : C_e' * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ (T : ℝ) := by
      have hCx_ge : 2 * C_e' ≤ C_x := by
        dsimp [C_x]
        have h1' : 2 * C_e' ≤ 2 * s2 * C_e' := by nlinarith only [s2_gt, hCe'_nn]
        have h2' : 0 ≤ 2 * s2 * C_e' ^ 2 := by have := s2_pos; positivity
        linarith only [h1', h2']
      have hrt10 : Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * Real.sqrt ((T : ℝ) + 1) := by
        have hsq : ((10 * T : ℕ) : ℝ) + 1 ≤ 16 * ((T : ℝ) + 1) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) T]
        have hle := Real.sqrt_le_sqrt hsq
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hle
        exact hle
      have h1' : C_e' * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * C_e' * Real.sqrt ((T : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hrt10 hCe'_nn
        linarith only [this]
      have h2' : 2 * C_e' * Real.sqrt ((T : ℝ) + 1) ≤ C_x * Real.sqrt ((T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hCx_ge (Real.sqrt_nonneg _)
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      nlinarith only [hN_10, h1', h2', s2_lt, hTnn]
    have hN_R : (T : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      have h10s : (6 : ℝ) * (T : ℝ) ≤ ((10 * T : ℕ) : ℝ) / s2 := by
        rw [le_div_iff₀ s2_pos]; push_cast; nlinarith only [s2_lt, Nat.cast_nonneg (α := ℝ) T]
      linarith only [h1, hCe_le, h10s]
    exact le_trans hT_geN0 (by exact_mod_cast hN_R)
  have hN_le_10T : N ≤ 10 * T :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_range])
  have hset_eq : (range (10 * T)).filter U₀ = (univ : Finset (Fin N)).image (fun a => x a.val) := by
    ext i; simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hi, hUi⟩
      obtain ⟨k, rfl⟩ := hx_surj i hUi
      have hkN : k < N := by
        have hsub : (range (k + 1)).image x ⊆ (range (10 * T)).filter U₀ := by
          intro y hy; obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
          have ha' : a < k + 1 := mem_range.mp ha
          exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (hx_mono.monotone (by omega)) hi), hx_U a⟩
        have hc := card_le_card hsub
        rw [card_image_of_injective _ hx_mono.injective, card_range] at hc
        dsimp [N]; omega
      exact ⟨⟨k, hkN⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨?_, hx_U a.val⟩
      by_contra! hge
      have hsub : (range (10 * T)).filter U₀ ⊆ (range a.val).image x := by
        intro y hy
        obtain ⟨k, rfl⟩ := hx_surj y (mem_filter.mp hy).2
        have h1 : x k < x a.val := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hy).1) hge
        exact mem_image.mpr ⟨k, mem_range.mpr (hx_mono.lt_iff_lt.mp h1), rfl⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hx_mono.injective, card_range] at hc
      have := a.isLt; dsimp [N] at this; omega
  obtain ⟨_, hN2_4, _, _, _, _⟩ := hN0_props (2 * N) (by omega)
  obtain ⟨_, _, _, _, _, hC2_N⟩ := hN0_props N hN_ge_N0
  have hHoles4_le : ((Icc 1 ⌊(1 - (1 / 4 : ℝ)) * ((2 * N : ℕ) : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin (2 * N), r (x a.val) + 0 - x a.val ≠ h)).card ≤ H_4 := by
    have h1 := hholes (2 * N) (1 / 4) (by have : 1000 ≤ N := le_trans (le_max_left _ _) hN_ge_N0; omega)
      (by norm_num) (by norm_num) hN2_4
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hl1 := two_one_l1_from_energy r hr 0 x C_2 C_lin H_4 N hC2_pos hClin_pos hx_mono hx_U0 hj_ub hC2_N
    hHoles4_le (hmain_energy N hN_ge_N0).1 (hmain_energy (2 * N) (by omega)).2
  have hl1_T : ∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2| ≤ B_dev * (T : ℝ) := by
    rw [hset_eq, sum_image (fun a₁ _ a₂ _ h => Fin.ext (hx_mono.injective h))]
    have hNR : (N : ℝ) ≤ 10 * (T : ℝ) := by exact_mod_cast hN_le_10T
    have hcoef_nn : 0 ≤ Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin := by positivity
    dsimp [B_dev, h₀]
    simp only [add_zero] at hl1
    nlinarith only [hl1, hNR, hcoef_nn]
  have hlogT := hlog_lb T hT_ge0
  have hL_ge : L₁ ≤ Nat.log 2 T := by
    have h2 : 1 < (2 : ℕ) := by norm_num
    have h := Nat.log_mono_right (b := 2) hT_ge2
    rwa [Nat.log_pow h2] at h
  have hdiv : (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ) ≤ B_dev :=
    (div_le_iff₀ hT_pos).mpr hl1_T
  have hE_le : (1 + (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ)) ^ 2 ≤
      (1 + B_dev) ^ 2 := by
    have hnn : 0 ≤ (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ) :=
      div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) hT_pos.le
    exact sq_le_sq' (by linarith) (by linarith)
  have hbig : (1 + B_dev) ^ 2 < c₁ * (Nat.log 2 T : ℝ) := by
    have h1 : (1 + B_dev) ^ 2 / c₁ < (L₁ : ℝ) := by
      have hceil := Nat.le_ceil ((1 + B_dev) ^ 2 / c₁)
      dsimp [L₁]; push_cast; linarith
    have h2 : (L₁ : ℝ) ≤ (Nat.log 2 T : ℝ) := by exact_mod_cast hL_ge
    linarith [(div_lt_iff₀ hc₁).mp (lt_of_lt_of_le h1 h2)]
  linarith

end Sec_TwoOneRigidity

end OMA.NoTwoOnesRigidity
