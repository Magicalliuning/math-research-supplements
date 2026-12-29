import TriangleSlackL1
import NoTwoOnesKernel
import NoTwoOnesAlg

/-!
# Unconditional proof that AT MOST ONE column in OEIS A286297 can omit `v = 1`

Combines:
1. `two_omissions_residue_rigidity` (`e_1 = 2 e_0 + O(1)`) and `two_omissions_bootstrap`
   (`CA(t) = O(t)`, `O(√t)` discrepancy, `left_dist_surj`),
2. `nonpos_M_bound` (kernel-verified 72-step BFS 108-offset lost-slot certificate),
3. `W_centered_identity`, `discrete_sum_le_W`, `W_le_discrete_sum`, `footrule_le_two_inv`,
4. `two_omissions_refuted_by_linear_dev` (unconditional `L¹ √(log T)` secant lower bound).

Result: `theorem two_one : ∀ c e : ℤ, c < e → (∃ n, |c| ≤ n ∧ V n c = 1) ∨ (∃ n, |e| ≤ n ∧ V n e = 1)`.
-/

namespace OMA.NoTwoOnes
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open scoped Classical

section Sec_TwoOneHelpers

lemma sq_shift_upper (u c : ℝ) : (u + c) ^ 2 ≤ (11 / 10 : ℝ) * u ^ 2 + 11 * c ^ 2 := by
  have h : 0 ≤ (u - 10 * c) ^ 2 := sq_nonneg _
  linarith

lemma sq_shift_lower (u c : ℝ) : (9 / 10 : ℝ) * u ^ 2 - 9 * c ^ 2 ≤ (u + c) ^ 2 := by
  have h : 0 ≤ (u + 10 * c) ^ 2 := sq_nonneg _
  linarith

lemma sq_absorb_two (e0 e1 B : ℝ) (h : |e1 - 2 * e0| ≤ B) :
    3 * e0 ^ 2 - 3 * B ^ 2 ≤ e1 ^ 2 := by
  have hb : (e1 - 2 * e0) ^ 2 ≤ B ^ 2 := by
    have h0 : 0 ≤ B := le_trans (abs_nonneg _) h
    nlinarith [abs_le.mp h]
  have hid : e1 ^ 2 - (3 * e0 ^ 2 - 3 * (e1 - 2 * e0) ^ 2) = (e0 + 2 * (e1 - 2 * e0)) ^ 2 := by ring
  nlinarith [sq_nonneg (e0 + 2 * (e1 - 2 * e0))]

lemma fin_l1_le_sqrt_l2 {N : ℕ} (u : Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsq : ∑ i : Fin N, (u i) ^ 2 ≤ B ^ 2 * (N : ℝ)) :
    ∑ i : Fin N, |u i| ≤ B * (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hcs : (∑ i : Fin N, |u i|) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (u i) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := fun i => |u i|)
    simp only [card_fin, sq_abs] at h1
    exact h1
  have h2 : (∑ i : Fin N, |u i|) ^ 2 ≤ (B * (N : ℝ)) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hsq hNpos.le
    nlinarith [hcs, h3]
  have hlhs : 0 ≤ ∑ i : Fin N, |u i| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hrhs : 0 ≤ B * (N : ℝ) := mul_nonneg hB hNpos.le
  nlinarith [sq_nonneg (B * (N : ℝ) - ∑ i : Fin N, |u i|)]

lemma x_approx_from_count (C_e : ℝ) (hCe : 0 ≤ C_e) (k x : ℕ)
    (h : |(k : ℝ) - (x : ℝ) / s2| ≤ C_e * Real.sqrt ((x : ℝ) + 1)) :
    |(x : ℝ) - s2 * (k : ℝ)| ≤ (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by
  have hs_pos : 0 < s2 := s2_pos
  have hs_lt : s2 < 3 / 2 := s2_lt
  have h1 : (x : ℝ) / s2 ≤ (k : ℝ) + C_e * Real.sqrt ((x : ℝ) + 1) := by
    linarith [(abs_le.mp h).1]
  have h2 : (x : ℝ) ≤ s2 * (k : ℝ) + s2 * C_e * Real.sqrt ((x : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left h1 hs_pos.le
    have hrew : s2 * ((x : ℝ) / s2) = (x : ℝ) := by field_simp
    nlinarith
  have hsqrt_le : s2 * C_e * Real.sqrt ((x : ℝ) + 1) ≤ ((x : ℝ) + 1) / 2 + (s2 * C_e) ^ 2 / 2 := by
    have hsq := sq_nonneg (Real.sqrt ((x : ℝ) + 1) - s2 * C_e)
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ (x : ℝ) + 1 by positivity)
    nlinarith
  have hx_ub : (x : ℝ) + 1 ≤ (2 + 2 * C_e) ^ 2 * ((k : ℝ) + 1) := by
    have h3 : (x : ℝ) + 1 ≤ 2 * s2 * (k : ℝ) + (s2 * C_e) ^ 2 + 2 := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs2_sq : s2 ^ 2 = 2 := s2_sq
    nlinarith [sq_nonneg C_e, h3, hs_lt, hs2_sq, hk_nn]
  have hrt_ub : Real.sqrt ((x : ℝ) + 1) ≤ (2 + 2 * C_e) * Real.sqrt ((k : ℝ) + 1) := by
    have hle := Real.sqrt_le_sqrt hx_ub
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hle
    exact hle
  have hdiff : |(x : ℝ) - s2 * (k : ℝ)| = s2 * |(k : ℝ) - (x : ℝ) / s2| := by
    have : (x : ℝ) - s2 * (k : ℝ) = - (s2 * ((k : ℝ) - (x : ℝ) / s2)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos hs_pos]
  rw [hdiff]
  calc s2 * |(k : ℝ) - (x : ℝ) / s2|
      ≤ s2 * (C_e * Real.sqrt ((x : ℝ) + 1)) := mul_le_mul_of_nonneg_left h hs_pos.le
    _ ≤ s2 * (C_e * ((2 + 2 * C_e) * Real.sqrt ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_ub hCe) hs_pos.le
    _ = (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by ring

lemma tri_future_ge (a b m : ℝ) (ha : m ≤ -a) (hb : m ≤ b) (hm : 0 ≤ m) :
    m ≤ tri a b := by
  unfold tri
  have ha0 : max 0 a = 0 := max_eq_left (by linarith)
  have hb0 : max 0 b = b := max_eq_right (by linarith)
  rw [ha0, hb0]
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma s2_lt_142 : s2 < 142 / 100 := by
  have hsq : s2 ^ 2 < (142 / 100 : ℝ) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

/-- Helper: `3 I0(T) - 27 K² T ≤ I1(T)` from pointwise `|Ucnt + Ycnt - z| ≤ K` and `|Mcnt + 2 Ycnt - z| ≤ K`. -/
lemma two_one_I1_ge_3I0 (U M Y : ℕ → Prop) [DecidablePred U] [DecidablePred M] [DecidablePred Y] (K_rig : ℕ)
    (hUY : ∀ z : ℕ, |(((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - z| ≤ K_rig)
    (hMY : ∀ z : ℕ, |(((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - z| ≤ K_rig)
    (T : ℕ) :
    3 * (∑ z ∈ range T, ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) -
      27 * (K_rig : ℝ) ^ 2 * (T : ℝ) ≤
    ∑ z ∈ range T, ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 := by
  have hs2_sq : s2 ^ 2 = 2 := s2_sq
  have hs_pos : 0 < s2 := s2_pos
  have hpt (z : ℕ) :
      3 * ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2 - 27 * (K_rig : ℝ) ^ 2 ≤
        ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 := by
    let e0 := (((range z).filter U).card : ℝ) - (z : ℝ) / s2
    let e1 := (((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)
    let e2 := (((range z).filter Y).card : ℝ) - (z : ℝ) / (s2 + 2)
    have hUY_R : |e0 + e2| ≤ (K_rig : ℝ) := by
      have h1 : (1 : ℝ) / s2 + 1 / (s2 + 2) = 1 := by
        have : s2 ≠ 0 := hs_pos.ne'
        have : s2 + 2 ≠ 0 := by linarith
        field_simp; nlinarith [hs2_sq]
      have h2 : e0 + e2 = ((((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - (z : ℤ) : ℤ) := by
        dsimp [e0, e2]; push_cast
        have : (z : ℝ) / s2 + (z : ℝ) / (s2 + 2) = (z : ℝ) := by
          calc (z : ℝ) / s2 + (z : ℝ) / (s2 + 2) = (z : ℝ) * (1 / s2 + 1 / (s2 + 2)) := by ring
            _ = (z : ℝ) := by rw [h1, mul_one]
        linarith
      rw [h2]; exact_mod_cast hUY z
    have hMY_R : |e1 + 2 * e2| ≤ (K_rig : ℝ) := by
      have h1 : (1 : ℝ) / (s2 + 1) + 2 / (s2 + 2) = 1 := by
        have : s2 + 1 ≠ 0 := by linarith
        have : s2 + 2 ≠ 0 := by linarith
        field_simp; nlinarith [hs2_sq]
      have h2 : e1 + 2 * e2 = ((((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - (z : ℤ) : ℤ) := by
        dsimp [e1, e2]; push_cast
        have : (z : ℝ) / (s2 + 1) + 2 * ((z : ℝ) / (s2 + 2)) = (z : ℝ) := by
          calc (z : ℝ) / (s2 + 1) + 2 * ((z : ℝ) / (s2 + 2)) = (z : ℝ) * (1 / (s2 + 1) + 2 / (s2 + 2)) := by ring
            _ = (z : ℝ) := by rw [h1, mul_one]
        linarith
      rw [h2]; exact_mod_cast hMY z
    have hdiff : |e1 - 2 * e0| ≤ 3 * (K_rig : ℝ) := by
      have heq : e1 - 2 * e0 = (e1 + 2 * e2) - 2 * (e0 + e2) := by ring
      rw [heq]
      calc |(e1 + 2 * e2) - 2 * (e0 + e2)|
          ≤ |e1 + 2 * e2| + |2 * (e0 + e2)| := abs_sub _ _
        _ = |e1 + 2 * e2| + 2 * |e0 + e2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (K_rig : ℝ) + 2 * (K_rig : ℝ) := by linarith
        _ = 3 * (K_rig : ℝ) := by ring
    have habs := sq_absorb_two e0 e1 (3 * (K_rig : ℝ)) hdiff
    have h27 : 3 * (3 * (K_rig : ℝ)) ^ 2 = 27 * (K_rig : ℝ) ^ 2 := by ring
    linarith
  have hsum := sum_le_sum (s := range T) (fun z _ => hpt z)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  linarith

/-- Helper: `U` is infinite and enumerated by `x = Nat.nth U` with `|x k - s2 k| ≤ C_x √(k+1)`. -/
lemma two_one_enum (U : ℕ → Prop) [DecidablePred U] (C_e : ℝ) (hCe : 0 ≤ C_e)
    (hdiscr : ∀ n : ℕ, |(((range n).filter U).card : ℝ) - (n : ℝ) / s2| ≤ C_e * Real.sqrt ((n : ℝ) + 1)) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ k, U (x k)) ∧ (∀ i, U i → ∃ k, x k = i) ∧
      (∀ k, ((range (x k)).filter U).card = k) ∧
      ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by
  have hU_inf : Set.Infinite {i : ℕ | U i} := by
    rw [Set.infinite_iff_exists_gt]
    intro B
    let n : ℕ := max (B + 2) (⌈(4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10⌉₊ + 2)
    have hdis := hdiscr n
    have hcard_gt : B + 1 < ((range n).filter U).card := by
      have hn_ge : (4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10 ≤ (n : ℝ) := by
        have h1 : ⌈(4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10⌉₊ ≤ n := le_trans (by omega) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hrt : C_e * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / 4 := by
        have hsq : (C_e * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg C_e, hn_ge]
        nlinarith [mul_nonneg hCe (Real.sqrt_nonneg ((n : ℝ) + 1)),
          sq_nonneg ((n : ℝ) / 4 - C_e * Real.sqrt ((n : ℝ) + 1))]
      have hlo : (n : ℝ) / s2 - C_e * Real.sqrt ((n : ℝ) + 1) ≤ (((range n).filter U).card : ℝ) := by
        linarith [(abs_le.mp hdis).1]
      have hns : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) / s2 := by
        rw [le_div_iff₀ s2_pos]; nlinarith [s2_lt]
      have hB_lt : ((B + 1 : ℕ) : ℝ) < (((range n).filter U).card : ℝ) := by
        push_cast; nlinarith [hn_ge, hrt, hlo, hns, sq_nonneg (4 * C_e + 4)]
      exact_mod_cast hB_lt
    by_contra! hle
    have hsub : (range n).filter U ⊆ range (B + 1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (hle i (mem_filter.mp hi).2))
    have hc := card_le_card hsub
    rw [card_range] at hc
    omega
  let x : ℕ → ℕ := Nat.nth U
  have hx_mono : StrictMono x := Nat.nth_strictMono hU_inf
  have hx_U : ∀ k, U (x k) := fun k => Nat.nth_mem_of_infinite hU_inf k
  have hx_surj : ∀ i, U i → ∃ k, x k = i := fun i hi => ⟨Nat.count U i, Nat.nth_count hi⟩
  have hUcnt_x (k : ℕ) : ((range (x k)).filter U).card = k := by
    have hbij : (range k).image x = (range (x k)).filter U := by
      ext i; simp only [mem_image, mem_range, mem_filter]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨hx_mono ha, hx_U a⟩
      · rintro ⟨hi, hUi⟩
        obtain ⟨a, rfl⟩ := hx_surj i hUi
        exact ⟨a, hx_mono.lt_iff_lt.mp hi, rfl⟩
    rw [← hbij, card_image_of_injective _ hx_mono.injective, card_range]
  refine ⟨x, hx_mono, hx_U, hx_surj, hUcnt_x, fun k => ?_⟩
  have h := hdiscr (x k)
  rw [hUcnt_x k] at h
  exact x_approx_from_count C_e hCe k (x k) h

/-- Helper: `O(1 / δ)` hole bound from `CA(t_cut) ≤ K_A * (t_cut + 1)`. -/
lemma two_one_holes_bound (U : ℕ → Prop) [DecidablePred U] (j invJ x : ℕ → ℕ) (K_A C_x : ℝ)
    (hKA_nn : 0 ≤ K_A)
    (hinvJ : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hx_mono : StrictMono x) (hx_surj : ∀ i, U i → ∃ k, x k = i)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hCA_bd : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1))
    (N : ℕ) (δ : ℝ) (hN1 : 1 ≤ N) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hN_big : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ)) :
    let Holes := (Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, j (x a.val) ≠ h)
    (Holes.card : ℝ) ≤ (4 * K_A / u0 + 4 * K_A) / δ := by
  intro Holes
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let t_cut : ℝ := ((1 - δ / 2) * (N : ℝ)) / u0
  have ht_pos : 0 < t_cut := by
    have h1 : 0 < 1 - δ / 2 := by linarith
    have := u0_pos; dsimp [t_cut]; positivity
  have hu0_t : u0 * t_cut = (1 - δ / 2) * (N : ℝ) := by
    dsimp [t_cut]; have := u0_pos.ne'; field_simp
  have hv0_t : v0 * t_cut = s2 * (1 - δ / 2) * (N : ℝ) := by
    rw [v0_eq_s2_mul_u0, mul_assoc, hu0_t]; ring
  let N_big : ℕ := max (⌊t_cut⌋₊ + 1) ((Icc 1 (⌊t_cut⌋₊ + 1)).sup invJ + 1)
  have hCA := hCA_bd t_cut ht_pos.le N_big le_rfl
  have hsub_img : Holes.image invJ ⊆ (range N_big).filter U := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hi
    have hh1 : 1 ≤ h := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hh2 : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have hh_le_t : h ≤ ⌊t_cut⌋₊ + 1 := by
      have h1 : (h : ℝ) ≤ (1 - δ) * (N : ℝ) :=
        le_trans (by exact_mod_cast hh2) (Nat.floor_le (by nlinarith))
      have h2 : (1 - δ) * (N : ℝ) ≤ t_cut := by
        dsimp [t_cut]; rw [le_div_iff₀ u0_pos]; nlinarith [u0_lt_one, u0_pos]
      have h3 : (h : ℝ) < (⌊t_cut⌋₊ + 1 : ℝ) := lt_of_le_of_lt (h1.trans h2) (Nat.lt_floor_add_one t_cut)
      exact_mod_cast h3.le
    have hlt_N : invJ h < N_big := by
      have hsup : invJ h ≤ (Icc 1 (⌊t_cut⌋₊ + 1)).sup invJ :=
        le_sup (f := invJ) (mem_Icc.mpr ⟨hh1, hh_le_t⟩)
      dsimp [N_big]; omega
    exact mem_filter.mpr ⟨mem_range.mpr hlt_N, (hinvJ h hh1).1⟩
  have hterm_ge (h : ℕ) (hh : h ∈ Holes) :
      (δ / 4) * (N : ℝ) ≤ tri (v0 * t_cut - (invJ h : ℝ)) (u0 * t_cut - (j (invJ h) : ℝ)) := by
    have hh1 : 1 ≤ h := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hh2 : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have hnot_pre : ∀ a : Fin N, j (x a.val) ≠ h := (mem_filter.mp hh).2
    obtain ⟨hU_inv, hj_inv⟩ := hinvJ h hh1
    obtain ⟨k, hk_eq⟩ := hx_surj (invJ h) hU_inv
    have hk_ge : N ≤ k := by
      by_contra! hlt
      exact hnot_pre ⟨k, hlt⟩ (by rw [hk_eq, hj_inv])
    have hinv_ge : x N ≤ invJ h := by rw [← hk_eq]; exact hx_mono.monotone hk_ge
    have hxN_lo : s2 * (N : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (invJ h : ℝ) := by
      have h1 := (abs_le.mp (hx_approx N)).1
      have h2 : (x N : ℝ) ≤ (invJ h : ℝ) := by exact_mod_cast hinv_ge
      linarith
    have ha_bd : (δ / 4) * (N : ℝ) ≤ - (v0 * t_cut - (invJ h : ℝ)) := by
      rw [hv0_t]
      have hs1 : (1 : ℝ) < s2 := by linarith [s2_gt]
      have hrew : s2 * (N : ℝ) - s2 * (1 - δ / 2) * (N : ℝ) = (s2 * δ / 2) * (N : ℝ) := by ring
      have h2 : (δ / 4) * (N : ℝ) ≤ (s2 * δ / 4) * (N : ℝ) := by
        have hpos : 0 < δ * (N : ℝ) := mul_pos hδ_pos hN_pos
        nlinarith [hs1]
      linarith
    have hb_bd : (δ / 4) * (N : ℝ) ≤ u0 * t_cut - (j (invJ h) : ℝ) := by
      rw [hu0_t, hj_inv]
      have hhR : (h : ℝ) ≤ (1 - δ) * (N : ℝ) :=
        le_trans (by exact_mod_cast hh2) (Nat.floor_le (by nlinarith))
      nlinarith
    exact tri_future_ge _ _ ((δ / 4) * (N : ℝ)) ha_bd hb_bd (by positivity)
  have hinv_inj : Set.InjOn invJ (Holes : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have h1 := (hinvJ h₁ (mem_Icc.mp (mem_filter.mp hh₁).1).1).2
    have h2 := (hinvJ h₂ (mem_Icc.mp (mem_filter.mp hh₂).1).1).2
    rw [← h1, ← h2, heq]
  have hsum_lo : (Holes.card : ℝ) * ((δ / 4) * (N : ℝ)) ≤ K_A * (t_cut + 1) := by
    calc (Holes.card : ℝ) * ((δ / 4) * (N : ℝ))
        = ∑ _h ∈ Holes, (δ / 4) * (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Holes, tri (v0 * t_cut - (invJ h : ℝ)) (u0 * t_cut - (j (invJ h) : ℝ)) :=
          sum_le_sum hterm_ge
      _ = ∑ i ∈ Holes.image invJ, tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ)) :=
          (sum_image (f := fun i : ℕ => tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ))) hinv_inj).symm
      _ ≤ ∑ i ∈ (range N_big).filter U, tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => tri_nonneg _ _)
      _ ≤ K_A * (t_cut + 1) := hCA
  have ht_ub : t_cut + 1 ≤ (1 / u0 + 1) * (N : ℝ) := by
    dsimp [t_cut]
    have h1 : (1 - δ / 2) * (N : ℝ) / u0 ≤ (1 / u0) * (N : ℝ) := by
      rw [div_le_iff₀ u0_pos]; field_simp [u0_pos.ne']; nlinarith
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hfin : (Holes.card : ℝ) * ((δ / 4) * (N : ℝ)) ≤ K_A * ((1 / u0 + 1) * (N : ℝ)) :=
    hsum_lo.trans (mul_le_mul_of_nonneg_left ht_ub hKA_nn)
  have hdiv : (Holes.card : ℝ) * (δ / 4) ≤ K_A * (1 / u0 + 1) := by
    nlinarith [hN_pos, hfin]
  rw [le_div_iff₀ hδ_pos]
  have hrew : (4 * K_A / u0 + 4 * K_A) = 4 * (K_A * (1 / u0 + 1)) := by ring
  linarith

/-- Elementary record-jump bound for `v = 1` on nonpositive columns. -/
lemma record_jump_prefix (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (hx_mono : StrictMono x)
    (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i) (a_lim : ℕ) :
    let j (i : ℕ) := r i + C - i
    ∀ t : ℕ, (∀ k < t, j (x k) ≤ max a_lim C + 2 * ((range t).filter (fun k => a_lim < j (x k))).card) := by
  intro j t
  suffices h : max (max a_lim C) ((range t).sup (fun k => j (x k))) ≤
      max a_lim C + 2 * ((range t).filter (fun k => a_lim < j (x k))).card by
    intro k hk
    have h1 : j (x k) ≤ (range t).sup (fun k => j (x k)) :=
      le_sup (f := fun k => j (x k)) (mem_range.mpr hk)
    omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [range_add_one, sup_insert, filter_insert]
    have hstep : j (x t) ≤ max (max a_lim C) ((range t).sup (fun k => j (x k))) + 2 := by
      let Rprev := max (max a_lim C) ((range t).sup (fun k => j (x k)))
      have hC_le : C ≤ Rprev := le_trans (le_max_right a_lim C) (le_max_left _ _)
      let mp := Rprev - C
      have hpre : ∀ i < x t, r i ≤ i + mp := by
        intro i hi
        by_cases hU : i < r i + C
        · obtain ⟨k, rfl⟩ := hx_surj i hU
          have hkt : k < t := by
            by_contra! hle
            have := hx_mono.monotone hle; omega
          have hjk : j (x k) ≤ Rprev :=
            le_trans (le_sup (f := fun k => j (x k)) (mem_range.mpr hkt)) (le_max_right _ _)
          dsimp [j, mp] at hjk ⊢; omega
        · omega
      have hone_ge1 : 1 ≤ a ((x t + (mp + 1)) * (x t + (mp + 1)) + x t) ∨
          1 ≤ a ((x t + (mp + 2)) * (x t + (mp + 2)) + x t) := by
        by_contra! hboth
        have hz1 : a ((x t + (mp + 1)) * (x t + (mp + 1)) + x t) = 0 := by omega
        have hz2 : a ((x t + (mp + 2)) * (x t + (mp + 2)) + x t) = 0 := by omega
        have heq := actual_left_injective (by omega : x t ≤ 2 * (x t + (mp + 1)))
          (by omega : x t ≤ 2 * (x t + (mp + 2))) (hz1.trans hz2.symm)
        omega
      have hr_le : r (x t) ≤ x t + mp + 2 := by
        rcases hone_ge1 with h1 | h2
        · have := candidate_Y r hr (x t) mp 1 h1 (fun i hi => by have := hpre i hi; omega)
          omega
        · have := candidate_Y r hr (x t) mp 2 h2 (fun i hi => by have := hpre i hi; omega)
          omega
      have hhr : j (x t) ≤ Rprev + 2 := by
        dsimp only [j, mp] at hr_le ⊢
        have := hx_U t
        omega
      exact hhr
    by_cases hgt : a_lim < j (x t)
    · rw [if_pos hgt, card_insert_of_notMem (by simp)]
      have hmax : max (max a_lim C) (j (x t) ⊔ (range t).sup (fun k => j (x k))) =
          max (j (x t)) (max (max a_lim C) ((range t).sup (fun k => j (x k)))) := by omega
      omega
    · rw [if_neg hgt]
      have hle : j (x t) ≤ max a_lim C := by omega
      omega

/-- Helper: `j (x a) ≤ a + C_2 * √(a + 1)` for ALL `a : ℕ`! -/
lemma two_one_j_upper (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (K_A C_x : ℝ) (hKA_nn : 0 ≤ K_A) (hCx_nn : 0 ≤ C_x)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hholes : ∀ (N : ℕ) (δ : ℝ), 1 ≤ N → 0 < δ → δ ≤ 1 / 2 →
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ) →
      (((Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card : ℝ) ≤
        (4 * K_A / u0 + 4 * K_A) / δ) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1) := by
  let j (i : ℕ) := r i + C - i
  have hj_pos (k : ℕ) : 1 ≤ j (x k) := by have := hx_U k; dsimp [j]; omega
  have hj_inj (k₁ k₂ : ℕ) (heq : j (x k₁) = j (x k₂)) : k₁ = k₂ :=
    hx_mono.injective (projection_inj_Y r hr (x k₁) (x k₂)
      (Or.inl (by have := hx_U k₁; have := hx_U k₂; dsimp [j] at heq; omega)))
  let C_hole : ℝ := 4 * K_A / u0 + 4 * K_A + 1
  have hChole_pos : 0 < C_hole := by dsimp [C_hole]; have := u0_pos; positivity
  let C_δ : ℝ := max 1 (8 * (C_x + 2) / s2)
  have hCδ_pos : 0 < C_δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_2 : ℝ := 2 * (C_δ + C_hole / C_δ) + (C : ℝ) + 4 * (2 * C_δ) ^ 2 + 10
  have hC2_pos : 0 < C_2 := by dsimp [C_2]; positivity
  refine ⟨C_2, hC2_pos, fun a => ?_⟩
  by_cases ha_big : (2 * C_δ) ^ 2 ≤ (a : ℝ) + 1
  · let N := a + 1
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    let δ : ℝ := C_δ / Real.sqrt (N : ℝ)
    have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hδ_pos : 0 < δ := div_pos hCδ_pos hrt_pos
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_iff₀ hrt_pos]
      have h1 : 2 * C_δ ≤ Real.sqrt (N : ℝ) := by
        have := Real.sqrt_le_sqrt (show (2 * C_δ) ^ 2 ≤ (N : ℝ) by dsimp [N]; push_cast; exact ha_big)
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    have hN_big : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ) := by
      have hrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
      have hrt_add : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hsq : (N : ℝ) + 1 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hN_pos.le]
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have h1 : (s2 * δ / 4) * (N : ℝ) = (s2 * C_δ / 4) * Real.sqrt (N : ℝ) := by
        dsimp [δ]; have hsq := Real.sq_sqrt hN_pos.le
        field_simp [hrt_pos.ne']; rw [hsq]
      have hCδ_ge : 8 * (C_x + 2) / s2 ≤ C_δ := le_max_right _ _
      have h2 : 2 * C_x + 4 ≤ s2 * C_δ / 4 := by
        have := (div_le_iff₀ s2_pos).mp hCδ_ge; linarith
      nlinarith [h1, h2, hrt1, hrt_add, hCx_nn]
    have hH_small := hholes N δ hN1 hδ_pos hδ_le hN_big
    have hrec := record_jump_prefix r hr C x hx_mono hx_U hx_surj a N a (by dsimp [N]; omega)
    let S_gt := (range N).filter (fun k => a < j (x k))
    let S_le := (range N).filter (fun k => j (x k) ≤ a)
    let H_all := (Icc 1 a).filter (fun h => ∀ k < N, j (x k) ≠ h)
    have hS_part : S_gt.card + S_le.card = N := by
      have hu : S_gt ∪ S_le = range N := by
        ext k; simp only [S_gt, S_le, mem_union, mem_filter, mem_range]; omega
      have hd : Disjoint S_gt S_le := by
        rw [disjoint_left]; intro k h1 h2; simp only [S_gt, S_le, mem_filter] at h1 h2; omega
      rw [← card_union_of_disjoint hd, hu, card_range]
    have hIcc_part : (S_le.image (fun k => j (x k))).card + H_all.card = a := by
      have hu : S_le.image (fun k => j (x k)) ∪ H_all = Icc 1 a := by
        ext h; simp only [S_le, H_all, mem_union, mem_image, mem_filter, mem_range, mem_Icc]
        constructor
        · rintro (⟨k, ⟨_, hle⟩, rfl⟩ | ⟨hh, _⟩)
          · exact ⟨hj_pos k, hle⟩
          · exact hh
        · intro ⟨h1, h2⟩
          by_cases hex : ∃ k < N, j (x k) = h
          · obtain ⟨k, hk, heq⟩ := hex
            exact Or.inl ⟨k, ⟨hk, by omega⟩, heq⟩
          · push Not at hex; exact Or.inr ⟨⟨h1, h2⟩, hex⟩
      have hd : Disjoint (S_le.image (fun k => j (x k))) H_all := by
        rw [disjoint_left]; intro h h1 h2
        simp only [S_le, H_all, mem_image, mem_filter, mem_range] at h1 h2
        obtain ⟨k, ⟨hk, _⟩, rfl⟩ := h1
        exact h2.2 k hk rfl
      rw [← card_union_of_disjoint hd, hu, Nat.card_Icc]; omega
    have hSle_img : (S_le.image (fun k => j (x k))).card = S_le.card :=
      card_image_of_injOn (fun k₁ _ k₂ _ heq => hj_inj k₁ k₂ heq)
    have hSgt_eq : S_gt.card = H_all.card + 1 := by omega
    let Holes := (Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ k : Fin N, j (x k.val) ≠ h)
    have hHall_le : H_all.card ≤ Holes.card + (a - ⌊(1 - δ) * (N : ℝ)⌋₊) := by
      have hsub : H_all ⊆ Holes ∪ Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a := by
        intro h hh
        have hh1 := (mem_Icc.mp (mem_filter.mp hh).1).1
        have hh2 := (mem_Icc.mp (mem_filter.mp hh).1).2
        have hnot := (mem_filter.mp hh).2
        by_cases hle : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hh1, hle⟩, fun k => hnot k.val k.isLt⟩)
        · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hh2⟩)
      calc H_all.card ≤ (Holes ∪ Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a).card := card_le_card hsub
        _ ≤ Holes.card + (Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a).card := card_union_le _ _
        _ = Holes.card + (a - ⌊(1 - δ) * (N : ℝ)⌋₊) := by rw [Nat.card_Ioc]
    have hgap_R : ((a - ⌊(1 - δ) * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ δ * (N : ℝ) + 1 := by
      by_cases h : ⌊(1 - δ) * (N : ℝ)⌋₊ ≤ a
      · rw [Nat.cast_sub h]
        have hfl := Nat.lt_floor_add_one ((1 - δ) * (N : ℝ))
        have haN : (a : ℝ) = (N : ℝ) - 1 := by dsimp [N]; push_cast; ring
        linarith
      · have : a - ⌊(1 - δ) * (N : ℝ)⌋₊ = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
    have hHoles_R : (Holes.card : ℝ) ≤ (C_hole / C_δ) * Real.sqrt (N : ℝ) := by
      calc (Holes.card : ℝ) ≤ (4 * K_A / u0 + 4 * K_A) / δ := hH_small
        _ ≤ C_hole / δ := div_le_div_of_nonneg_right (by dsimp [C_hole]; linarith) hδ_pos.le
        _ = (C_hole / C_δ) * Real.sqrt (N : ℝ) := by dsimp [δ]; field_simp [hCδ_pos.ne', hrt_pos.ne']
    have hδN : δ * (N : ℝ) = C_δ * Real.sqrt (N : ℝ) := by
      dsimp [δ]; have := Real.mul_self_sqrt hN_pos.le; field_simp [hrt_pos.ne']; nlinarith
    have hrecR : (j (x a) : ℝ) ≤ (max a C : ℝ) + 2 * ((H_all.card : ℝ) + 1) := by
      have h1 : j (x a) ≤ max a C + 2 * (H_all.card + 1) := by rw [← hSgt_eq]; exact hrec
      exact_mod_cast h1
    have hmaxR : (max a C : ℝ) ≤ (a : ℝ) + (C : ℝ) := by
      have : max a C ≤ a + C := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast this
    have hHallR : (H_all.card : ℝ) ≤ (Holes.card : ℝ) + ((a - ⌊(1 - δ) * (N : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hHall_le
    have hrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
    have hN_eq : Real.sqrt (N : ℝ) = Real.sqrt ((a : ℝ) + 1) := by dsimp [N]; push_cast; rfl
    rw [← hN_eq]
    dsimp [C_2]
    nlinarith [hrecR, hmaxR, hHallR, hHoles_R, hgap_R, hδN, hrt1, hCδ_pos, hChole_pos]
  · have hrec := record_jump_prefix r hr C x hx_mono hx_U hx_surj a (a + 1) a (by omega)
    have hcard : ((range (a + 1)).filter (fun k => a < j (x k))).card ≤ a + 1 := by
      calc _ ≤ (range (a + 1)).card := card_le_card (filter_subset _ _)
        _ = a + 1 := card_range _
    have h1 : j (x a) ≤ a + C + 2 * (a + 1) := by
      have : max a C ≤ a + C := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      change r (x a) + C - x a ≤ max a C + 2 * ((range (a + 1)).filter (fun k => a < r (x k) + C - x k)).card at hrec
      change r (x a) + C - x a ≤ a + C + 2 * (a + 1)
      change ((range (a + 1)).filter (fun k => a < r (x k) + C - x k)).card ≤ a + 1 at hcard
      omega
    have h1R : (j (x a) : ℝ) ≤ (a : ℝ) + (C : ℝ) + 2 * ((a : ℝ) + 1) := by exact_mod_cast h1
    have hrt1 : 1 ≤ Real.sqrt ((a : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((a : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) a])
    have ha_small : (a : ℝ) + 1 < (2 * C_δ) ^ 2 := not_le.mp ha_big
    dsimp [C_2]
    nlinarith [h1R, hrt1, ha_small, hCδ_pos, hChole_pos, div_nonneg hChole_pos.le hCδ_pos.le]

/-- Helper: `W_discr (s2 + 1) (x + ρ) + 2 * InvN ≤ W_discr s2 x + 432 N + 2 K_pos`. -/
lemma two_one_W_key_bound (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (hx_mono : StrictMono x)
    (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (N : ℕ) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let InvN : ℕ := ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R_N b < R_N a then 1 else 0
    let X_pos : ℕ := (Icc 1 C).sup invJ
    let K_pos : ℝ := (C : ℝ) * (X_pos : ℝ) * ((X_pos : ℝ) + 1)
    W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) + 2 * (InvN : ℝ) ≤
      W_discr s2 (fun a : Fin N => (x a.val : ℝ)) + 432 * (N : ℝ) + 2 * K_pos := by
  intro jx R_N InvN X_pos K_pos
  have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C)
      (heq : r i₁ + C - i₁ = r i₂ + C - i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hjx_inj : Function.Injective jx := fun a b heq =>
    Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
  have hsort_mono : StrictMono (jx ∘ Tuple.sort jx) :=
    (Tuple.monotone_sort jx).strictMono_of_injective (hjx_inj.comp (Tuple.sort jx).injective)
  have hR_lt_iff (a b : Fin N) : R_N a < R_N b ↔ jx a < jx b := by
    constructor
    · intro hlt; simpa [R_N] using hsort_mono hlt
    · intro hlt; by_contra! hle
      have := hsort_mono.monotone hle
      simp only [Function.comp_apply, R_N, Equiv.apply_symm_apply] at this; omega
  have hR_gap (a b : Fin N) (h : R_N b < R_N a) :
      (R_N a).val - (R_N b).val ≤ jx a - jx b := by
    have h1 : (R_N b).val ≤ (R_N a).val := h.le
    have h2 := stream_gap_Q (u := fun k => if hk : k < N then (jx ∘ Tuple.sort jx) ⟨k, hk⟩ else k + (univ.sup jx) + 1)
      (by
        intro u v huv
        by_cases hu : u < N <;> by_cases hv : v < N
        · dsimp only; rw [dif_pos hu, dif_pos hv]; exact hsort_mono (show (⟨u, hu⟩ : Fin N) < ⟨v, hv⟩ from huv)
        · dsimp only; rw [dif_pos hu, dif_neg hv]
          have hle : (jx ∘ Tuple.sort jx) ⟨u, hu⟩ ≤ univ.sup jx :=
            le_sup (f := jx) (mem_univ (Tuple.sort jx ⟨u, hu⟩))
          omega
        · omega
        · dsimp only; rw [dif_neg hu, dif_neg hv]; omega) h1
    rw [dif_pos (R_N b).isLt, dif_pos (R_N a).isLt] at h2
    simp only [Function.comp_apply, Fin.eta, R_N, Equiv.apply_symm_apply] at h2
    dsimp only [R_N] at h1 ⊢; omega
  let x_fin : Fin N → ℝ := fun a => (x a.val : ℝ)
  let ρ : Fin N → ℝ := fun a => ((R_N a).val : ℝ) + 1 / 2
  have hW_id := W_centered_identity x_fin (fun a b hab => Nat.cast_lt.mpr (hx_mono hab)) R_N
  have hW2_nn : 0 ≤ W_discr (s2 + 2) (fun a => x_fin a + 2 * ρ a) :=
    W_discr_nonneg (s2 + 2) (by linarith [s2_pos]) _
  have hM_inv_bound :
      (∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
      (InvN : ℝ) ≤ 216 * (N : ℝ) + K_pos := by
    have hswap : (∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        (InvN : ℝ) =
        ∑ b : Fin N, ((∑ a : Fin N,
          if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
          ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ)) := by
      have hInv_eq : (InvN : ℝ) =
          ∑ b : Fin N, ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) := by
        dsimp [InvN]; push_cast; rw [sum_comm]
        apply sum_congr rfl; intro b _
        rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
      rw [hInv_eq, sum_comm, ← sum_add_distrib]
    rw [hswap]
    have hnonpos_b (b : Fin N) (hC : C ≤ jx b) :
        (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) ≤ 216 := by
      let m := jx b - C
      have hib : r (x b.val) = x b.val + m := by
        have := hx_U b.val; dsimp [m, jx] at hC ⊢; omega
      have hnb := nonpos_M_bound r hr m (x b.val) hib
      let A_b := univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)
      let S_b := (range (x b.val)).filter (fun i => i + m < r i)
      have hbij : A_b.image (fun a : Fin N => x a.val) = S_b := by
        ext i; simp only [A_b, S_b, mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ⟨hab, hRab⟩, rfl⟩
          have hjgt : jx b < jx a := (hR_lt_iff b a).mp hRab
          refine ⟨hx_mono hab, ?_⟩
          have := hx_U a.val; dsimp [m, jx] at hjgt ⊢; omega
        · rintro ⟨hi_lt, hi_m⟩
          obtain ⟨k, rfl⟩ := hx_surj i (by omega)
          have hkb : k < b.val := hx_mono.lt_iff_lt.mp hi_lt
          have hkN : k < N := lt_trans hkb b.isLt
          refine ⟨⟨k, hkN⟩, ⟨hkb, (hR_lt_iff b ⟨k, hkN⟩).mpr ?_⟩, rfl⟩
          dsimp [jx, m] at hi_m ⊢; omega
      have hcard_eq : A_b.card = S_b.card := by
        rw [← hbij, card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))]
      have hsum_le : (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) ≤
          ∑ i ∈ S_b, M_val ((x b.val - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ) := by
        rw [← sum_filter, ← hbij, sum_image (fun a₁ _ a₂ _ h => Fin.ext (hx_mono.injective h))]
        apply sum_le_sum
        intro a ha
        have hab : a < b := (mem_filter.mp ha).2.1
        have hRab : R_N b < R_N a := (mem_filter.mp ha).2.2
        have ht_eq : x_fin b - x_fin a = ((x b.val - x a.val : ℕ) : ℝ) := by
          dsimp [x_fin]; exact (Nat.cast_sub (hx_mono hab).le).symm
        have hd_le : ((R_N a).val : ℝ) - ((R_N b).val : ℝ) ≤ ((r (x a.val) - (x a.val + m) : ℕ) : ℝ) := by
          have hg := hR_gap a b hRab
          have hjgt : jx b < jx a := (hR_lt_iff b a).mp hRab
          have h1 : (R_N a).val - (R_N b).val ≤ r (x a.val) - (x a.val + m) := by
            dsimp [m, jx] at hg hjgt ⊢; have := hx_U a.val; omega
          have h2 : ((R_N a).val : ℝ) - ((R_N b).val : ℝ) = (((R_N a).val - (R_N b).val : ℕ) : ℝ) :=
            (Nat.cast_sub hRab.le).symm
          rw [h2]; exact_mod_cast h1
        rw [ht_eq]
        exact M_ker_mono_d _ _ _ hd_le
      rw [hcard_eq]; linarith [hsum_le, hnb]
    have hpos_b (b : Fin N) (hC : jx b < C) :
        (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) ≤
        (X_pos : ℝ) * ((X_pos : ℝ) + 1) := by
      have hxb_le : x b.val ≤ X_pos := by
        have h1 : 1 ≤ jx b := by have := hx_U b.val; dsimp [jx]; omega
        have heq : x b.val = invJ (jx b) :=
          hj_inj _ _ (hx_U b.val) (hinvJ (jx b) h1).1 (hinvJ (jx b) h1).2.symm
        rw [heq]
        exact le_sup (f := invJ) (mem_Icc.mpr ⟨h1, hC.le⟩)
      let A_b := univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)
      have hAb_card : A_b.card ≤ X_pos := by
        have hsub : A_b.image (fun a : Fin N => x a.val) ⊆ range (x b.val) := by
          intro i hi; obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
          exact mem_range.mpr (hx_mono (mem_filter.mp ha).2.1)
        calc A_b.card = (A_b.image (fun a : Fin N => x a.val)).card :=
              (card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))).symm
          _ ≤ (range (x b.val)).card := card_le_card hsub
          _ = x b.val := card_range _
          _ ≤ X_pos := hxb_le
      have hsum_le : (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) ≤
          (A_b.card : ℝ) * (X_pos : ℝ) := by
        rw [← sum_filter]
        calc ∑ a ∈ A_b, M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ))
            ≤ ∑ _a ∈ A_b, (X_pos : ℝ) := by
              apply sum_le_sum; intro a _
              unfold M_ker
              have h1 : 0 ≤ max 0 (x_fin b - x_fin a - (((R_N a).val : ℝ) - ((R_N b).val : ℝ))) := le_max_left _ _
              have h2 : 0 ≤ max 0 (x_fin b - x_fin a - 2 * (((R_N a).val : ℝ) - ((R_N b).val : ℝ))) := le_max_left _ _
              have h3 : x_fin b ≤ (X_pos : ℝ) := by dsimp [x_fin]; exact_mod_cast hxb_le
              have h4 : (0 : ℝ) ≤ x_fin a := Nat.cast_nonneg _
              linarith
          _ = (A_b.card : ℝ) * (X_pos : ℝ) := by rw [sum_const, nsmul_eq_mul]
      have hAbR : (A_b.card : ℝ) ≤ (X_pos : ℝ) := by exact_mod_cast hAb_card
      nlinarith [hsum_le, hAbR, Nat.cast_nonneg (α := ℝ) X_pos]
    have hpos_card : (univ.filter (fun b : Fin N => jx b < C)).card ≤ C := by
      have hsub : (univ.filter (fun b : Fin N => jx b < C)).image jx ⊆ range C := by
        intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
        exact mem_range.mpr (mem_filter.mp hb).2
      calc (univ.filter (fun b : Fin N => jx b < C)).card
          = ((univ.filter (fun b : Fin N => jx b < C)).image jx).card :=
              (card_image_of_injective _ hjx_inj).symm
        _ ≤ (range C).card := card_le_card hsub
        _ = C := card_range C
    have hsplit_b : ∑ b : Fin N, ((∑ a : Fin N, if a < b ∧ R_N b < R_N a then
          M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
          ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ)) ≤
        ∑ b : Fin N, ((216 : ℝ) + if jx b < C then (X_pos : ℝ) * ((X_pos : ℝ) + 1) else 0) := by
      apply sum_le_sum; intro b _
      by_cases hC : jx b < C
      · rw [if_pos hC]; linarith [hpos_b b hC]
      · rw [if_neg hC, add_zero]; exact hnonpos_b b (by omega)
    calc _ ≤ ∑ b : Fin N, ((216 : ℝ) + if jx b < C then (X_pos : ℝ) * ((X_pos : ℝ) + 1) else 0) := hsplit_b
      _ = 216 * (N : ℝ) + ((univ.filter (fun b : Fin N => jx b < C)).card : ℝ) * ((X_pos : ℝ) * ((X_pos : ℝ) + 1)) := by
          rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ 216 * (N : ℝ) + K_pos := by
          have h1 : ((univ.filter (fun b : Fin N => jx b < C)).card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hpos_card
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (X_pos : ℝ) * ((X_pos : ℝ) + 1))
          dsimp [K_pos]; linarith
  have hrew : (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) = (fun a => x_fin a + ρ a) := by
    funext a; dsimp [x_fin, ρ]; ring
  rw [hrew]
  change W_discr (s2 + 1) (fun a => x_fin a + ρ a) + 2 * (InvN : ℝ) ≤
    W_discr s2 x_fin + 432 * (N : ℝ) + 2 * K_pos
  have hW_id' : W_discr (s2 + 1) (fun a => x_fin a + ρ a) + W_discr (s2 + 2) (fun a => x_fin a + 2 * ρ a) -
      W_discr s2 x_fin = 2 * ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0 :=
    hW_id
  linarith

/-- Helper: `W_discr s2 x_fin ≤ (11/10) * I0 (M' + 1) + 20 * N`. -/
lemma two_one_W0_ub (U : ℕ → Prop) [DecidablePred U] (x : ℕ → ℕ)
    (hx_mono : StrictMono x) (hx_U : ∀ k, U (x k)) (hx_surj : ∀ i, U i → ∃ k, x k = i)
    (N : ℕ) (hN1000 : 1000 ≤ N)
    (hx_ub : (x (N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ)) :
    let M' : ℕ := max (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊
    (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ∧
    W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤
      (11 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) + 20 * (N : ℝ) := by
  intro M'
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  have hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
    have h2 : (⌈s2 * (N : ℝ)⌉₊ : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
      have hlt : s2 * (N : ℝ) + 1 ≤ (3 / 2 : ℝ) * (N : ℝ) := by nlinarith [s2_lt_142, hN1000R]
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ s2 * (N : ℝ) by have := s2_pos; positivity)]
    dsimp [M']; rw [Nat.cast_max]; exact max_le hx_ub h2
  refine ⟨hM'_ub, ?_⟩
  have hle_M' (a : Fin N) : x a.val ≤ M' :=
    le_trans (hx_mono.monotone (by omega)) (le_max_left _ _)
  have hMpN : s2 * (N : ℝ) ≤ (M' : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊))
  have hW_disc := W_le_discrete_sum s2 (by linarith [s2_gt]) (fun a : Fin N => x a.val)
    (fun a b hab => hx_mono.monotone hab) hle_M' hMpN
  let cnt_x (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => x a.val < z)).card
  have hpt_x (z : ℕ) (hz : z ∈ range (M' + 1)) :
      ((cnt_x z : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
        ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 +
        if z = ⌈s2 * (N : ℝ)⌉₊ then (4 : ℝ) else 0 := by
    by_cases hzx : z ≤ x (N - 1)
    · have heq : cnt_x z = ((range z).filter U).card := by
        have hbij : (univ.filter (fun a : Fin N => x a.val < z)).image (fun a : Fin N => x a.val) =
            (range z).filter U := by
          ext i; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨ha, hx_U a.val⟩
          · rintro ⟨hi, hUi⟩
            obtain ⟨k, rfl⟩ := hx_surj i hUi
            have hk_lt : k < N := by
              have h1 : x k < x (N - 1) := lt_of_lt_of_le hi hzx
              have h2 : k < N - 1 := hx_mono.lt_iff_lt.mp h1
              omega
            exact ⟨⟨k, hk_lt⟩, hi, rfl⟩
        dsimp [cnt_x]
        rw [← hbij, card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))]
      rw [heq]; split_ifs <;> linarith
    · have hcnt_N : cnt_x z = N := by
        have hset : univ.filter (fun a : Fin N => x a.val < z) = univ := by
          ext a; simp only [mem_filter, mem_univ, true_and, iff_true]
          have : x a.val ≤ x (N - 1) := hx_mono.monotone (by omega)
          omega
        dsimp [cnt_x]; rw [hset, card_fin]
      have hU_ge_N : N ≤ ((range z).filter U).card := by
        have hsub : (range N).image x ⊆ (range z).filter U := by
          intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
          have hkN : k < N := mem_range.mp hk
          have : x k ≤ x (N - 1) := hx_mono.monotone (by omega)
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), hx_U k⟩
        calc N = ((range N).image x).card := by rw [card_image_of_injective _ hx_mono.injective, card_range]
          _ ≤ ((range z).filter U).card := card_le_card hsub
      have hz_le_M' : z ≤ M' := Nat.lt_succ_iff.mp (mem_range.mp hz)
      have hz_le_ceil : z ≤ ⌈s2 * (N : ℝ)⌉₊ := by dsimp [M'] at hz_le_M'; omega
      by_cases htop : z = ⌈s2 * (N : ℝ)⌉₊
      · rw [if_pos htop, hcnt_N]
        have hdiff_le : |(N : ℝ) - ((z : ℝ) - 1 / 2) / s2| ≤ 2 := by
          rw [htop]
          have h1 : s2 * (N : ℝ) ≤ (⌈s2 * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈s2 * (N : ℝ)⌉₊ : ℝ) < s2 * (N : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by have := s2_pos; positivity)
          have hrew : (N : ℝ) - ((⌈s2 * (N : ℝ)⌉₊ : ℝ) - 1 / 2) / s2 =
              (s2 * (N : ℝ) - (⌈s2 * (N : ℝ)⌉₊ : ℝ) + 1 / 2) / s2 := by field_simp [s2_pos.ne']; ring
          rw [hrew, abs_div, abs_of_pos s2_pos, div_le_iff₀ s2_pos, abs_le]
          constructor <;> nlinarith [s2_gt]
        have hsq4 : ((N : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hdiff_le]
        linarith [sq_nonneg ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2)]
      · rw [if_neg htop, add_zero, hcnt_N]
        have hz_le_sN : (z : ℝ) ≤ s2 * (N : ℝ) := by
          by_contra! hgt
          have h1 : ⌈s2 * (N : ℝ)⌉₊ ≤ z := Nat.ceil_le.mpr hgt.le
          omega
        have h0 : 0 ≤ (N : ℝ) - ((z : ℝ) - 1 / 2) / s2 := by
          have : ((z : ℝ) - 1 / 2) / s2 ≤ (N : ℝ) := by rw [div_le_iff₀ s2_pos]; linarith
          linarith
        have hle' : (N : ℝ) - ((z : ℝ) - 1 / 2) / s2 ≤ (((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2 := by
          have : (N : ℝ) ≤ (((range z).filter U).card : ℝ) := by exact_mod_cast hU_ge_N
          linarith
        nlinarith
  have hsum_x1 : ∑ z ∈ range (M' + 1), ((cnt_x z : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
      (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2) + 4 := by
    have h1 := sum_le_sum hpt_x
    rw [sum_add_distrib] at h1
    have h2 : ∑ z ∈ range (M' + 1), (if z = ⌈s2 * (N : ℝ)⌉₊ then (4 : ℝ) else 0) ≤ 4 := by
      rw [sum_ite_eq']; split_ifs <;> norm_num
    linarith
  have hshift_x : ∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
      (11 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) +
      11 * ((M' : ℝ) + 1) := by
    have hpt (z : ℕ) : ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
        (11 / 10 : ℝ) * ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2 + 11 := by
      have heq : (((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2 =
          ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) + 1 / (2 * s2) := by field_simp [s2_pos.ne']; ring
      rw [heq]
      have hsq := sq_shift_upper ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) (1 / (2 * s2))
      have hc1 : (1 / (2 * s2)) ^ 2 ≤ 1 := by
        have := s2_pos
        rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith [s2_gt]
      linarith
    have h1 := sum_le_sum (s := range (M' + 1)) (fun z _ => hpt z)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1; linarith
  have hM_term : (M' : ℝ) / (12 * s2 ^ 2) ≤ (N : ℝ) / 10 := by rw [s2_sq]; linarith [hM'_ub]
  linarith [hW_disc, hsum_x1, hshift_x, hM_term, hM'_ub, hN1000R]

/-- Helper: pointwise count comparison `|cnt_{y1}(z) - Mcnt(z)| ≤ H_10 + 1` for `z ≤ M'`. -/
lemma two_one_W1_cnt_diff (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (C_x C_2 : ℝ) (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (N M' H_10 : ℕ)
    (hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ))
    (hN_10 : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ))
    (hcomb_rt : (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hH10_sm : (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card ≤ H_10) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let M (t : ℕ) : Prop := ∃ i, i < r i + C ∧ r i + C = t
    ∀ z ∈ range (M' + 1),
      |(((univ.filter (fun a : Fin N => x a.val + (R_N a).val < z)).card : ℝ) -
        (((range z).filter M).card : ℝ))| ≤ (H_10 : ℝ) + 1 := by
  intro jx R_N M
  have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C)
      (heq : r i₁ + C - i₁ = r i₂ + C - i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hjx_inj : Function.Injective jx := fun a b heq =>
    Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
  have hsort_mono : StrictMono (jx ∘ Tuple.sort jx) :=
    (Tuple.monotone_sort jx).strictMono_of_injective (hjx_inj.comp (Tuple.sort jx).injective)
  have hR_lt_iff (a b : Fin N) : R_N a < R_N b ↔ jx a < jx b := by
    constructor
    · intro hlt; simpa [R_N] using hsort_mono hlt
    · intro hlt; by_contra! hle
      have := hsort_mono.monotone hle
      simp only [Function.comp_apply, R_N, Equiv.apply_symm_apply] at this; omega
  let y1 : Fin N → ℕ := fun a => x a.val + (R_N a).val
  let cnt_y1 (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => y1 a < z)).card
  let Holes10 := (Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, jx a ≠ h)
  have hR_card (a : Fin N) : (R_N a).val = (univ.filter (fun b : Fin N => jx b < jx a)).card := by
    have hbij : (univ.filter (fun b : Fin N => jx b < jx a)).image (fun b => (R_N b).val) = range (R_N a).val := by
      ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hR_lt_iff b a).mpr hb
      · intro hk; refine ⟨R_N.symm ⟨k, lt_trans hk (R_N a).isLt⟩, ?_, ?_⟩
        · exact (hR_lt_iff _ _).mp (by simp [Fin.lt_def, hk])
        · simp
    rw [← card_range (R_N a).val, ← hbij, card_image_of_injective _ (fun b₁ b₂ h => R_N.injective (Fin.ext h))]
  have hR_le_jx (a : Fin N) : (R_N a).val ≤ jx a := by
    have hsub : (univ.filter (fun b : Fin N => jx b < jx a)).image jx ⊆ range (jx a) := by
      intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd; exact mem_range.mpr (mem_filter.mp hb).2
    calc (R_N a).val = ((univ.filter (fun b : Fin N => jx b < jx a)).image jx).card := by
          rw [hR_card a, card_image_of_injective _ hjx_inj]
      _ ≤ (range (jx a)).card := card_le_card hsub
      _ = jx a := card_range _
  have hjx_le_R (a : Fin N) (hR_sm : (R_N a).val + H_10 + 1 ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊) :
      jx a ≤ (R_N a).val + 1 + H_10 := by
    let L := min (jx a - 1) ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊
    have hsub : Icc 1 L ⊆ (univ.filter (fun b : Fin N => jx b < jx a)).image jx ∪ Holes10 := by
      intro h hh
      have h1 := (mem_Icc.mp hh).1; have h2 := (mem_Icc.mp hh).2
      by_cases hex : ∃ b : Fin N, jx b = h
      · obtain ⟨b, hbeq⟩ := hex
        refine mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbeq⟩)
        have hjb : jx b ≤ jx a - 1 := by rw [hbeq]; exact le_trans h2 (min_le_left _ _)
        have hUa := hx_U a.val; dsimp [jx] at hjb hUa ⊢; omega
      · push Not at hex
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, le_trans h2 (min_le_right _ _)⟩, hex⟩)
    have hL_le : L ≤ (R_N a).val + H_10 := by
      calc L = (Icc 1 L).card := by rw [Nat.card_Icc]; omega
        _ ≤ ((univ.filter (fun b : Fin N => jx b < jx a)).image jx ∪ Holes10).card := card_le_card hsub
        _ ≤ ((univ.filter (fun b : Fin N => jx b < jx a)).image jx).card + Holes10.card := card_union_le _ _
        _ ≤ (R_N a).val + H_10 := by
            have hH10' : Holes10.card ≤ H_10 := hHoles10
            rw [card_image_of_injective _ hjx_inj, ← hR_card a]; omega
    dsimp [L, jx] at hL_le ⊢; have := hx_U a.val; omega
  have hy1_small_R (a : Fin N) (ha : y1 a < M' + 1) :
      (R_N a).val + H_10 + 1 ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ := by
    have h1 : (R_N a).val ≤ jx a := hR_le_jx a
    have h2 : (jx a : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((a.val : ℝ) + 1) := hj_ub a.val
    have h3 : s2 * (a.val : ℝ) - C_x * Real.sqrt ((a.val : ℝ) + 1) ≤ (x a.val : ℝ) := by
      linarith [(abs_le.mp (hx_approx a.val)).1]
    have hrt_leN : Real.sqrt ((a.val : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.add_le_add_right a.isLt.le 1))
    have h4 : (s2 + 1) * ((R_N a).val : ℝ) - (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (y1 a : ℝ) := by
      have h1R : ((R_N a).val : ℝ) ≤ (jx a : ℝ) := by exact_mod_cast h1
      have hyR : (y1 a : ℝ) = (x a.val : ℝ) + ((R_N a).val : ℝ) := by dsimp [y1]; push_cast; rfl
      have h2' : ((R_N a).val : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((N : ℝ) + 1) := by
        nlinarith only [h1R, h2, hrt_leN, hC2_pos]
      have hs2R : s2 * ((R_N a).val : ℝ) ≤ s2 * (a.val : ℝ) + s2 * C_2 * Real.sqrt ((N : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left h2' s2_pos.le
        linarith
      have h3' : s2 * (a.val : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (x a.val : ℝ) := by
        nlinarith only [h3, hrt_leN, hCx_nn]
      linarith
    have hy_ub : (y1 a : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
      have : y1 a ≤ M' := Nat.lt_succ_iff.mp ha
      exact le_trans (by exact_mod_cast this) hM'_ub
    have hR_le_7 : ((R_N a).val : ℝ) ≤ (7 / 10 : ℝ) * (N : ℝ) := by
      nlinarith [h4, hy_ub, hcomb_rt, s2_gt]
    have htot : (((R_N a).val + H_10 + 1 : ℕ) : ℝ) ≤ (1 - (1 / 10 : ℝ)) * (N : ℝ) - 1 := by
      push_cast; linarith [hR_le_7, hH10_sm]
    have hlt_fl : (((R_N a).val + H_10 + 1 : ℕ) : ℝ) < (⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one ((1 - (1 / 10 : ℝ)) * (N : ℝ))]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_fl)
  intro z hz
  have hz_le : z ≤ M' := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have hdir1 : ((range z).filter M).card ≤ cnt_y1 z + H_10 := by
    let M_pre := (range z).filter (fun w => ∃ a : Fin N, x a.val + jx a = w)
    let M_fut := (range z).filter (fun w => ∃ k ≥ N, x k + (r (x k) + C - x k) = w)
    have hsubM : (range z).filter M ⊆ M_pre ∪ M_fut := by
      intro w hw
      obtain ⟨i, hUi, hrow⟩ := (mem_filter.mp hw).2
      obtain ⟨k, rfl⟩ := hx_surj i hUi
      have hsum : x k + (r (x k) + C - x k) = w := by omega
      by_cases hk : k < N
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, ⟨⟨k, hk⟩, hsum⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, ⟨k, by omega, hsum⟩⟩)
    have hMpre_le : M_pre.card ≤ cnt_y1 z := by
      have hsub1 : M_pre ⊆ (univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a) := by
        intro w hw
        have hwz : w < z := mem_range.mp (mem_filter.mp hw).1
        obtain ⟨a, rfl⟩ := (mem_filter.mp hw).2
        refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        have := hR_le_jx a; dsimp [y1]; omega
      calc M_pre.card ≤ ((univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a)).card :=
            card_le_card hsub1
        _ ≤ (univ.filter (fun a : Fin N => y1 a < z)).card := card_image_le
    have hMfut_le : M_fut.card ≤ H_10 := by
      have hsub_fut : M_fut ⊆ Holes10.image (fun h => invJ h + h) := by
        intro w hw
        have hwz : w < z := mem_range.mp (mem_filter.mp hw).1
        obtain ⟨k, hkN, hsum⟩ := (mem_filter.mp hw).2
        let jk := r (x k) + C - x k
        have h1 : 1 ≤ jk := by have := hx_U k; dsimp [jk]; omega
        have hnot : ∀ a : Fin N, jx a ≠ jk := fun a heq => by
          have := hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U k) heq)
          omega
        have hj_sm : jk ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ := by
          have hxk : x N ≤ x k := hx_mono.monotone hkN
          have hxN_lo : s2 * (N : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (x k : ℝ) := by
            have h1' := (abs_le.mp (hx_approx N)).1
            have h2' : (x N : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hxk
            linarith
          have hjR : (jk : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) - (x k : ℝ) := by
            have : x k + jk ≤ M' := by dsimp [jk]; omega
            have : (x k : ℝ) + (jk : ℝ) ≤ (M' : ℝ) := by exact_mod_cast this
            linarith [hM'_ub]
          have hj_lt : (jk : ℝ) < (⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ : ℝ) + 1 := by
            have hfl := Nat.lt_floor_add_one ((1 - (1 / 10 : ℝ)) * (N : ℝ))
            nlinarith [hxN_lo, hjR, hN_10, s2_gt, hfl]
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hj_lt)
        have hinv_eq : invJ jk = x k :=
          hj_inj _ _ (hinvJ jk h1).1 (hx_U k) (hinvJ jk h1).2
        exact mem_image.mpr ⟨jk, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hj_sm⟩, hnot⟩, by rw [hinv_eq]; exact hsum⟩
      calc M_fut.card ≤ (Holes10.image (fun h => invJ h + h)).card := card_le_card hsub_fut
        _ ≤ Holes10.card := card_image_le
        _ ≤ H_10 := hHoles10
    calc ((range z).filter M).card ≤ (M_pre ∪ M_fut).card := card_le_card hsubM
      _ ≤ M_pre.card + M_fut.card := card_union_le _ _
      _ ≤ cnt_y1 z + H_10 := Nat.add_le_add hMpre_le hMfut_le
  have hdir2 : cnt_y1 z ≤ ((range z).filter M).card + H_10 + 1 := by
    have hsub : (univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a) ⊆
        (range (z + H_10 + 1)).filter M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      have hya : y1 a < z := (mem_filter.mp ha).2
      have hR_sm := hy1_small_R a (by omega)
      have hj_le := hjx_le_R a hR_sm
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [y1] at hya; omega), ?_⟩
      exact ⟨x a.val, hx_U a.val, by have := hx_U a.val; dsimp [jx]; omega⟩
    have hinj : Function.Injective (fun a : Fin N => x a.val + jx a) := fun a₁ a₂ heq => by
      have h1 := hx_U a₁.val; have h2 := hx_U a₂.val
      have hr_eq : r (x a₁.val) = r (x a₂.val) := by dsimp [jx] at heq; omega
      exact Fin.ext (hx_mono.injective (row_inj_Y r hr hr_eq))
    have hcard1 : cnt_y1 z ≤ ((range (z + H_10 + 1)).filter M).card := by
      dsimp [cnt_y1]; rw [← card_image_of_injective _ hinj]; exact card_le_card hsub
    have hcard2 : ((range (z + H_10 + 1)).filter M).card ≤ ((range z).filter M).card + H_10 + 1 := by
      have hsub2 : (range (z + H_10 + 1)).filter M ⊆ (range z).filter M ∪ Ico z (z + H_10 + 1) := by
        intro w hw
        have hw1 := mem_range.mp (mem_filter.mp hw).1
        by_cases hlt : w < z
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, (mem_filter.mp hw).2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hw1⟩)
      calc ((range (z + H_10 + 1)).filter M).card
          ≤ ((range z).filter M ∪ Ico z (z + H_10 + 1)).card := card_le_card hsub2
        _ ≤ ((range z).filter M).card + (Ico z (z + H_10 + 1)).card := card_union_le _ _
        _ = ((range z).filter M).card + (H_10 + 1) := by rw [Nat.card_Ico]; omega
    omega
  have h1R : (((range z).filter M).card : ℝ) ≤ (cnt_y1 z : ℝ) + (H_10 : ℝ) := by exact_mod_cast hdir1
  have h2R : (cnt_y1 z : ℝ) ≤ (((range z).filter M).card : ℝ) + (H_10 : ℝ) + 1 := by exact_mod_cast hdir2
  rw [abs_le]; constructor <;> linarith

/-- Helper: `(81/100) * I1 (M' + 1) - (16 (H_10 + 4)² + 10) N ≤ W_discr (s2 + 1) (x + ρ)`. -/
lemma two_one_W1_lb (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (C_x C_2 : ℝ) (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (N M' H_10 : ℕ) (hN1000 : 1000 ≤ N)
    (hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ))
    (hN_10 : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ))
    (hcomb_rt : (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hH10_sm : (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card ≤ H_10) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let M (t : ℕ) : Prop := ∃ i, i < r i + C ∧ r i + C = t
    (81 / 100 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) ≤
    W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) := by
  intro jx R_N M
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  let y1 : Fin N → ℕ := fun a => x a.val + (R_N a).val
  have hy1_shift : (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) =
      (fun a : Fin N => (y1 a : ℝ) + 1 / 2) := by
    funext a; dsimp [y1]; push_cast; ring
  rw [hy1_shift]
  have hsh := W_discr_shift_ge (s2 + 1) (1 / 2) (1 / 10) (by linarith [s2_pos]) (by norm_num)
    (fun a => (y1 a : ℝ))
  have hT_le : ((M' + 1 : ℕ) : ℝ) ≤ (s2 + 1) * (N : ℝ) + 1 := by
    push_cast; nlinarith [hM'_ub, s2_gt]
  have hdisc1 := discrete_sum_le_W (s2 + 1) (by linarith [s2_gt]) y1 hT_le
  have hcnt_diff := two_one_W1_cnt_diff r hr C invJ x C_x C_2 hCx_nn hC2_pos hx_mono hx_U hx_surj hinvJ
    hx_approx hj_ub N M' H_10 hM'_ub hN_10 hcomb_rt hH10_sm hHoles10
  let cnt_y1 (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => y1 a < z)).card
  have hI1_cmp : (9 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1) ≤
      ∑ z ∈ range (M' + 1), ((cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1)) ^ 2 := by
    have hpt (z : ℕ) (hz : z ∈ range (M' + 1)) :
        (9 / 10 : ℝ) * ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 - 9 * ((H_10 : ℝ) + 2) ^ 2 ≤
          ((cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1)) ^ 2 := by
      let u := (((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)
      let c_err := ((cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)) + 1 / (2 * (s2 + 1))
      have heq : (cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1) = u + c_err := by
        dsimp [u, c_err]; field_simp [show s2 + 1 ≠ 0 by linarith [s2_pos]]; ring
      have hc_bd : |c_err| ≤ (H_10 : ℝ) + 2 := by
        dsimp [c_err]
        have h1 : |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)| ≤ (H_10 : ℝ) + 1 := hcnt_diff z hz
        have h2 : |1 / (2 * (s2 + 1))| ≤ 1 := by
          rw [abs_of_pos (by have := s2_pos; positivity), div_le_one (by linarith [s2_pos])]
          linarith [s2_gt]
        calc |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ) + 1 / (2 * (s2 + 1))|
            ≤ |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)| + |1 / (2 * (s2 + 1))| := abs_add_le _ _
          _ ≤ (H_10 : ℝ) + 2 := by linarith
      have hc_sq : c_err ^ 2 ≤ ((H_10 : ℝ) + 2) ^ 2 := by
        have h0 : 0 ≤ (H_10 : ℝ) + 2 := by positivity
        have hab := abs_le.mp hc_bd
        nlinarith only [hab.1, hab.2, h0]
      have hsh' := sq_shift_lower u c_err
      rw [heq]; linarith only [hsh', hc_sq]
    have hsum := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
    push_cast at hsum; linarith
  have hsh_err : (1 / 2 : ℝ) ^ 2 / ((s2 + 1) * (1 / 10 : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [s2_pos])]; nlinarith [s2_gt]
  have hdisc_err : (s2 + 1) * (N : ℝ) / 12 + 1 ≤ (N : ℝ) := by nlinarith [s2_lt, hN1000R]
  have hM1 : (M' : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith [hM'_ub, hN1000R]
  have h1 : (9 / 10 : ℝ) * ((9 / 10 : ℝ) *
        (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1)) -
      (9 / 10 : ℝ) * (N : ℝ) - 2 * (N : ℝ) ≤ W_discr (s2 + 1) (fun a => (y1 a : ℝ) + 1 / 2) := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    nlinarith only [hsh, hdisc1, hI1_cmp, hsh_err, hdisc_err, hNnn]
  have hH2_le : ((H_10 : ℝ) + 2) ^ 2 ≤ ((H_10 : ℝ) + 4) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) H_10]
  have hM_mul : ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1) ≤ ((H_10 : ℝ) + 4) ^ 2 * (2 * (N : ℝ)) := by
    nlinarith only [hH2_le, hM1, sq_nonneg ((H_10 : ℝ) + 2), sq_nonneg ((H_10 : ℝ) + 4), hN1000R]
  have hM_mul2 : (9 / 10 : ℝ) * (9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1)) +
      (9 / 10 : ℝ) * (N : ℝ) + 2 * (N : ℝ) ≤ (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) := by
    nlinarith only [hM_mul, sq_nonneg ((H_10 : ℝ) + 4), hN1000R]
  linarith only [h1, hM_mul2]

/-- Pure real-arithmetic absorption combining `W_key`, `W0_ub`, `W1_lb`, and `I1 ≥ 3 I0 - 27 K² (M'+1)`. -/
lemma two_one_absorb_energy (W0 W1 I0 I1 Inv N K_pos K_rig H_10 M1 : ℝ)
    (hI0_nn : 0 ≤ I0) (hInv_nn : 0 ≤ Inv) (hN_pos : 0 < N) (hKpos_nn : 0 ≤ K_pos)
    (hW_key : W1 + 2 * Inv ≤ W0 + 432 * N + 2 * K_pos)
    (hW0_ub : W0 ≤ (11 / 10 : ℝ) * I0 + 20 * N)
    (hW1_lb : (81 / 100 : ℝ) * I1 - (17 * (H_10 + 4) ^ 2 + 10) * N ≤ W1)
    (habs_3 : 3 * I0 - 27 * K_rig ^ 2 * M1 ≤ I1)
    (hM1 : M1 ≤ 2 * N) (hN1 : 1 ≤ N) :
    let C_lin : ℝ := 500 + 2 * K_pos + 100 * K_rig ^ 2 + 50 * (H_10 + 4) ^ 2
    W0 ≤ 3 * C_lin * N ∧ Inv ≤ C_lin * N := by
  intro C_lin
  have hClin_ge : 500 ≤ C_lin := by
    dsimp [C_lin]; nlinarith only [hKpos_nn, sq_nonneg K_rig, sq_nonneg (H_10 + 4)]
  have hKrig_mul : 27 * K_rig ^ 2 * M1 ≤ 54 * K_rig ^ 2 * N := by
    nlinarith only [hM1, sq_nonneg K_rig]
  have hKpos_mul : 2 * K_pos ≤ 2 * K_pos * N := by
    nlinarith only [hKpos_nn, hN1]
  have hcomb : (133 / 100 : ℝ) * I0 + 2 * Inv ≤ C_lin * N := by
    dsimp [C_lin]
    nlinarith only [hW_key, hW0_ub, hW1_lb, habs_3, hKrig_mul, hKpos_mul,
      sq_nonneg K_rig, sq_nonneg (H_10 + 4), hN_pos]
  constructor
  · nlinarith only [hW0_ub, hcomb, hI0_nn, hInv_nn, hClin_ge, hN_pos]
  · nlinarith only [hcomb, hI0_nn, hInv_nn]

/-- Helper: deduce `L¹` deviation `O(N)` from linear energy `W_discr s2 x ≤ 3 C_lin N`
and linear inversions `Inv(2 N) ≤ 2 C_lin N` via Cauchy-Schwarz + Diaconis-Graham footrule! -/
lemma two_one_l1_from_energy (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (C_2 C_lin : ℝ) (H_4 N : ℕ)
    (hC2_pos : 0 < C_2) (hClin_pos : 0 < C_lin)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (hC2_N : C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 2 : ℝ) * (N : ℝ))
    (hHoles4_le : ((Icc 1 ⌊(1 - (1 / 4 : ℝ)) * ((2 * N : ℕ) : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin (2 * N), r (x a.val) + C - x a.val ≠ h)).card ≤ H_4)
    (hE_N : W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤ 3 * C_lin * (N : ℝ))
    (hInv2 :
      let jx2 : Fin (2 * N) → ℕ := fun a => r (x a.val) + C - x a.val
      let R2 : Equiv.Perm (Fin (2 * N)) := (Tuple.sort jx2).symm
      ((∑ a : Fin (2 * N), ∑ b : Fin (2 * N), if a < b ∧ R2 b < R2 a then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        C_lin * ((2 * N : ℕ) : ℝ)) :
    ∑ a : Fin N, |((r (x a.val) + C - x a.val : ℕ) : ℝ) - (x a.val : ℝ) / s2| ≤
      (Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin) * (N : ℝ) := by
  let j (i : ℕ) : ℕ := r i + C - i
  have hL1_x : ∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
      (Real.sqrt (3 * s2 * C_lin) + 1) * (N : ℝ) := by
    rw [W_discr_eq_sorted s2 s2_pos.ne' (fun a : Fin N => (x a.val : ℝ)) (Equiv.refl (Fin N))
      (fun _ _ h => Nat.cast_le.mpr (hx_mono.monotone h))] at hE_N
    simp only [Equiv.refl_apply] at hE_N
    have hsq : ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2 ≤
        (Real.sqrt (3 * s2 * C_lin)) ^ 2 * (N : ℝ) := by
      rw [Real.sq_sqrt (by have := s2_pos; positivity)]
      have h1 := mul_le_mul_of_nonneg_left hE_N s2_pos.le
      have hrew : s2 * (1 / s2 * ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2) =
          ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2 := by
        rw [← mul_assoc, mul_one_div_cancel s2_pos.ne', one_mul]
      linarith
    have hl1_shift := fin_l1_le_sqrt_l2 (fun a : Fin N => (x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2))
      (Real.sqrt (3 * s2 * C_lin)) (Real.sqrt_nonneg _) hsq
    have htri : ∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
        (∑ a : Fin N, |(x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)|) + (N : ℝ) := by
      have hpt (a : Fin N) : |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
          |(x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)| + 1 := by
        have heq : (x a.val : ℝ) - s2 * (a.val : ℝ) =
            ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) + s2 / 2 := by ring
        rw [heq]
        have hs_half : |s2 / 2| ≤ 1 := by rw [abs_of_pos (by have := s2_pos; positivity)]; linarith [s2_lt]
        linarith [abs_add_le ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) (s2 / 2)]
      have hsum := sum_le_sum (s := (univ : Finset (Fin N))) (fun a _ => hpt a)
      rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one] at hsum
      exact hsum
    linarith
  have hL1_j : ∑ a : Fin N, |(j (x a.val) : ℝ) - (a.val : ℝ)| ≤
      (1 + (H_4 : ℝ) + 4 * C_lin) * (N : ℝ) := by
    let N2 := 2 * N
    let jx2 : Fin N2 → ℕ := fun a => j (x a.val)
    let R2 : Equiv.Perm (Fin N2) := (Tuple.sort jx2).symm
    have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C) (heq : j i₁ = j i₂) : i₁ = i₂ :=
      projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [j] at heq; omega))
    have hjx2_inj : Function.Injective jx2 := fun a b heq =>
      Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
    have hsort2 : StrictMono (jx2 ∘ Tuple.sort jx2) :=
      (Tuple.monotone_sort jx2).strictMono_of_injective (hjx2_inj.comp (Tuple.sort jx2).injective)
    have hR2_lt_iff (a b : Fin N2) : R2 a < R2 b ↔ jx2 a < jx2 b := by
      constructor
      · intro hlt; simpa [R2] using hsort2 hlt
      · intro hlt; by_contra! hle
        have := hsort2.monotone hle
        simp only [Function.comp_apply, R2, Equiv.apply_symm_apply] at this; omega
    let Holes4 := (Icc 1 ⌊(1 - (1 / 4 : ℝ)) * (N2 : ℝ)⌋₊).filter (fun h => ∀ a : Fin N2, jx2 a ≠ h)
    have hpt_j (a : Fin N) :
        |(j (x a.val) : ℝ) - (a.val : ℝ)| ≤
          |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| + (1 + (H_4 : ℝ)) := by
      let a2 : Fin N2 := ⟨a.val, by dsimp [N2]; omega⟩
      have hR_card : (R2 a2).val = (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).card := by
        have hbij : (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image (fun b => (R2 b).val) = range (R2 a2).val := by
          ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact (hR2_lt_iff b a2).mpr hb
          · intro hk; refine ⟨R2.symm ⟨k, lt_trans hk (R2 a2).isLt⟩, ?_, ?_⟩
            · exact (hR2_lt_iff _ _).mp (by simp [Fin.lt_def, hk])
            · simp
        rw [← card_range (R2 a2).val, ← hbij, card_image_of_injective _ (fun b₁ b₂ h => R2.injective (Fin.ext h))]
      have hR_le : (R2 a2).val ≤ jx2 a2 := by
        have hsub : (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ⊆ range (jx2 a2) := by
          intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd; exact mem_range.mpr (mem_filter.mp hb).2
        calc (R2 a2).val = ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2).card := by
              rw [hR_card, card_image_of_injective _ hjx2_inj]
          _ ≤ (range (jx2 a2)).card := card_le_card hsub
          _ = jx2 a2 := card_range _
      have hj_le_fl : jx2 a2 ≤ ⌊(1 - (1 / 4 : ℝ)) * (N2 : ℝ)⌋₊ := by
        have h1 : (jx2 a2 : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((a.val : ℝ) + 1) := hj_ub a.val
        have h2 : Real.sqrt ((a.val : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (Nat.add_le_add_right a.isLt.le 1))
        have haN : (a.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast a.isLt.le
        have h3 : (jx2 a2 : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by nlinarith [h1, h2, haN, hC2_N, hC2_pos]
        have h4 : (3 / 2 : ℝ) * (N : ℝ) = (1 - (1 / 4 : ℝ)) * (N2 : ℝ) := by dsimp [N2]; push_cast; ring
        exact Nat.le_floor (by linarith)
      have hj_le_R : jx2 a2 ≤ (R2 a2).val + 1 + H_4 := by
        have hsub : Icc 1 (jx2 a2 - 1) ⊆ (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ∪ Holes4 := by
          intro h hh
          have h1 := (mem_Icc.mp hh).1; have h2 := (mem_Icc.mp hh).2
          by_cases hex : ∃ b : Fin N2, jx2 b = h
          · obtain ⟨b, hbeq⟩ := hex
            refine mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbeq⟩)
            have hjb : jx2 b ≤ jx2 a2 - 1 := by rw [hbeq]; exact h2
            have hUa := hx_U a.val; dsimp [jx2, j, a2] at hjb hUa ⊢; omega
          · push Not at hex
            exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, hex⟩)
        have hcard : jx2 a2 - 1 ≤ (R2 a2).val + H_4 := by
          calc jx2 a2 - 1 = (Icc 1 (jx2 a2 - 1)).card := by rw [Nat.card_Icc]; omega
            _ ≤ ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ∪ Holes4).card := card_le_card hsub
            _ ≤ ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2).card + Holes4.card := card_union_le _ _
            _ ≤ (R2 a2).val + H_4 := by
                have hH4' : Holes4.card ≤ H_4 := hHoles4_le
                rw [card_image_of_injective _ hjx2_inj, ← hR_card]; omega
        have := hx_U a.val; dsimp [jx2, j, a2] at hcard ⊢; omega
      have hdiff : |(jx2 a2 : ℝ) - ((R2 a2).val : ℝ)| ≤ 1 + (H_4 : ℝ) := by
        have h1 : ((R2 a2).val : ℝ) ≤ (jx2 a2 : ℝ) := by exact_mod_cast hR_le
        have h2 : (jx2 a2 : ℝ) ≤ ((R2 a2).val : ℝ) + 1 + (H_4 : ℝ) := by exact_mod_cast hj_le_R
        rw [abs_le]; constructor <;> linarith
      have htri : |(jx2 a2 : ℝ) - (a.val : ℝ)| ≤ |(jx2 a2 : ℝ) - ((R2 a2).val : ℝ)| + |((R2 a2).val : ℝ) - (a.val : ℝ)| := by
        have : (jx2 a2 : ℝ) - (a.val : ℝ) = ((jx2 a2 : ℝ) - ((R2 a2).val : ℝ)) + (((R2 a2).val : ℝ) - (a.val : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      dsimp [jx2, a2] at htri hdiff ⊢; linarith
    have hfoot := footrule_le_two_inv R2
    have hsub_sum : ∑ a : Fin N, |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| ≤
        ∑ b : Fin N2, |(R2 b : ℝ) - (b.val : ℝ)| := by
      let emb : Fin N ↪ Fin N2 := ⟨fun a => ⟨a.val, by dsimp [N2]; omega⟩, fun a₁ a₂ h => Fin.ext (by simpa using h)⟩
      have h1 : ∑ a : Fin N, |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| =
          ∑ b ∈ univ.map emb, |(R2 b : ℝ) - (b.val : ℝ)| := by rw [sum_map]; rfl
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hsum1 := sum_le_sum (s := (univ : Finset (Fin N))) (fun a _ => hpt_j a)
    rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul] at hsum1
    have hN2R : (N2 : ℝ) = 2 * (N : ℝ) := by dsimp [N2]; push_cast; ring
    have hInv2' : ((∑ a : Fin N2, ∑ b : Fin N2, if a < b ∧ R2 b < R2 a then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        C_lin * (N2 : ℝ) := hInv2
    rw [hN2R] at hInv2'
    linarith [hsum1, hsub_sum, hfoot, hInv2']
  have hfinal_sum : ∑ a : Fin N, |(j (x a.val) : ℝ) - (x a.val : ℝ) / s2| ≤
      (∑ a : Fin N, |(j (x a.val) : ℝ) - (a.val : ℝ)|) +
      (∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)|) := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro a _
    have heq : (j (x a.val) : ℝ) - (x a.val : ℝ) / s2 =
        ((j (x a.val) : ℝ) - (a.val : ℝ)) - ((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2 := by
      field_simp [s2_pos.ne']; ring
    rw [heq]
    have hdiv : |((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2| ≤ |(x a.val : ℝ) - s2 * (a.val : ℝ)| := by
      rw [abs_div, abs_of_pos s2_pos, div_le_iff₀ s2_pos]
      nlinarith [abs_nonneg ((x a.val : ℝ) - s2 * (a.val : ℝ)), s2_gt]
    linarith [abs_sub ((j (x a.val) : ℝ) - (a.val : ℝ)) (((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2)]
  dsimp [j] at hfinal_sum hL1_j
  linarith [hfinal_sum, hL1_x, hL1_j]

end Sec_TwoOneHelpers

/-- Helper: threshold `N₀` properties for `two_one`. -/
lemma two_one_N0_props (x : ℕ → ℕ) (C_x C_2 : ℝ) (H_10 H_4 : ℕ)
    (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1)) :
    let N₀ : ℕ := max 1000
      (⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ + 10)
    ∀ N : ℕ, N₀ ≤ N →
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ) ∧
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 4 : ℝ) / 4) * (N : ℝ) ∧
      (x (N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ∧
      (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ) ∧
      (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ) ∧
      C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
  intro N₀ N hN
  have hN1000 : 1000 ≤ N := le_trans (le_max_left _ _) hN
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  have hN_big : (100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100 ≤ (N : ℝ) := by
    have h1 : ⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ ≤ N :=
      le_trans (by omega) (le_trans (le_max_right _ _) hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hrt_le : (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by
    have hsq : ((C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ ((N : ℝ) / 50) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith only [hN1000R]
      have h2 : (100 * (C_x + C_2 + 10)) ^ 2 ≤ (N : ℝ) := by
        have hnn : (0 : ℝ) ≤ 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100 := by positivity
        linarith only [hN_big, hnn]
      nlinarith only [sq_nonneg (C_x + C_2 + 10), h1, h2]
    nlinarith only [hsq, show 0 ≤ (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1) by positivity,
      show 0 ≤ (N : ℝ) / 50 by positivity,
      sq_nonneg ((N : ℝ) / 50 - (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1))]
  have hrt1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [hN1000R])
  have hCx_rt : C_x * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by nlinarith only [hrt_le, hC2_pos, hrt1]
  have hC2_rt : C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by nlinarith only [hrt_le, hCx_nn, hrt1]
  have hs2C2 : s2 * (C_2 * Real.sqrt ((N : ℝ) + 1)) ≤ (3 / 2 : ℝ) * ((N : ℝ) / 50) := by
    have hnn : 0 ≤ C_2 * Real.sqrt ((N : ℝ) + 1) := by positivity
    nlinarith only [hC2_rt, s2_lt, hnn]
  refine ⟨by nlinarith only [hCx_rt, hN1000R, s2_gt], by nlinarith only [hCx_rt, hN1000R, s2_gt], ?_,
    by linarith only [hCx_rt, hs2C2],
    by nlinarith only [hN_big, sq_nonneg (100 * (C_x + C_2 + 10)), Nat.cast_nonneg (α := ℝ) H_4],
    by nlinarith only [hC2_rt]⟩
  have hx1 := (abs_le.mp (hx_approx (N - 1))).2
  have hN1 : 1 ≤ N := by omega
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
  rw [hsub] at hx1
  have hrtm : Real.sqrt (((N : ℝ) - 1) + 1) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only)
  nlinarith only [hx1, hrtm, hCx_nn, s2_lt_142, hCx_rt, hN1000R]

section Sec_TwoOneMain

/-- **UNCONDITIONAL THEOREM**: At most ONE column in OEIS A286297 can omit `v = 1`.
Equivalently, for any two distinct columns `c < e`, at least one of them contains `1`. -/
theorem two_one (c e : ℤ) (hlt : c < e) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c = 1) ∨ (∃ n : ℕ, |e| ≤ n ∧ V n e = 1) := by
  by_contra hboth
  have mc' : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = 1 := fun h => hboth (Or.inl h)
  have me' : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = 1 := fun h => hboth (Or.inr h)
  have hc_pos : 0 < c := by
    by_contra! hle
    exact mc' (nonpositive_one_Y c hle)
  have hJ0 : (-c).toNat = 0 := by omega
  let C : ℕ := c.toNat
  choose r hr using fun i => actual_left_rays i 1
  -- Clean predicates without `(-c).toNat` (since `(-c).toNat = 0`)
  let U (i : ℕ) : Prop := i < r i + C
  let j (i : ℕ) : ℕ := r i + C - i
  let M (t : ℕ) : Prop := ∃ i, U i ∧ r i + C = t
  let Y (t : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = t + i
  -- Convert filter sets from `two_omissions_residue_rigidity` and `two_omissions_bootstrap`
  have hfU (n : ℕ) : ∀ (d1 : DecidablePred (fun i => i + (-c).toNat < r i + c.toNat)),
      @Finset.filter ℕ (fun i => i + (-c).toNat < r i + c.toNat) d1 (range n) = (range n).filter U := by
    intro d1; ext i; simp [U, C, hJ0]
  have hfM (n : ℕ) : ∀ (d1 : DecidablePred (fun t => ∃ i, (i + (-c).toNat < r i + c.toNat) ∧ r i + c.toNat = t + (-c).toNat)),
      @Finset.filter ℕ (fun t => ∃ i, (i + (-c).toNat < r i + c.toNat) ∧ r i + c.toNat = t + (-c).toNat) d1 (range n) =
      (range n).filter M := by
    intro d1; ext t; simp [M, U, C, hJ0]
  have hfY (n : ℕ) : ∀ (d1 : DecidablePred (fun t => ∃ i, (i + (-c).toNat < r i + c.toNat) ∧ 2 * (r i + c.toNat) = t + 2 * (-c).toNat + i)),
      @Finset.filter ℕ (fun t => ∃ i, (i + (-c).toNat < r i + c.toNat) ∧ 2 * (r i + c.toNat) = t + 2 * (-c).toNat + i) d1 (range n) =
      (range n).filter Y := by
    intro d1; ext t; simp [Y, U, C, hJ0]
  obtain ⟨_H, K_rig, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUY_raw, hMY_raw, _, _⟩ :=
    two_omissions_residue_rigidity r hr c e hlt mc' me'
  obtain ⟨_q, invJ, K_A, _K_B, _K_D, C_e, _C_S, _hq, hinvJ_raw, hKA_nn, _, _, hCe_nn, _,
      hCA_raw, _, hdiscr_raw⟩ := two_omissions_bootstrap r hr c e hlt mc' me'
  have hUY_rig (z : ℕ) : |(((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - z| ≤ K_rig := by
    simpa only [hfU z, hfY z] using hUY_raw z
  have hMY_rig (z : ℕ) : |(((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - z| ≤ K_rig := by
    simpa only [hfM z, hfY z] using hMY_raw z
  have hinvJ (k : ℕ) (hk : 1 ≤ k) : U (invJ k) ∧ j (invJ k) = k := by
    have h := hinvJ_raw k hk; dsimp only at h; dsimp [U, j, C]; rw [hJ0, add_zero] at h; exact h
  have hdiscrU (n : ℕ) : |(((range n).filter U).card : ℝ) - (n : ℝ) / s2| ≤ C_e * Real.sqrt ((n : ℝ) + 1) := by
    simpa only [hfU n] using (hdiscr_raw n).1
  have hCA_bd (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1) := by
    have h := (hCA_raw t ht N hN).1
    simpa only [hfU N, j, C, hJ0, add_zero] using h
  -- Step 1: Enumerate `U` by `x`, prove hole bound, and prove `j (x a) ≤ a + C_2 * √(a + 1)`
  obtain ⟨x, hx_mono, hx_U, hx_surj, hUcnt_x, hx_approx⟩ := two_one_enum U C_e hCe_nn hdiscrU
  let C_x : ℝ := s2 * C_e * (2 + 2 * C_e)
  have hCx_nn : 0 ≤ C_x := by dsimp [C_x]; have := s2_pos; positivity
  have hholes := two_one_holes_bound U j invJ x K_A C_x hKA_nn hinvJ hx_mono hx_surj hx_approx hCA_bd
  obtain ⟨C_2, hC2_pos, hj_ub⟩ := two_one_j_upper r hr C x K_A C_x hKA_nn hCx_nn hx_mono hx_U hx_surj hholes
  -- Step 2: Set constants `H_10, H_4, X_pos, K_pos, N₀, C_lin`
  let H_10 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 10 : ℝ)⌉₊
  let H_4 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 4 : ℝ)⌉₊
  let X_pos : ℕ := (Icc 1 C).sup invJ
  let K_pos : ℝ := (C : ℝ) * (X_pos : ℝ) * ((X_pos : ℝ) + 1)
  have hKpos_nn : 0 ≤ K_pos := by dsimp [K_pos]; positivity
  let N₀ : ℕ := max 1000
    (⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ + 10)
  have hN0_props := two_one_N0_props x C_x C_2 H_10 H_4 hCx_nn hC2_pos hx_approx
  -- Step 3: Linear energy & inversion bound for ALL `N ≥ N₀`!
  let C_lin : ℝ := 500 + 2 * K_pos + 100 * (K_rig : ℝ) ^ 2 + 50 * ((H_10 : ℝ) + 4) ^ 2
  have hClin_pos : 0 < C_lin := by dsimp [C_lin]; positivity
  have hmain_energy (N : ℕ) (hN : N₀ ≤ N) :
      let jx : Fin N → ℕ := fun a => j (x a.val)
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
    have hW_key := two_one_W_key_bound r hr C invJ x hx_mono hx_U hx_surj hinvJ N
    obtain ⟨hM'_ub, hW0_ub⟩ := two_one_W0_ub U x hx_mono hx_U hx_surj N hN1000 hx_ub
    let M' : ℕ := max (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊
    have hW1_lb := two_one_W1_lb r hr C invJ x C_x C_2 hCx_nn hC2_pos hx_mono hx_U hx_surj hinvJ
      hx_approx hj_ub N M' H_10 hN1000 hM'_ub hN_10 hcomb_rt hH10_sm hHoles10
    have habs_3 := two_one_I1_ge_3I0 U M Y K_rig hUY_rig hMY_rig (M' + 1)
    have hM1 : ((M' + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      push_cast; linarith [hM'_ub, hN1000R]
    have hI0_nn : 0 ≤ ∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2 :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    have hInv_nn : (0 : ℝ) ≤ (InvN : ℝ) := Nat.cast_nonneg _
    exact two_one_absorb_energy
      (W_discr s2 (fun a : Fin N => (x a.val : ℝ)))
      (W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2))
      (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2)
      (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2)
      (InvN : ℝ) (N : ℝ) K_pos (K_rig : ℝ) (H_10 : ℝ) ((M' + 1 : ℕ) : ℝ)
      hI0_nn hInv_nn hN_pos hKpos_nn hW_key hW0_ub hW1_lb habs_3 hM1 hN1R
  -- Step 4: Deduce linear `L¹` deviation and contradict `two_omissions_refuted_by_linear_dev`!
  let B_dev : ℝ := 10 * (Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin)
  apply two_omissions_refuted_by_linear_dev r hr c e hlt mc' me' B_dev
  intro T₁
  let T : ℕ := max T₁ (max N₀ 1000)
  refine ⟨T, le_max_left _ _, ?_⟩
  dsimp only
  rw [hfU (10 * T)]
  have hsum_cast : (∑ i ∈ (range (10 * T)).filter U, |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) =
      ∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / s2| := by
    apply sum_congr rfl; intro i _; dsimp [j, C]; rw [hJ0, add_zero]
  rw [hsum_cast]
  let N : ℕ := ((range (10 * T)).filter U).card
  have hT_ge : N₀ ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_N0 : N₀ ≤ N := by
    have hdis := hdiscrU (10 * T)
    have h1 := (abs_le.mp hdis).1
    obtain ⟨hN_10, _, _, _, _, _⟩ := hN0_props T hT_ge
    have hCe_le : C_e * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ (T : ℝ) := by
      have hCx_ge : 2 * C_e ≤ C_x := by
        dsimp [C_x]
        have h1' : 2 * C_e ≤ 2 * s2 * C_e := by nlinarith only [s2_gt, hCe_nn]
        have h2' : 0 ≤ 2 * s2 * C_e ^ 2 := by have := s2_pos; positivity
        linarith only [h1', h2']
      have hrt10 : Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * Real.sqrt ((T : ℝ) + 1) := by
        have hsq : ((10 * T : ℕ) : ℝ) + 1 ≤ 16 * ((T : ℝ) + 1) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) T]
        have hle := Real.sqrt_le_sqrt hsq
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hle
        exact hle
      have h1' : C_e * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * C_e * Real.sqrt ((T : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hrt10 hCe_nn
        linarith only [this]
      have h2' : 2 * C_e * Real.sqrt ((T : ℝ) + 1) ≤ C_x * Real.sqrt ((T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hCx_ge (Real.sqrt_nonneg _)
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      nlinarith only [hN_10, h1', h2', s2_lt, hTnn]
    have hN_R : (T : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      have h10s : (6 : ℝ) * (T : ℝ) ≤ ((10 * T : ℕ) : ℝ) / s2 := by
        rw [le_div_iff₀ s2_pos]; push_cast; nlinarith only [s2_lt, Nat.cast_nonneg (α := ℝ) T]
      linarith only [h1, hCe_le, h10s]
    exact le_trans hT_ge (by exact_mod_cast hN_R)
  have hN_le_10T : N ≤ 10 * T := by
    dsimp [N]; calc ((range (10 * T)).filter U).card ≤ (range (10 * T)).card := card_le_card (filter_subset _ _)
      _ = 10 * T := card_range _
  have hset_eq : (range (10 * T)).filter U = (univ : Finset (Fin N)).image (fun a => x a.val) := by
    ext i; simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hi, hUi⟩
      obtain ⟨k, rfl⟩ := hx_surj i hUi
      have hkN : k < N := by
        have hsub : (range (k + 1)).image x ⊆ (range (10 * T)).filter U := by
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
      have hsub : (range (10 * T)).filter U ⊆ (range a.val).image x := by
        intro y hy
        obtain ⟨k, rfl⟩ := hx_surj y (mem_filter.mp hy).2
        have h1 : x k < x a.val := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hy).1) hge
        exact mem_image.mpr ⟨k, mem_range.mpr (hx_mono.lt_iff_lt.mp h1), rfl⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hx_mono.injective, card_range] at hc
      have := a.isLt; dsimp [N] at this; omega
  rw [hset_eq, sum_image (fun a₁ _ a₂ _ h => Fin.ext (hx_mono.injective h))]
  obtain ⟨_, hN2_4, _, _, _, _⟩ := hN0_props (2 * N) (by omega)
  obtain ⟨_, _, _, _, _, hC2_N⟩ := hN0_props N hN_ge_N0
  have hHoles4_le : ((Icc 1 ⌊(1 - (1 / 4 : ℝ)) * ((2 * N : ℕ) : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin (2 * N), r (x a.val) + C - x a.val ≠ h)).card ≤ H_4 := by
    have h1 := hholes (2 * N) (1 / 4) (by have : 1000 ≤ N := le_trans (le_max_left _ _) hN_ge_N0; omega)
      (by norm_num) (by norm_num) hN2_4
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hl1 := two_one_l1_from_energy r hr C x C_2 C_lin H_4 N hC2_pos hClin_pos hx_mono hx_U hj_ub hC2_N
    hHoles4_le (hmain_energy N hN_ge_N0).1 (hmain_energy (2 * N) (by omega)).2
  have hNR : (N : ℝ) ≤ 10 * (T : ℝ) := by exact_mod_cast hN_le_10T
  have hcoef_nn : 0 ≤ Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin := by positivity
  dsimp [B_dev, j]
  nlinarith only [hl1, hNR, hcoef_nn]

end Sec_TwoOneMain

end OMA.NoTwoOnes
