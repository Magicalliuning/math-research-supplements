import LogBound

/-!
# Uniform-in-target `O(log n)` discrepancy bound and exact linear energy deficit for OEIS A402155

Extending `LogBound.lean` by horizontal translation of the discrete Green's
representation and Hardy's half-plane inequality, we prove unconditionally with
a **single universal constant** independent of both `n` and `m`:

    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (m : ℤ), |(c n m : ℝ) - (n : ℝ) * q m| ≤ C * Real.log ((n : ℝ) + 2)

We also deduce the uniform doubling log bound and the exact two-sided linear order
`0 ≤ n^2 * q 0 - (E n - n) ≤ 20608 * n` for Ho2ru's energy deficit.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Shifted Green comparison at `(m, 1)`: `|q m - GR R (m, 1)| ≤ 40960 / (R + 1)^2`
whenever `1 ≤ R` and `2 * |m| ≤ R`. -/
theorem Ginf_sub_GR_at {R : ℕ} (hR : 1 ≤ R) {m : ℤ} (hmR : 2 * m.natAbs ≤ R) :
    |q m - GR R (m, 1)| ≤ 40960 / ((R : ℝ) + 1) ^ 2 := by
  let Gshift : Pt → ℝ := fun p => Ginf (p.1 + m, p.2)
  have hrepr := green_repr hR (f := Gshift) (fun x => Ginf_zero le_rfl)
  have h0 : Gshift (0, 1) = q m := by
    dsimp [Gshift]; rw [zero_add, Ginf_row1]; simp [q, lam]
  have hsum_lap : ∑ v ∈ box R, GR R v * lap Gshift v = GR R (m, 1) := by
    have hcongr : ∑ v ∈ box R, GR R v * lap Gshift v =
        ∑ v ∈ box R, if v = (-m, 1) then GR R (-m, 1) else 0 := by
      refine Finset.sum_congr rfl fun ⟨x, y⟩ hv => ?_
      have hy : 1 ≤ y := (mem_Icc.mp (mem_product.mp hv).2).1
      have hlap_sh : lap Gshift (x, y) = lap Ginf (x + m, y) := by
        dsimp [lap, Gshift]
        have h1 : x + 1 + m = x + m + 1 := by omega
        have h2 : x - 1 + m = x + m - 1 := by omega
        rw [h1, h2]
      rw [hlap_sh, Ginf_lap hy]
      have hiff : ((x + m, y) = ((0 : ℤ), (1 : ℤ))) ↔ ((x, y) = (-m, (1 : ℤ))) := by
        simp only [Prod.mk.injEq]; omega
      by_cases he : (x, y) = (-m, 1)
      · rw [if_pos (hiff.mpr he), if_pos he, he, mul_one]
      · rw [if_neg (mt hiff.mp he), if_neg he, mul_zero]
    rw [hcongr, Finset.sum_ite_eq']
    have hmem : (-m, (1 : ℤ)) ∈ box R := by
      simp only [box, mem_product, mem_Icc]; omega
    rw [if_pos hmem, GR_symm_x]
  rw [h0, hsum_lap] at hrepr
  have hdiff : q m - GR R (m, 1) = ∑ w ∈ outerPlus R, Gshift w * pR R w := by linarith
  rw [hdiff]
  have hcard : (outerPlus R).card ≤ 5 * (R + 1) := by
    let s1 := (Icc (-(R : ℤ)) R).image (fun x => (x, (R : ℤ) + 1))
    let s2 := (Icc (1 : ℤ) R).image (fun y => ((R : ℤ) + 1, y))
    let s3 := (Icc (1 : ℤ) R).image (fun y => (-(R : ℤ) - 1, y))
    have c1 : s1.card ≤ 2 * R + 1 := card_image_le.trans (by simp [Int.card_Icc]; omega)
    have c2 : s2.card ≤ R := card_image_le.trans (by simp [Int.card_Icc])
    have c3 : s3.card ≤ R := card_image_le.trans (by simp [Int.card_Icc])
    have h12 : (s1 ∪ (s2 ∪ s3)).card ≤ s1.card + (s2 ∪ s3).card := card_union_le s1 (s2 ∪ s3)
    have h23 : (s2 ∪ s3).card ≤ s2.card + s3.card := card_union_le s2 s3
    change (s1 ∪ (s2 ∪ s3)).card ≤ 5 * (R + 1)
    omega
  have hpt : ∀ w ∈ outerPlus R, |Gshift w * pR R w| ≤ 8192 / ((R : ℝ) + 1) ^ 3 := by
    intro w hw
    have ⟨hy, hmax, hy_le⟩ :
        1 ≤ w.2 ∧ ((R : ℝ) + 1) / 2 ≤ max |(w.1 + m : ℝ)| (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ (R : ℝ) + 1 := by
      simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
      rcases hw with ⟨x, _, rfl⟩ | (⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩)
      · refine ⟨by omega, le_max_of_le_right ?_, by push_cast; rfl⟩
        push_cast; linarith
      · refine ⟨hy'.1, le_max_of_le_left ?_, by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
        have hpos : (R : ℤ) + 1 ≤ 2 * ((R : ℤ) + 1 + m) := by omega
        have hposR : (R : ℝ) + 1 ≤ 2 * (((R : ℤ) + 1 : ℤ) + (m : ℝ)) := by exact_mod_cast hpos
        rw [abs_of_nonneg (by push_cast at hposR ⊢; linarith)]
        push_cast at hposR ⊢; linarith
      · refine ⟨hy'.1, le_max_of_le_left ?_, by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
        have hneg : (R : ℤ) + 1 ≤ -2 * (-(R : ℤ) - 1 + m) := by omega
        have hnegR : (R : ℝ) + 1 ≤ -2 * (((-(R : ℤ) - 1 : ℤ) : ℝ) + (m : ℝ)) := by exact_mod_cast hneg
        rw [abs_of_nonpos (by push_cast at hnegR ⊢; linarith)]
        push_cast at hnegR ⊢; linarith
    rw [abs_mul, abs_of_nonneg (pR_nonneg R w)]
    have hG : |Gshift w| ≤ 4 / ((R : ℝ) + 1) := by
      dsimp [Gshift]
      have h1 := Ginf_le_inv (x := w.1 + m) hy
      push_cast at h1
      calc |Ginf (w.1 + m, w.2)| ≤ 2 / max |(w.1 : ℝ) + (m : ℝ)| (w.2 : ℝ) := h1
        _ ≤ 2 / (((R : ℝ) + 1) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmax
        _ = 4 / ((R : ℝ) + 1) := by
            have hR0 : (R : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hR0]; ring
    have hP : pR R w ≤ 2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3 :=
      (pR_le hR hw).trans (by gcongr)
    calc |Gshift w| * pR R w
        ≤ (4 / ((R : ℝ) + 1)) * (2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3) :=
          mul_le_mul hG hP (pR_nonneg R w) (by positivity)
      _ = 8192 / ((R : ℝ) + 1) ^ 3 := by
          have : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
  calc |∑ w ∈ outerPlus R, Gshift w * pR R w|
      ≤ ∑ w ∈ outerPlus R, |Gshift w * pR R w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ outerPlus R, (8192 / ((R : ℝ) + 1) ^ 3) := Finset.sum_le_sum hpt
    _ = ((outerPlus R).card : ℝ) * (8192 / ((R : ℝ) + 1) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * ((R : ℝ) + 1)) * (8192 / ((R : ℝ) + 1) ^ 3) := by
        gcongr; exact_mod_cast hcard
    _ = 40960 / ((R : ℝ) + 1) ^ 2 := by
        have : (R : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]; ring

/-- Shifted 2D Hardy inequality on `[-K + m, K + m] × [1, K]`. -/
lemma hardy_2d_shift {K M : ℕ} {m : ℤ} (hKM : K + m.natAbs ≤ M) {f : Pt → ℝ}
    (hf0 : ∀ x : ℤ, f (x, 0) = 0) :
    ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (1 : ℤ) K, (f (x + m, y)) ^ 2 / (y : ℝ) ^ 2 ≤
    16 * ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 := by
  by_cases hK0 : K = 0
  · subst hK0
    have hempty : Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by ext y; simp
    simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK1 : 1 ≤ K := by omega
  have hcol : ∀ x ∈ Icc (-(K : ℤ)) K,
      ∑ y ∈ Icc (1 : ℤ) K, (f (x + m, y)) ^ 2 / (y : ℝ) ^ 2 ≤
      16 * ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x + m - 1, y)) ^ 2 := by
    intro x _
    have h1 := hardy_1d (fun y => f (x + m, y)) (by simpa using hf0 (x + m)) K
    have hlhs : ∑ y ∈ Icc (1 : ℤ) K, (f (x + m, y)) ^ 2 / (y : ℝ) ^ 2 =
        ∑ y ∈ Icc 1 K, (f (x + m, y)) ^ 2 / (y : ℝ) ^ 2 := by
      refine Finset.sum_nbij' (fun y => y.toNat) (fun y => (y : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y _; simp
      · intro y hy; simp only [mem_Icc] at hy
        have hyt : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
        have hytR : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast hyt
        rw [hyt, hytR]
    have hrhs : ∑ y ∈ Icc 1 K, (f (x + m, y) - f (x + m, (y - 1 : ℕ))) ^ 2 =
        ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x + m - 1, y)) ^ 2 := by
      refine Finset.sum_nbij' (fun y => (y : ℤ) - 1) (fun y => (y + 1).toNat) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y hy; simp only [mem_Icc] at hy
        simp only [rgrad, if_true, sub_add_cancel, show (y : ℤ) - 1 + 1 = (y : ℤ) by omega]
        rw [show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega]
    rw [hlhs]; exact h1.trans_eq (by rw [hrhs])
  calc ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (1 : ℤ) K, (f (x + m, y)) ^ 2 / (y : ℝ) ^ 2
      ≤ ∑ x ∈ Icc (-(K : ℤ)) K, 16 * ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x + m - 1, y)) ^ 2 :=
        Finset.sum_le_sum hcol
    _ = 16 * ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x + m - 1, y)) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 16 * ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsub : (Icc (-(K : ℤ)) K ×ˢ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ)).image (fun p => (true, p.1 + m - 1, p.2)) ⊆
            edges ((M : ℤ) + 1) := by
          intro e he; simp only [mem_image, mem_product, mem_Icc] at he
          rcases he with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          simp only [edges, hedges, mem_union, mem_product, mem_singleton, mem_Icc, true_and]; left; omega
        have hinj : Set.InjOn (fun p : Pt => (true, p.1 + m - 1, p.2))
            ((Icc (-(K : ℤ)) K ×ˢ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ) : Finset Pt) : Set Pt) := by
          rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
          simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext (by omega) h.2
        rw [← Finset.sum_product']
        rw [← Finset.sum_image (f := fun e => (rgrad f e) ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Unconditional **uniform-in-target** `O(log n)` discrepancy bound for OEIS A402155:
a single constant `C` holds simultaneously for all `n : ℕ` and all `m : ℤ`. -/
theorem log_bound_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (m : ℤ),
      |(c n m : ℝ) - (n : ℝ) * q m| ≤ C * Real.log ((n : ℝ) + 2) := by
  refine ⟨140000000, by norm_num, fun n m => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [c]; positivity
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨u, hbest⟩ := RotorDual.exists_best n
  obtain ⟨hcomp, hcal⟩ := RotorDual.best_iff.mp hbest
  obtain ⟨B, hB⟩ := hcomp
  let L : ℕ := Nat.sqrt n + 1
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ Nat.sqrt n := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have := Nat.lt_succ_sqrt n; rw [h] at this; omega)
    dsimp [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_sq : n ≤ L ^ 2 := by
    have := Nat.lt_succ_sqrt n; simpa [pow_two] using this.le
  let M : ℕ := max (max B.toNat (2 * L + 2 * m.natAbs + 2)) n
  have hBM : B ≤ (M : ℤ) := by
    have h1 : B.toNat ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hLM : 2 * L + 1 + m.natAbs ≤ M := by
    have h1 : 2 * L + 2 * m.natAbs + 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hmM : 2 * m.natAbs ≤ M := by
    have h1 : 2 * L + 2 * m.natAbs + 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hnM : n ≤ M := le_max_right _ _
  have hu_off : ∀ p, p ∉ box M → u p = 0 := inBox_to_box hB hBM
  have hu_inbox : RotorDual.InBox ((M : ℤ) + 1) u := by
    intro p hp; apply hu_off
    intro hb; apply hp
    rcases p with ⟨x, y⟩; simp only [RotorDual.verts, box, mem_product, mem_Icc] at hb ⊢; omega
  let f : Pt → ℝ := fun p => (u p : ℝ) - (n : ℝ) * GR M p
  let g : Pt → ℝ := fun p => f (p.1 + m, p.2)
  have hf_off : ∀ p, p ∉ box M → f p = 0 := fun p hp => by simp [f, hu_off p hp, GR_off hp]
  have hf0 : ∀ x : ℤ, f (x, 0) = 0 := fun x => hf_off (x, 0) (by simp [box])
  have hg0 : ∀ x : ℤ, g (x, 0) = 0 := fun x => hf0 (x + m)
  have hM_ge : 1 ≤ M := le_trans hn hnM
  -- Step 1: Energy bound `∑_{E(M+1)} (rgrad f)^2 ≤ 41088 * n`.
  have hGcmp_M : |q 0 - GR M (0, 1)| ≤ 20480 / ((M : ℝ) + 1) ^ 2 := by
    have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
    simpa [hq] using Ginf_sub_GR hM_ge
  have hEn_f : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 ≤ 41088 * (n : ℝ) := by
    have hexpand : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 =
        (n : ℝ) ^ 2 * GR M (0, 1) - (RotorDual.objective n u : ℝ) := by
      have h1 : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 =
          (∑ e ∈ edges ((M : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2) -
          2 * (n : ℝ) * (∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (fun p => (u p : ℝ)) e) +
          (n : ℝ) ^ 2 * (∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (GR M) e) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by
          have : rgrad f e = rgrad (fun p => (u p : ℝ)) e - (n : ℝ) * rgrad (GR M) e := by
            simp [rgrad_eq_sub, f]; ring
          rw [this]; ring
      have hdir : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2 =
          (RotorDual.dirichlet u : ℝ) := by
        rw [RotorDual.dirichlet_eq hu_inbox]; push_cast
        exact Finset.sum_congr rfl fun e _ => by rw [cast_grad]
      have hcross : ∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (fun p => (u p : ℝ)) e = (u (0, 1) : ℝ) := by
        rw [rby_parts_lap M (fun p hp => by simp [hu_off p hp]) (GR M)]
        have hcongr : ∑ v ∈ box M, lap (GR M) v * (u v : ℝ) =
            ∑ v ∈ box M, if v = (0, 1) then (u (0, 1) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
        rw [hcongr, Finset.sum_ite_eq']
        simp [show ((0 : ℤ), (1 : ℤ)) ∈ box M by simp [box]; omega]
      have hself : ∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (GR M) e = GR M (0, 1) := by
        rw [rby_parts_lap M (fun p hp => GR_off hp) (GR M)]
        have hcongr : ∑ v ∈ box M, lap (GR M) v * GR M v =
            ∑ v ∈ box M, if v = (0, 1) then GR M (0, 1) else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
        rw [hcongr, Finset.sum_ite_eq']
        simp [show ((0 : ℤ), (1 : ℤ)) ∈ box M by simp [box]; omega]
      rw [h1, hdir, hcross, hself, RotorDual.objective]; push_cast; ring
    have hatt : (RotorDual.objective n u : ℝ) = ((RotorDual.E n - n : ℤ) : ℝ) := by
      exact_mod_cast RotorDual.attained hbest
    have hdef := deficit_linear hn
    have hgap : (n : ℝ) ^ 2 * (GR M (0, 1) - q 0) ≤ 20480 * (n : ℝ) := by
      have h1 := (abs_le.mp hGcmp_M).1
      have h2 : (n : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
        have : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
        nlinarith
      calc (n : ℝ) ^ 2 * (GR M (0, 1) - q 0)
          ≤ (n : ℝ) ^ 2 * (20480 / ((M : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ ≤ (n : ℝ) ^ 2 * (20480 / (n : ℝ)) := by gcongr
        _ = 20480 * (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  -- Step 2: Shifted Green's representation for `g(p) = f(p.1 + m, p.2)` on every `box R`, `R ∈ [L, 2L]`.
  let t : Edge → ℝ := fun e => ((RotorDual.flow n e - RotorDual.grad u e : ℤ) : ℝ)
  let tm : Edge → ℝ := fun e => t (e.1, e.2.1 + m, e.2.2)
  have htm01 : ∀ e, 0 ≤ tm e ∧ tm e ≤ 1 := by
    intro e; rcases hcal (e.1, e.2.1 + m, e.2.2) with h | h <;> simp [tm, t, h]
  have hrepr_bound : ∀ R ∈ Icc L (2 * L),
      |g (0, 1)| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) + ∑ w ∈ outerPlus R, |g w| * pR R w := by
    intro R hR
    simp only [mem_Icc] at hR
    have hR1 : 1 ≤ R := by omega
    have hgr := green_repr hR1 hg0
    have hvol : ∑ v ∈ box R, GR R v * lap g v = - ∑ e ∈ edges ((R : ℤ) + 1), tm e * rgrad (GR R) e := by
      have hbp := rby_parts_box R (fun p hp => GR_off hp) tm
      have hcongr : ∑ v ∈ box R, GR R v * lap g v =
          - ∑ v ∈ box R, (tm (false, v.1, v.2 - 1) - tm (false, v.1 - 1, v.2 - 1) +
            tm (true, v.1 - 1, v.2 - 1) - tm (true, v.1 - 1, v.2)) * GR R v := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ hv => ?_
        have hy : 1 ≤ y := (mem_Icc.mp (mem_product.mp hv).2).1
        have hlap_g : lap g (x, y) = lap (fun p => (u p : ℝ)) (x + m, y) - (n : ℝ) * lap (GR M) (x + m, y) := by
          dsimp [lap, g, f]
          have h1 : x + 1 + m = x + m + 1 := by omega
          have h2 : x - 1 + m = x + m - 1 := by omega
          rw [h1, h2]; ring
        have hvM : (x + m, y) ∈ box M := by
          simp only [box, mem_product, mem_Icc] at hv ⊢; omega
        rw [hlap_g, GR_lap hvM]
        have hdiv := RotorDual.divergence n (x + m) y hy
        simp only [RotorCycles.injection] at hdiv
        have hdivR : (RotorDual.flow n (false, x + m, y - 1) : ℝ) - RotorDual.flow n (false, x + m - 1, y - 1) +
            RotorDual.flow n (true, x + m - 1, y - 1) - RotorDual.flow n (true, x + m - 1, y) =
            if (x + m, y) = (0, 1) then (n : ℝ) else 0 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hdiv
          push_cast at this; simpa using this
        have ht_div : tm (false, x, y - 1) - tm (false, x - 1, y - 1) +
            tm (true, x - 1, y - 1) - tm (true, x - 1, y) =
            (if (x + m, y) = (0, 1) then (n : ℝ) else 0) - lap (fun p => (u p : ℝ)) (x + m, y) := by
          dsimp [tm, t]
          have e1 : x - 1 + m = x + m - 1 := by omega
          rw [e1]; push_cast
          have hgu : (RotorDual.grad u (false, x + m, y - 1) : ℝ) - RotorDual.grad u (false, x + m - 1, y - 1) +
              RotorDual.grad u (true, x + m - 1, y - 1) - RotorDual.grad u (true, x + m - 1, y) =
              lap (fun p => (u p : ℝ)) (x + m, y) := by
            simp only [cast_grad, rgrad, lap, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]; ring
          linarith
        have hmul : (n : ℝ) * (if (x + m, y) = (0, 1) then (1 : ℝ) else 0) =
            if (x + m, y) = (0, 1) then (n : ℝ) else 0 := by
          split_ifs <;> ring
        rw [hmul]
        have hneg : lap (fun p => (u p : ℝ)) (x + m, y) - (if (x + m, y) = (0, 1) then (n : ℝ) else 0) =
            -(tm (false, x, y - 1) - tm (false, x - 1, y - 1) +
              tm (true, x - 1, y - 1) - tm (true, x - 1, y)) := by linarith
        rw [hneg]; ring
      rw [hcongr, ← hbp]
    rw [hvol] at hgr
    have hvol_le : |∑ e ∈ edges ((R : ℤ) + 1), tm e * rgrad (GR R) e| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) := by
      calc |∑ e ∈ edges ((R : ℤ) + 1), tm e * rgrad (GR R) e|
          ≤ ∑ e ∈ edges ((R : ℤ) + 1), |tm e * rgrad (GR R) e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [abs_mul, abs_of_nonneg (htm01 e).1]
            nlinarith [abs_nonneg (rgrad (GR R) e), (htm01 e).2]
        _ ≤ 25000 * Real.log ((R : ℝ) + 2) := GR_l1_grad hR1
        _ ≤ 25000 * Real.log (2 * (L : ℝ) + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hRL : (R : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hR.2
            exact Real.log_le_log (by positivity) (by linarith)
    have hbdry_le : |∑ w ∈ outerPlus R, g w * pR R w| ≤ ∑ w ∈ outerPlus R, |g w| * pR R w := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_nonneg (pR_nonneg R w)]
    rw [hgr]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hvol_le hbdry_le)
  -- Step 3: Average over `R ∈ Icc L (2 * L)` and apply shifted Hardy + Cauchy-Schwarz.
  have havg : ((L : ℝ) + 1) * |g (0, 1)| ≤
      ((L : ℝ) + 1) * (25000 * Real.log (2 * (L : ℝ) + 2)) +
      ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |g w| * pR R w := by
    have hcard : ((Icc L (2 * L)).card : ℝ) = (L : ℝ) + 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * L + 1 - L = L + 1)
    calc ((L : ℝ) + 1) * |g (0, 1)|
        = ∑ _R ∈ Icc L (2 * L), |g (0, 1)| := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ R ∈ Icc L (2 * L), (25000 * Real.log (2 * (L : ℝ) + 2) + ∑ w ∈ outerPlus R, |g w| * pR R w) :=
          Finset.sum_le_sum hrepr_bound
      _ = ((L : ℝ) + 1) * (25000 * Real.log (2 * (L : ℝ) + 2)) +
          ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |g w| * pR R w := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hbdry_sum : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |g w| * pR R w ≤ 67000000 * ((L : ℝ) + 1) := by
    let K : ℕ := 2 * L + 1
    let Bset : Finset Pt := Icc (-(K : ℤ)) K ×ˢ Icc (1 : ℤ) K
    have hdisj : Set.PairwiseDisjoint (Icc L (2 * L) : Set ℕ) outerPlus := by
      intro R1 _ R2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w h1 h2
      have hrho : ∀ R : ℕ, w ∈ outerPlus R → max w.1.natAbs w.2.toNat = R + 1 := by
        intro R hw; simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
        rcases hw with ⟨x, hx, rfl⟩ | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> omega
      have := (hrho R1 h1).symm.trans (hrho R2 h2)
      omega
    have hsub : (Icc L (2 * L)).biUnion outerPlus ⊆ Bset := by
      intro w hw; simp only [mem_biUnion, mem_Icc, outerPlus, mem_union, mem_image] at hw
      rcases hw with ⟨R, hR, ⟨x, hx, rfl⟩ | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)⟩ <;>
        (simp only [Bset, mem_product, mem_Icc, K]; omega)
    have hstep1 : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |g w| * pR R w ≤
        ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, (2048 / (L : ℝ) ^ 3) * ((|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun R hR => Finset.sum_le_sum fun w hw => ?_
      have hRL : L ≤ R := (mem_Icc.mp hR).1
      have hR1 : 1 ≤ R := by omega
      have hy : 1 ≤ w.2 := by
        simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
        rcases hw with ⟨_, _, rfl⟩ | (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) <;> omega
      have hy_pos : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast (by omega : 0 < w.2)
      have hy0 : (w.2 : ℝ) ≠ 0 := hy_pos.ne'
      have hp := pR_le hR1 hw
      have hden : (L : ℝ) ^ 3 ≤ ((R : ℝ) + 1) ^ 3 := by
        have : (L : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast (by omega : L ≤ R + 1)
        gcongr
      have hp' : pR R w ≤ 2048 * (w.2 : ℝ) / (L : ℝ) ^ 3 :=
        hp.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      calc |g w| * pR R w ≤ |g w| * (2048 * (w.2 : ℝ) / (L : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
        _ = (2048 / (L : ℝ) ^ 3) * ((|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) := by
            field_simp [hy0]
    have hstep2 : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, (2048 / (L : ℝ) ^ 3) * ((|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) ≤
        (2048 / (L : ℝ) ^ 3) * ∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 := by
      rw [← Finset.sum_biUnion hdisj, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => by
          have : 1 ≤ w.2 := (mem_Icc.mp (mem_product.mp hw).2).1
          have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast (by omega : 0 < w.2)
          positivity)
        (by positivity)
    have hhardy : ∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) ^ 2 ≤ 657408 * (L : ℝ) ^ 2 := by
      have hh := hardy_2d_shift (K := K) (M := M) (m := m) hLM hf0
      rw [← Finset.sum_product'] at hh
      have hconv : ∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) ^ 2 = ∑ w ∈ Bset, (f (w.1 + m, w.2)) ^ 2 / (w.2 : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by dsimp [g]; rw [div_pow, sq_abs]
      rw [hconv]
      have hnL : (n : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hL_sq
      nlinarith
    have hwt : ∑ w ∈ Bset, ((w.2 : ℝ) ^ 2) ^ 2 ≤ 1600 * (L : ℝ) ^ 6 := by
      have hcard_x : ((Icc (-(K : ℤ)) K).card : ℝ) ≤ 6 * (L : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((K : ℤ) + 1 - -(K : ℤ)).toNat ≤ 6 * L)
      have hcard_y : ((Icc (1 : ℤ) K).card : ℝ) ≤ 3 * (L : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((K : ℤ) + 1 - 1).toNat ≤ 3 * L)
      have hy4 : ∀ y ∈ Icc (1 : ℤ) K, ((y : ℝ) ^ 2) ^ 2 ≤ (3 * (L : ℝ)) ^ 4 := by
        intro y hy
        have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1 |>.trans' (by norm_num)
        have hyl : (y : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hy).2; omega : y ≤ 3 * L)
        have h4 : (y : ℝ) ^ 4 ≤ (3 * (L : ℝ)) ^ 4 := pow_le_pow_left₀ hy0 hyl 4
        linarith [show ((y : ℝ) ^ 2) ^ 2 = (y : ℝ) ^ 4 by ring]
      rw [show Bset = Icc (-(K : ℤ)) K ×ˢ Icc (1 : ℤ) K from rfl, Finset.sum_product]
      calc ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (1 : ℤ) K, ((y : ℝ) ^ 2) ^ 2
          ≤ ∑ _x ∈ Icc (-(K : ℤ)) K, ((Icc (1 : ℤ) K).card : ℝ) * (3 * (L : ℝ)) ^ 4 :=
            Finset.sum_le_sum fun _ _ => (Finset.sum_le_sum hy4).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
        _ = ((Icc (-(K : ℤ)) K).card : ℝ) * (((Icc (1 : ℤ) K).card : ℝ) * (3 * (L : ℝ)) ^ 4) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (L : ℝ)) * ((3 * (L : ℝ)) * (3 * (L : ℝ)) ^ 4) := by gcongr
        _ = 1458 * (L : ℝ) ^ 6 := by ring
        _ ≤ 1600 * (L : ℝ) ^ 6 := by
            have hL6 : (0 : ℝ) ≤ (L : ℝ) ^ 6 := by positivity
            linarith
    have hcs : (∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) ^ 2 ≤ (32440 * (L : ℝ) ^ 4) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Bset (fun w => |g w| / (w.2 : ℝ)) (fun w => (w.2 : ℝ) ^ 2)
      calc _ ≤ (657408 * (L : ℝ) ^ 2) * (1600 * (L : ℝ) ^ 6) :=
            h.trans (mul_le_mul hhardy hwt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        _ = 1051852800 * (L : ℝ) ^ 8 := by ring
        _ ≤ (32440 * (L : ℝ) ^ 4) ^ 2 := by
            have hL8 : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
            have hr : (32440 * (L : ℝ) ^ 4) ^ 2 = 1052353600 * (L : ℝ) ^ 8 := by ring
            linarith
    have hcs' : ∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 ≤ 32440 * (L : ℝ) ^ 4 := by
      have hnn : 0 ≤ ∑ w ∈ Bset, (|g w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 :=
        Finset.sum_nonneg fun w hw => by
          have : 1 ≤ w.2 := (mem_Icc.mp (mem_product.mp hw).2).1
          have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast (by omega : 0 < w.2)
          positivity
      nlinarith only [hcs, hnn, show (0 : ℝ) ≤ 32440 * (L : ℝ) ^ 4 by positivity]
    calc ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |g w| * pR R w
        ≤ (2048 / (L : ℝ) ^ 3) * (32440 * (L : ℝ) ^ 4) :=
          hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hcs' (by positivity)))
      _ = 66437120 * (L : ℝ) := by field_simp [hL_pos.ne']; ring
      _ ≤ 67000000 * ((L : ℝ) + 1) := by linarith
  have hg_le : |f (m, 1)| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) + 67000000 := by
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hgm : g (0, 1) = f (m, 1) := by simp [g]
    rw [hgm] at havg
    nlinarith [havg, hbdry_sum]
  -- Step 4: Transfer from `f(m,1)` to `c(n,m) - n * q m`.
  have hread : |(c n m : ℝ) - (u (m, 1) : ℝ)| ≤ 1 := by
    have := RotorDual.read_all hbest m
    rw [abs_le]; rcases this with h | h <;> (have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; constructor <;> linarith)
  have hM_tail : (n : ℝ) * |GR M (m, 1) - q m| ≤ 40960 := by
    have h1 : (n : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
      nlinarith
    have h2 : |GR M (m, 1) - q m| ≤ 40960 / ((M : ℝ) + 1) ^ 2 := by
      rw [abs_sub_comm]; exact Ginf_sub_GR_at hM_ge hmM
    calc (n : ℝ) * |GR M (m, 1) - q m|
        ≤ (n : ℝ) * (40960 / ((M : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (n : ℝ) * (40960 / (n : ℝ)) := by gcongr
      _ = 40960 := by field_simp [hn_pos.ne']
  have hlog_le : Real.log (2 * (L : ℝ) + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have hL_le_n : (L : ℝ) ≤ (n : ℝ) + 1 := by
      have : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      exact_mod_cast (by dsimp [L]; omega : L ≤ n + 1)
    have harg : 2 * (L : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    calc Real.log (2 * (L : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
          Real.log_le_log (by positivity) harg
      _ = 2 * Real.log ((n : ℝ) + 2) := Real.log_pow _ 2
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith [hn_pos])
  have htri : |(c n m : ℝ) - (n : ℝ) * q m| ≤
      |(c n m : ℝ) - (u (m, 1) : ℝ)| + |f (m, 1)| + (n : ℝ) * |GR M (m, 1) - q m| := by
    have hid : (c n m : ℝ) - (n : ℝ) * q m =
        ((c n m : ℝ) - (u (m, 1) : ℝ)) + f (m, 1) + (n : ℝ) * (GR M (m, 1) - q m) := by
      dsimp [f]; ring
    rw [hid]
    calc _ ≤ |((c n m : ℝ) - (u (m, 1) : ℝ)) + f (m, 1)| + |(n : ℝ) * (GR M (m, 1) - q m)| := abs_add_le _ _
      _ ≤ |(c n m : ℝ) - (u (m, 1) : ℝ)| + |f (m, 1)| + (n : ℝ) * |GR M (m, 1) - q m| := by
          have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_pos hn_pos
          rw [abs_mul, hn_abs]
          linarith [abs_add_le ((c n m : ℝ) - (u (m, 1) : ℝ)) (f (m, 1))]
  linarith [htri, hread, hg_le, hM_tail, hlog_le, hlog_ge]

/-- Uniform-in-target logarithmic doubling bound: `|c(2n, m) - 2 c(n, m)| ≤ C log(n + 2)`. -/
theorem doubling_log_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (m : ℤ),
      |(c (2 * n) m : ℝ) - 2 * (c n m : ℝ)| ≤ C * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, h⟩ := log_bound_uniform
  refine ⟨4 * C, by linarith, fun n m => ?_⟩
  have h1 := h (2 * n) m
  have h2 := h n m
  have hlog : Real.log ((2 * n : ℕ) + 2 : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have harg : ((2 * n : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    calc Real.log (((2 * n : ℕ) : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
          Real.log_le_log (by positivity) harg
      _ = 2 * Real.log ((n : ℝ) + 2) := Real.log_pow _ 2
  have hid : (c (2 * n) m : ℝ) - 2 * (c n m : ℝ) =
      ((c (2 * n) m : ℝ) - ((2 * n : ℕ) : ℝ) * q m) - 2 * ((c n m : ℝ) - (n : ℝ) * q m) := by
    push_cast; ring
  rw [hid]
  have habs := abs_sub ((c (2 * n) m : ℝ) - ((2 * n : ℕ) : ℝ) * q m) (2 * ((c n m : ℝ) - (n : ℝ) * q m))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  nlinarith

/-- Self-contained two-sided linear order for Ho2ru's energy deficit:
`0 ≤ n^2 * q 0 - (E n - n) ≤ 20608 * n` for all `n ≥ 1`. -/
theorem energyDeficit_two_sided {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) ∧
    (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) ≤ 20608 * (n : ℝ) := by
  refine ⟨?_, deficit_linear hn⟩
  obtain ⟨C, hC, hlog⟩ := log_bound_zero
  -- Upper bound `E N - N ≤ N^2 * q 0 + 2 * C * N * log (N + 2)` from `RotorDual.integral`.
  have hE_upper : ∀ N : ℕ, ((RotorDual.E N - N : ℤ) : ℝ) ≤
      (N : ℝ) ^ 2 * q 0 + 2 * C * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
    intro N
    have hint := RotorDual.integral N
    have hE_le : ((RotorDual.E N - N : ℤ) : ℝ) ≤ ∑ j ∈ range N, (2 * (c j 0 : ℝ)) := by
      have hpos : (0 : ℤ) ≤ ∑ j ∈ range N, RotorDual.posMark (a (j + 1)) :=
        Finset.sum_nonneg fun j _ => by unfold RotorDual.posMark; split_ifs <;> omega
      have hZ : RotorDual.E N - (N : ℤ) ≤ ∑ j ∈ range N, (2 * (c j 0 : ℤ)) := by
        rw [hint, ← Finset.mul_sum]; omega
      have hR : ((RotorDual.E N - (N : ℤ) : ℤ) : ℝ) ≤ ((∑ j ∈ range N, (2 * (c j 0 : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hZ
      simpa [Int.cast_sum] using hR
    have hsum_c : ∑ j ∈ range N, (2 * (c j 0 : ℝ)) ≤
        (N : ℝ) ^ 2 * q 0 + 2 * C * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
      have hterm : ∀ j ∈ range N, 2 * (c j 0 : ℝ) ≤
          2 * (j : ℝ) * q 0 + 2 * C * Real.log ((N : ℝ) + 2) := by
        intro j hj
        have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp hj).le
        have h1 := (abs_le.mp (hlog j)).2
        have hl : Real.log ((j : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        nlinarith
      have hq0 : 0 ≤ q 0 := by
        have hq : q 0 = Ginf (0, 1) := by rw [Ginf_row1]; simp [q, lam]
        rw [hq]; unfold Ginf; rw [if_neg (by omega)]
        apply mul_nonneg (by positivity)
        apply intervalIntegral.integral_nonneg Real.pi_pos.le
        intro t _; simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
        exact pow_nonneg (lam_bounds t).1.le _
      have hsum_j : ∑ j ∈ range N, (2 * (j : ℝ)) ≤ (N : ℝ) ^ 2 := by
        have hnat : 2 * ∑ j ∈ range N, j = N * (N - 1) := by
          simpa [mul_comm] using Finset.sum_range_id_mul_two N
        have hR : ∑ j ∈ range N, (2 * (j : ℝ)) = ((N * (N - 1) : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
          have hcast : ((2 * ∑ j ∈ range N, j : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [Nat.cast_sum] using hcast
        rw [hR]
        have hle : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
        have hleR : ((N * (N - 1) : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at hleR ⊢
        rw [sq]; exact hleR
      calc ∑ j ∈ range N, (2 * (c j 0 : ℝ))
          ≤ ∑ j ∈ range N, (2 * (j : ℝ) * q 0 + 2 * C * Real.log ((N : ℝ) + 2)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ range N, (2 * (j : ℝ))) * q 0 + (N : ℝ) * (2 * C * Real.log ((N : ℝ) + 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ 2 * q 0 + 2 * C * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hsum_j hq0]
    exact hE_le.trans hsum_c
  -- Super-quadratic scaling: `k^2 * (E n - n) ≤ E (k * n) - k * n` for all `k : ℕ`.
  have hsuper : ∀ k : ℕ, (k : ℝ) ^ 2 * ((RotorDual.E n - n : ℤ) : ℝ) ≤
      ((RotorDual.E (k * n) - (k * n : ℕ) : ℤ) : ℝ) := by
    intro k
    obtain ⟨u, hu⟩ := RotorDual.exists_best n
    obtain ⟨R, hR⟩ := hu.1
    let ku : Pt → ℤ := fun p => (k : ℤ) * u p
    have hku_box : RotorDual.InBox R ku := fun p hp => by simp [ku, hR p hp]
    have hgrad : ∀ e, RotorDual.grad ku e = (k : ℤ) * RotorDual.grad u e := fun ⟨b, x, y⟩ => by
      cases b <;> simp [RotorDual.grad, ku] <;> ring
    have hdir : RotorDual.dirichlet ku = (k : ℤ) ^ 2 * RotorDual.dirichlet u := by
      rw [RotorDual.dirichlet_eq hku_box, RotorDual.dirichlet_eq hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [hgrad]; ring
    have hobj : RotorDual.objective (k * n) ku = (k : ℤ) ^ 2 * RotorDual.objective n u := by
      simp only [RotorDual.objective, ku, hdir]; push_cast; ring
    have hwk := RotorDual.weak (k * n) ⟨R, hku_box⟩
    have hatt := RotorDual.attained hu
    have hZ : (k : ℤ) ^ 2 * (RotorDual.E n - n) ≤ RotorDual.E (k * n) - (k * n : ℕ) := by
      rw [hobj, hatt] at hwk; exact hwk
    exact_mod_cast hZ
  -- Let `k → ∞` via `log (k * n + 2) ≤ sqrt (k * n + 2)` or `log x ≤ x`: actually `log (k*n+2) / k → 0`
  -- using elementary `log t ≤ 2 * sqrt t` (since `log (sqrt t) ≤ sqrt t`!).
  by_contra hneg
  push Not at hneg
  set δ : ℝ := ((RotorDual.E n - n : ℤ) : ℝ) - (n : ℝ) ^ 2 * q 0
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Choose `k : ℕ` large enough that `4 * C * n * sqrt(k * n + 2) < k * δ`.
  -- Note `Real.log (x) = 2 * Real.log (sqrt x) ≤ 2 * sqrt x` for `x > 0`.
  have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos hs).trans (by linarith)
    have h2 : Real.log ((Real.sqrt x) ^ 2) = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_pow]; push_cast; ring
    rw [Real.sq_sqrt hx.le] at h2
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ) ^ 2 + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [sq_nonneg (4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ)]
  have hsc := hsuper k
  have hup := hE_upper (k * n)
  have hcomb : (k : ℝ) ^ 2 * δ ≤ 2 * C * ((k * n : ℕ) : ℝ) * Real.log (((k * n : ℕ) : ℝ) + 2) := by
    dsimp [δ]; push_cast at hup hsc ⊢; nlinarith
  have hkn_le : ((k * n : ℕ) : ℝ) + 2 ≤ (k : ℝ) * ((n : ℝ) + 2) := by
    push_cast; nlinarith [show (1 : ℝ) ≤ (k : ℝ) by linarith [sq_nonneg (4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ)]]
  have hlog_k : Real.log (((k * n : ℕ) : ℝ) + 2) ≤ 2 * Real.sqrt (k : ℝ) * Real.sqrt ((n : ℝ) + 2) := by
    calc Real.log (((k * n : ℕ) : ℝ) + 2)
        ≤ 2 * Real.sqrt (((k * n : ℕ) : ℝ) + 2) := hlog_sqrt _ (by positivity)
      _ ≤ 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkn_le) (by norm_num)
      _ = 2 * Real.sqrt (k : ℝ) * Real.sqrt ((n : ℝ) + 2) := by
          rw [Real.sqrt_mul hk_pos.le]; ring
  have hbound : (k : ℝ) ^ 2 * δ ≤ 4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_k (show 0 ≤ 2 * C * ((k * n : ℕ) : ℝ) by positivity)
    push_cast at h1 hcomb
    linarith
  have hdiv : Real.sqrt (k : ℝ) ≤ 4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ := by
    rw [le_div_iff₀ hδ]
    have hsqk : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hksq_pos : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos (Real.sqrt_pos.mpr hk_pos)
    have hmul : (Real.sqrt (k : ℝ) * δ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        (4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2)) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hid : (Real.sqrt (k : ℝ) * δ) * ((k : ℝ) * Real.sqrt (k : ℝ)) = (k : ℝ) ^ 2 * δ := by
        calc (Real.sqrt (k : ℝ) * δ) * ((k : ℝ) * Real.sqrt (k : ℝ))
            = (k : ℝ) * (Real.sqrt (k : ℝ)) ^ 2 * δ := by ring
          _ = (k : ℝ) ^ 2 * δ := by rw [hsqk]; ring
      linarith
    exact le_of_mul_le_mul_right hmul hksq_pos
  have hsq_bad : (k : ℝ) ≤ (4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ) ^ 2 := by
    calc (k : ℝ) = (Real.sqrt (k : ℝ)) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
      _ ≤ (4 * C * (n : ℝ) * Real.sqrt ((n : ℝ) + 2) / δ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
  linarith

end RotorLog
end
