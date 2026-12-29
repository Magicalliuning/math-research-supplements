import Optimal
import GreenGrad
import GreenInf

/-!
# Unconditional `O(log n)` discrepancy bound for OEIS A402155

Combining the exact compact integer Dirichlet principle (`Optimal.lean`) with the
explicit rectangle Green's function (`GreenRect.lean`), Hardy's inequality on the
half-plane, and dyadic Caccioppoli estimates, we prove unconditionally:

    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(c n 0 : ℝ) - n * q 0| ≤ C * Real.log (n + 2)

This improves the rigorous discrepancy bound from `O(sqrt n)` (PR #399846) to
`O(log n)`.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Discrete 1D Hardy inequality: for `g 0 = 0`,
`∑_{y=1}^K g(y)^2 / y^2 ≤ 16 * ∑_{y=1}^K (g(y) - g(y-1))^2`. -/
lemma hardy_1d (g : ℕ → ℝ) (hg0 : g 0 = 0) (K : ℕ) :
    ∑ y ∈ Icc 1 K, (g y) ^ 2 / (y : ℝ) ^ 2 ≤
    16 * ∑ y ∈ Icc 1 K, (g y - g (y - 1)) ^ 2 := by
  set S : ℝ := ∑ y ∈ Icc 1 K, (g y) ^ 2 / (y : ℝ) ^ 2
  set D : ℝ := ∑ y ∈ Icc 1 K, (g y - g (y - 1)) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htele : ∀ m : ℕ,
      ∑ y ∈ Icc 1 m, (g y) ^ 2 * (1 / ((y : ℝ) - 1 / 2) - 1 / ((y : ℝ) + 1 / 2)) =
      (∑ y ∈ Icc 1 m, ((g y) ^ 2 - (g (y - 1)) ^ 2) / ((y : ℝ) - 1 / 2)) -
      (g m) ^ 2 / ((m : ℝ) + 1 / 2) := by
    intro m
    induction m with
    | zero => simp [hg0]
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext y; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hhalf : (m : ℝ) + 1 - 1 / 2 = (m : ℝ) + 1 / 2 := by ring
      rw [hhalf]; ring
  have hS_le : S ≤ ∑ y ∈ Icc 1 K, ((g y) ^ 2 - (g (y - 1)) ^ 2) / ((y : ℝ) - 1 / 2) := by
    have hstep1 : S ≤ ∑ y ∈ Icc 1 K, (g y) ^ 2 * (1 / ((y : ℝ) - 1 / 2) - 1 / ((y : ℝ) + 1 / 2)) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1
      have hdiff : 1 / ((y : ℝ) ^ 2) ≤ 1 / ((y : ℝ) - 1 / 2) - 1 / ((y : ℝ) + 1 / 2) := by
        have hpos1 : (0 : ℝ) < (y : ℝ) - 1 / 2 := by linarith
        have hpos2 : (0 : ℝ) < (y : ℝ) + 1 / 2 := by linarith
        have heq : 1 / ((y : ℝ) - 1 / 2) - 1 / ((y : ℝ) + 1 / 2) = 1 / ((y : ℝ) ^ 2 - 1 / 4) := by
          rw [div_sub_div _ _ hpos1.ne' hpos2.ne']; congr 1 <;> ring
        rw [heq]
        exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
      calc (g y) ^ 2 / (y : ℝ) ^ 2 = (g y) ^ 2 * (1 / (y : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
    have hbd : 0 ≤ (g K) ^ 2 / ((K : ℝ) + 1 / 2) := by positivity
    linarith [htele K]
  have hS_cs : S ≤ 4 * ∑ y ∈ Icc 1 K, (|g y| / (y : ℝ)) * |g y - g (y - 1)| := by
    refine hS_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1
    have hpos : (0 : ℝ) < (y : ℝ) - 1 / 2 := by linarith
    have hnum : (g y) ^ 2 - (g (y - 1)) ^ 2 ≤ 2 * |g y| * |g y - g (y - 1)| := by
      have hid : (g y) ^ 2 - (g (y - 1)) ^ 2 = 2 * g y * (g y - g (y - 1)) - (g y - g (y - 1)) ^ 2 := by ring
      have h1 : g y * (g y - g (y - 1)) ≤ |g y| * |g y - g (y - 1)| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [sq_nonneg (g y - g (y - 1))]
    have hinv : 1 / ((y : ℝ) - 1 / 2) ≤ 2 / (y : ℝ) := by
      rw [div_le_div_iff₀ hpos (by linarith)]; linarith
    calc ((g y) ^ 2 - (g (y - 1)) ^ 2) / ((y : ℝ) - 1 / 2)
        ≤ (2 * |g y| * |g y - g (y - 1)|) * (1 / ((y : ℝ) - 1 / 2)) := by
          rw [← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ (2 * |g y| * |g y - g (y - 1)|) * (2 / (y : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * ((|g y| / (y : ℝ)) * |g y - g (y - 1)|) := by ring
  have hcs : (∑ y ∈ Icc 1 K, (|g y| / (y : ℝ)) * |g y - g (y - 1)|) ^ 2 ≤ S * D := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 K) (fun y => |g y| / (y : ℝ)) (fun y => |g y - g (y - 1)|)
    simpa [S, D, div_pow, sq_abs] using this
  have hsq : S ^ 2 ≤ 16 * S * D := by
    have : S ^ 2 ≤ (4 * ∑ y ∈ Icc 1 K, (|g y| / (y : ℝ)) * |g y - g (y - 1)|) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- Half-plane 2D Hardy inequality from `L²` Dirichlet energy. -/
lemma hardy_2d {K M : ℕ} (hKM : K ≤ M) {f : Pt → ℝ} (hf0 : ∀ x : ℤ, f (x, 0) = 0) :
    ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (1 : ℤ) K, (f (x, y)) ^ 2 / (y : ℝ) ^ 2 ≤
    16 * ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 := by
  by_cases hK0 : K = 0
  · subst hK0
    have hempty : Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by ext y; simp
    simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK1 : 1 ≤ K := by omega
  have hcol : ∀ x ∈ Icc (-(K : ℤ)) K,
      ∑ y ∈ Icc (1 : ℤ) K, (f (x, y)) ^ 2 / (y : ℝ) ^ 2 ≤
      16 * ∑ y ∈ Icc (0 : ℤ) (K - 1 : ℕ), (rgrad f (true, x - 1, y)) ^ 2 := by
    intro x _
    have h1 := hardy_1d (fun y => f (x, y)) (by simpa using hf0 x) K
    have hlhs : ∑ y ∈ Icc (1 : ℤ) K, (f (x, y)) ^ 2 / (y : ℝ) ^ 2 =
        ∑ y ∈ Icc 1 K, (f (x, y)) ^ 2 / (y : ℝ) ^ 2 := by
      refine Finset.sum_nbij' (fun y => y.toNat) (fun y => (y : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y _; simp
      · intro y hy; simp only [mem_Icc] at hy
        have hyt : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
        have hytR : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast hyt
        rw [hyt, hytR]
    have hrhs : ∑ y ∈ Icc 1 K, (f (x, y) - f (x, (y - 1 : ℕ))) ^ 2 =
        ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x - 1, y)) ^ 2 := by
      refine Finset.sum_nbij' (fun y => (y : ℤ) - 1) (fun y => (y + 1).toNat) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y hy; simp only [mem_Icc] at hy; omega
      · intro y hy; simp only [mem_Icc] at hy
        simp only [rgrad, if_true, sub_add_cancel, show (y : ℤ) - 1 + 1 = (y : ℤ) by omega]
        rw [show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega]
    rw [hlhs]; exact h1.trans_eq (by rw [hrhs])
  calc ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (1 : ℤ) K, (f (x, y)) ^ 2 / (y : ℝ) ^ 2
      ≤ ∑ x ∈ Icc (-(K : ℤ)) K, 16 * ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x - 1, y)) ^ 2 :=
        Finset.sum_le_sum hcol
    _ = 16 * ∑ x ∈ Icc (-(K : ℤ)) K, ∑ y ∈ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ), (rgrad f (true, x - 1, y)) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 16 * ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsub : (Icc (-(K : ℤ)) K ×ˢ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ)).image (fun p => (true, p.1 - 1, p.2)) ⊆
            edges ((M : ℤ) + 1) := by
          intro e he; simp only [mem_image, mem_product, mem_Icc] at he
          rcases he with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          simp only [edges, hedges, mem_union, mem_product, mem_singleton, mem_Icc, true_and]; left; omega
        have hinj : Set.InjOn (fun p : Pt => (true, p.1 - 1, p.2))
            ((Icc (-(K : ℤ)) K ×ˢ Icc (0 : ℤ) ((K - 1 : ℕ) : ℤ) : Finset Pt) : Set Pt) := by
          rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
          simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext (by omega) h.2
        rw [← Finset.sum_product']
        rw [← Finset.sum_image (f := fun e => (rgrad f e) ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Every compact `u` in `RotorDual.verts B` vanishes outside `box B`. -/
lemma inBox_to_box {B : ℤ} {u : Pt → ℤ} (hu : RotorDual.InBox B u) {M : ℕ} (hBM : B ≤ M) :
    ∀ p, p ∉ box M → u p = 0 := by
  intro p hp; apply hu
  intro hv; apply hp
  rcases p with ⟨x, y⟩
  simp only [RotorDual.verts, box, mem_product, mem_Icc] at hv ⊢
  omega

/-- Cast compatibility between `RotorDual.grad` and `RotorLog.rgrad`. -/
lemma cast_grad (u : Pt → ℤ) (e : Edge) :
    (RotorDual.grad u e : ℝ) = rgrad (fun p => (u p : ℝ)) e := by
  rcases e with ⟨b, x, y⟩; cases b <;> simp [RotorDual.grad, rgrad]

/-- Energy edge count bound for `edges (R + 1)`. -/
lemma edges_card_le {R : ℕ} (hR : 1 ≤ R) : (edges ((R : ℤ) + 1)).card ≤ 32 * R ^ 2 := by
  rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
  simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
  have ha : ((R : ℤ) + 1 - 1 + 1 - -((R : ℤ) + 1)).toNat = 2 * R + 2 := by omega
  have hb : ((R : ℤ) + 1 + 1 - 0).toNat = R + 2 := by omega
  have hc : ((R : ℤ) + 1 + 1 - -((R : ℤ) + 1)).toNat = 2 * R + 3 := by omega
  have hd : ((R : ℤ) + 1 - 1 + 1 - 0).toNat = R + 1 := by omega
  rw [ha, hb, hc, hd]; nlinarith

/-- Linear upper bound on the energy deficit `n^2 * q 0 - (E n - n) ≤ 20512 * n`. -/
theorem deficit_linear {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) ≤ 20608 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let R0 : ℕ := Nat.sqrt n + 1
  have hR0_ge : 1 ≤ R0 := by omega
  have hR0_sq_ge : n ≤ R0 ^ 2 := by
    have h1 : n < R0 ^ 2 := by
      dsimp [R0]; simpa [pow_two] using Nat.lt_succ_sqrt n
    omega
  have hR0_sq_le : R0 ^ 2 ≤ 4 * n := by
    have hsq : 1 ≤ Nat.sqrt n := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have := Nat.lt_succ_sqrt n; rw [h] at this; omega)
    have h1 : R0 ≤ 2 * Nat.sqrt n := by dsimp [R0]; omega
    have h2 : (Nat.sqrt n) ^ 2 ≤ n := by simpa [pow_two] using Nat.sqrt_le n
    nlinarith
  let w : Pt → ℤ := fun p => ⌊(n : ℝ) * GR R0 p⌋
  have hw_off : ∀ p, p ∉ box R0 → w p = 0 := by
    intro p hp; simp [w, GR_off hp]
  have hw_inbox : RotorDual.InBox ((R0 : ℤ) + 1) w := by
    intro p hp; apply hw_off
    intro hb; apply hp
    rcases p with ⟨x, y⟩; simp only [RotorDual.verts, box, mem_product, mem_Icc] at hb ⊢; omega
  have hw_comp : RotorDual.Compact w := ⟨(R0 : ℤ) + 1, hw_inbox⟩
  let ξ : Pt → ℝ := fun p => (n : ℝ) * GR R0 p - (w p : ℝ)
  have hξ_bound : ∀ p : Pt, 0 ≤ ξ p ∧ ξ p < 1 := fun p =>
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Int.lt_floor_add_one ((n : ℝ) * GR R0 p))⟩
  have hsum_le : ∑ e ∈ edges ((R0 : ℤ) + 1), (rgrad (fun p => (w p : ℝ)) e - (n : ℝ) * rgrad (GR R0) e) ^ 2 ≤
      32 * (R0 : ℝ) ^ 2 := by
    calc _ ≤ ∑ _e ∈ edges ((R0 : ℤ) + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hdiff : rgrad (fun p => (w p : ℝ)) e - (n : ℝ) * rgrad (GR R0) e = -(rgrad ξ e) := by
            simp only [rgrad_eq_sub, ξ]; ring
          rw [hdiff, neg_sq]
          have a := hξ_bound (etail e); have b := hξ_bound (ehead e)
          rw [rgrad_eq_sub]; nlinarith
      _ = ((edges ((R0 : ℤ) + 1)).card : ℝ) := by simp
      _ ≤ 32 * (R0 : ℝ) ^ 2 := by exact_mod_cast edges_card_le hR0_ge
  have hexpand : ∑ e ∈ edges ((R0 : ℤ) + 1), (rgrad (fun p => (w p : ℝ)) e - (n : ℝ) * rgrad (GR R0) e) ^ 2 =
      (n : ℝ) ^ 2 * GR R0 (0, 1) - (RotorDual.objective n w : ℝ) := by
    have h1 : ∑ e ∈ edges ((R0 : ℤ) + 1), (rgrad (fun p => (w p : ℝ)) e - (n : ℝ) * rgrad (GR R0) e) ^ 2 =
        (∑ e ∈ edges ((R0 : ℤ) + 1), (rgrad (fun p => (w p : ℝ)) e) ^ 2) -
        2 * (n : ℝ) * (∑ e ∈ edges ((R0 : ℤ) + 1), rgrad (GR R0) e * rgrad (fun p => (w p : ℝ)) e) +
        (n : ℝ) ^ 2 * (∑ e ∈ edges ((R0 : ℤ) + 1), rgrad (GR R0) e * rgrad (GR R0) e) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hdir : ∑ e ∈ edges ((R0 : ℤ) + 1), (rgrad (fun p => (w p : ℝ)) e) ^ 2 =
        (RotorDual.dirichlet w : ℝ) := by
      have hd := RotorDual.dirichlet_eq hw_inbox
      rw [hd]; push_cast
      refine Finset.sum_congr rfl fun e _ => by rw [cast_grad]
    have hcross : ∑ e ∈ edges ((R0 : ℤ) + 1), rgrad (GR R0) e * rgrad (fun p => (w p : ℝ)) e = (w (0, 1) : ℝ) := by
      rw [rby_parts_lap R0 (fun p hp => by simp [hw_off p hp]) (GR R0)]
      have hcongr : ∑ v ∈ box R0, lap (GR R0) v * (w v : ℝ) =
          ∑ v ∈ box R0, if v = (0, 1) then (w (0, 1) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq']
      simp [show ((0 : ℤ), (1 : ℤ)) ∈ box R0 by simp [box]; omega]
    have hself : ∑ e ∈ edges ((R0 : ℤ) + 1), rgrad (GR R0) e * rgrad (GR R0) e = GR R0 (0, 1) := by
      rw [rby_parts_lap R0 (fun p hp => GR_off hp) (GR R0)]
      have hcongr : ∑ v ∈ box R0, lap (GR R0) v * GR R0 v =
          ∑ v ∈ box R0, if v = (0, 1) then GR R0 (0, 1) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq']
      simp [show ((0 : ℤ), (1 : ℤ)) ∈ box R0 by simp [box]; omega]
    rw [h1, hdir, hcross, hself, RotorDual.objective]; push_cast; ring
  have hweak : (RotorDual.objective n w : ℝ) ≤ ((RotorDual.E n - n : ℤ) : ℝ) := by
    exact_mod_cast RotorDual.weak n hw_comp
  have hGcmp : q 0 - GR R0 (0, 1) ≤ 20480 / ((R0 : ℝ) + 1) ^ 2 := by
    have h1 := (abs_le.mp (Ginf_sub_GR hR0_ge)).2
    have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
    linarith
  have hn_le_R : (n : ℝ) ≤ ((R0 : ℝ) + 1) ^ 2 := by
    have h1 : (n : ℝ) ≤ (R0 : ℝ) ^ 2 := by exact_mod_cast hR0_sq_ge
    nlinarith [show (0 : ℝ) ≤ (R0 : ℝ) by positivity]
  have hn_gap : (n : ℝ) ^ 2 * (q 0 - GR R0 (0, 1)) ≤ 20480 * (n : ℝ) := by
    calc (n : ℝ) ^ 2 * (q 0 - GR R0 (0, 1))
        ≤ (n : ℝ) ^ 2 * (20480 / ((R0 : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hGcmp (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * (20480 / (n : ℝ)) := by
          gcongr
      _ = 20480 * (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by positivity]
  have hR_le : 32 * (R0 : ℝ) ^ 2 ≤ 128 * (n : ℝ) := by
    have : (R0 : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hR0_sq_le
    linarith
  linarith

/-- Unconditional `O(log n)` discrepancy bound at the origin `m = 0`. -/
theorem log_bound_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ C * Real.log ((n : ℝ) + 2) := by
  refine ⟨140000000, by norm_num, fun n => ?_⟩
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
  let M : ℕ := max (max B.toNat (2 * L + 2)) n
  have hBM : B ≤ (M : ℤ) := by
    have h1 : B.toNat ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hLM : 2 * L + 1 ≤ M := by
    have h1 : 2 * L + 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hnM : n ≤ M := le_max_right _ _
  have hu_off : ∀ p, p ∉ box M → u p = 0 := inBox_to_box hB hBM
  have hu_inbox : RotorDual.InBox ((M : ℤ) + 1) u := by
    intro p hp; apply hu_off
    intro hb; apply hp
    rcases p with ⟨x, y⟩; simp only [RotorDual.verts, box, mem_product, mem_Icc] at hb ⊢; omega
  let f : Pt → ℝ := fun p => (u p : ℝ) - (n : ℝ) * GR M p
  have hf_off : ∀ p, p ∉ box M → f p = 0 := fun p hp => by simp [f, hu_off p hp, GR_off hp]
  have hf0 : ∀ x : ℤ, f (x, 0) = 0 := fun x => hf_off (x, 0) (by simp [box])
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
        _ = 20480 * (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by positivity]
    linarith
  -- Step 2: Green's representation for `f` on every `box R`, `R ∈ [L, 2L]`.
  let t : Edge → ℝ := fun e => ((RotorDual.flow n e - RotorDual.grad u e : ℤ) : ℝ)
  have ht01 : ∀ e, 0 ≤ t e ∧ t e ≤ 1 := by
    intro e; rcases hcal e with h | h <;> simp [t, h]
  have hrepr_bound : ∀ R ∈ Icc L (2 * L),
      |f (0, 1)| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) + ∑ w ∈ outerPlus R, |f w| * pR R w := by
    intro R hR
    simp only [mem_Icc] at hR
    have hR1 : 1 ≤ R := by omega
    have hRM : R ≤ M := by omega
    have hgr := green_repr hR1 hf0
    have hvol : ∑ v ∈ box R, GR R v * lap f v = - ∑ e ∈ edges ((R : ℤ) + 1), t e * rgrad (GR R) e := by
      have hbp := rby_parts_box R (fun p hp => GR_off hp) t
      have hcongr : ∑ v ∈ box R, GR R v * lap f v =
          - ∑ v ∈ box R, (t (false, v.1, v.2 - 1) - t (false, v.1 - 1, v.2 - 1) +
            t (true, v.1 - 1, v.2 - 1) - t (true, v.1 - 1, v.2)) * GR R v := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ hv => ?_
        have hy : 1 ≤ y := (mem_Icc.mp (mem_product.mp hv).2).1
        have hlap_f : lap f (x, y) = lap (fun p => (u p : ℝ)) (x, y) - (n : ℝ) * lap (GR M) (x, y) := by
          simp [lap, f]; ring
        have hvM : (x, y) ∈ box M := by
          simp only [box, mem_product, mem_Icc] at hv ⊢; omega
        rw [hlap_f, GR_lap hvM]
        have hdiv := RotorDual.divergence n x y hy
        simp only [RotorCycles.injection] at hdiv
        have hdivR : (RotorDual.flow n (false, x, y - 1) : ℝ) - RotorDual.flow n (false, x - 1, y - 1) +
            RotorDual.flow n (true, x - 1, y - 1) - RotorDual.flow n (true, x - 1, y) =
            if (x, y) = (0, 1) then (n : ℝ) else 0 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hdiv
          push_cast at this; simpa using this
        have ht_div : t (false, x, y - 1) - t (false, x - 1, y - 1) +
            t (true, x - 1, y - 1) - t (true, x - 1, y) =
            (if (x, y) = (0, 1) then (n : ℝ) else 0) - lap (fun p => (u p : ℝ)) (x, y) := by
          dsimp [t]; push_cast
          have hgu : (RotorDual.grad u (false, x, y - 1) : ℝ) - RotorDual.grad u (false, x - 1, y - 1) +
              RotorDual.grad u (true, x - 1, y - 1) - RotorDual.grad u (true, x - 1, y) =
              lap (fun p => (u p : ℝ)) (x, y) := by
            simp only [cast_grad, rgrad, lap, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]; ring
          linarith
        have hmul : (n : ℝ) * (if (x, y) = (0, 1) then (1 : ℝ) else 0) = if (x, y) = (0, 1) then (n : ℝ) else 0 := by
          split_ifs <;> ring
        rw [hmul]
        have hneg : lap (fun p => (u p : ℝ)) (x, y) - (if (x, y) = (0, 1) then (n : ℝ) else 0) =
            -(t (false, x, y - 1) - t (false, x - 1, y - 1) +
              t (true, x - 1, y - 1) - t (true, x - 1, y)) := by linarith
        rw [hneg]; ring
      rw [hcongr, ← hbp]
    rw [hvol] at hgr
    have hvol_le : |∑ e ∈ edges ((R : ℤ) + 1), t e * rgrad (GR R) e| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) := by
      calc |∑ e ∈ edges ((R : ℤ) + 1), t e * rgrad (GR R) e|
          ≤ ∑ e ∈ edges ((R : ℤ) + 1), |t e * rgrad (GR R) e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [abs_mul, abs_of_nonneg (ht01 e).1]
            nlinarith [abs_nonneg (rgrad (GR R) e), (ht01 e).2]
        _ ≤ 25000 * Real.log ((R : ℝ) + 2) := GR_l1_grad hR1
        _ ≤ 25000 * Real.log (2 * (L : ℝ) + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hRL : (R : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hR.2
            exact Real.log_le_log (by positivity) (by linarith)
    have hbdry_le : |∑ w ∈ outerPlus R, f w * pR R w| ≤ ∑ w ∈ outerPlus R, |f w| * pR R w := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_nonneg (pR_nonneg R w)]
    rw [hgr]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hvol_le hbdry_le)
  -- Step 3: Average over `R ∈ Icc L (2 * L)` and apply Hardy + Cauchy-Schwarz.
  have havg : ((L : ℝ) + 1) * |f (0, 1)| ≤
      ((L : ℝ) + 1) * (25000 * Real.log (2 * (L : ℝ) + 2)) +
      ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |f w| * pR R w := by
    have hcard : ((Icc L (2 * L)).card : ℝ) = (L : ℝ) + 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * L + 1 - L = L + 1)
    calc ((L : ℝ) + 1) * |f (0, 1)|
        = ∑ _R ∈ Icc L (2 * L), |f (0, 1)| := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ R ∈ Icc L (2 * L), (25000 * Real.log (2 * (L : ℝ) + 2) + ∑ w ∈ outerPlus R, |f w| * pR R w) :=
          Finset.sum_le_sum hrepr_bound
      _ = ((L : ℝ) + 1) * (25000 * Real.log (2 * (L : ℝ) + 2)) +
          ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |f w| * pR R w := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hbdry_sum : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |f w| * pR R w ≤ 67000000 * ((L : ℝ) + 1) := by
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
    have hstep1 : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |f w| * pR R w ≤
        ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, (2048 / (L : ℝ) ^ 3) * ((|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) := by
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
      calc |f w| * pR R w ≤ |f w| * (2048 * (w.2 : ℝ) / (L : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
        _ = (2048 / (L : ℝ) ^ 3) * ((|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) := by
            field_simp [hy0]
    have hstep2 : ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, (2048 / (L : ℝ) ^ 3) * ((|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) ≤
        (2048 / (L : ℝ) ^ 3) * ∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 := by
      rw [← Finset.sum_biUnion hdisj, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => by
          have : 1 ≤ w.2 := (mem_Icc.mp (mem_product.mp hw).2).1
          have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast (by omega : 0 < w.2)
          positivity)
        (by positivity)
    have hhardy : ∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) ^ 2 ≤ 657408 * (L : ℝ) ^ 2 := by
      have hh := hardy_2d hLM hf0
      rw [← Finset.sum_product'] at hh
      have hconv : ∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) ^ 2 = ∑ w ∈ Bset, (f w) ^ 2 / (w.2 : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by rw [div_pow, sq_abs]
      rw [hconv]
      have hnL : (n : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hL_sq
      nlinarith
    have hwt : ∑ w ∈ Bset, ((w.2 : ℝ) ^ 2) ^ 2 ≤ 1600 * (L : ℝ) ^ 6 := by
      have hcard_x : ((Icc (-(K : ℤ)) K).card : ℝ) ≤ 6 * (L : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((K : ℤ) + 1 - -(K : ℤ)).toNat ≤ 6 * L)
      have hcard_y : ((Icc (1 : ℤ) K).card : ℝ) ≤ 3 * (L : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((K : ℤ) + 1 - 1).toNat ≤ 3 * L)
      have hy4 : ∀ y ∈ Icc (1 : ℤ) K, ((y : ℝ) ^ 2) ^ 2 ≤ (3 * (L : ℝ)) ^ 4 := by
        intro y hy; have := (mem_Icc.mp hy).2
        have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1 |>.trans' (by norm_num)
        have hyl : (y : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by omega : y ≤ 3 * L)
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
    have hcs : (∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2) ^ 2 ≤ (32440 * (L : ℝ) ^ 4) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Bset (fun w => |f w| / (w.2 : ℝ)) (fun w => (w.2 : ℝ) ^ 2)
      calc _ ≤ (657408 * (L : ℝ) ^ 2) * (1600 * (L : ℝ) ^ 6) :=
            h.trans (mul_le_mul hhardy hwt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        _ = 1051852800 * (L : ℝ) ^ 8 := by ring
        _ ≤ (32440 * (L : ℝ) ^ 4) ^ 2 := by
            have hL8 : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
            have hr : (32440 * (L : ℝ) ^ 4) ^ 2 = 1052353600 * (L : ℝ) ^ 8 := by ring
            linarith
    have hcs' : ∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 ≤ 32440 * (L : ℝ) ^ 4 := by
      have hnn : 0 ≤ ∑ w ∈ Bset, (|f w| / (w.2 : ℝ)) * (w.2 : ℝ) ^ 2 :=
        Finset.sum_nonneg fun w hw => by
          have : 1 ≤ w.2 := (mem_Icc.mp (mem_product.mp hw).2).1
          have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast (by omega : 0 < w.2)
          positivity
      nlinarith only [hcs, hnn, show (0 : ℝ) ≤ 32440 * (L : ℝ) ^ 4 by positivity]
    calc ∑ R ∈ Icc L (2 * L), ∑ w ∈ outerPlus R, |f w| * pR R w
        ≤ (2048 / (L : ℝ) ^ 3) * (32440 * (L : ℝ) ^ 4) :=
          hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hcs' (by positivity)))
      _ = 66437120 * (L : ℝ) := by field_simp [show (L : ℝ) ≠ 0 by positivity]; ring
      _ ≤ 67000000 * ((L : ℝ) + 1) := by linarith
  have hf_le : |f (0, 1)| ≤ 25000 * Real.log (2 * (L : ℝ) + 2) + 67000000 := by
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    nlinarith [havg, hbdry_sum]
  -- Step 4: Transfer from `f(0,1)` to `c(n,0) - n * q 0`.
  have hread : |(c n 0 : ℝ) - (u (0, 1) : ℝ)| ≤ 1 := by
    have := RotorDual.read_all hbest 0
    rw [abs_le]; rcases this with h | h <;> (have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; constructor <;> linarith)
  have hM_tail : (n : ℝ) * |GR M (0, 1) - q 0| ≤ 20480 := by
    have h1 : (n : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
      nlinarith
    have h2 : |GR M (0, 1) - q 0| ≤ 20480 / ((M : ℝ) + 1) ^ 2 := by rwa [abs_sub_comm]
    calc (n : ℝ) * |GR M (0, 1) - q 0|
        ≤ (n : ℝ) * (20480 / ((M : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (n : ℝ) * (20480 / (n : ℝ)) := by gcongr
      _ = 20480 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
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
  have htri : |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤
      |(c n 0 : ℝ) - (u (0, 1) : ℝ)| + |f (0, 1)| + (n : ℝ) * |GR M (0, 1) - q 0| := by
    have hid : (c n 0 : ℝ) - (n : ℝ) * q 0 =
        ((c n 0 : ℝ) - (u (0, 1) : ℝ)) + f (0, 1) + (n : ℝ) * (GR M (0, 1) - q 0) := by
      dsimp [f]; ring
    rw [hid]
    calc _ ≤ |((c n 0 : ℝ) - (u (0, 1) : ℝ)) + f (0, 1)| + |(n : ℝ) * (GR M (0, 1) - q 0)| := abs_add_le _ _
      _ ≤ |(c n 0 : ℝ) - (u (0, 1) : ℝ)| + |f (0, 1)| + (n : ℝ) * |GR M (0, 1) - q 0| := by
          have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_pos hn_pos
          rw [abs_mul, hn_abs]
          linarith [abs_add_le ((c n 0 : ℝ) - (u (0, 1) : ℝ)) (f (0, 1))]
  linarith [htri, hread, hf_le, hM_tail, hlog_le, hlog_ge]

end RotorLog
end
