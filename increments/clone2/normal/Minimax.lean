import normal.Reduction
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Radon
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FunProp

/-! All-degree Vieta-box parameterization, Helly-Sion minimax, and finite-mixture
    obstructions for cycle-tight majorants of arbitrary degree `n + 2`. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set

/-! ### 1. Compact convex Vieta box for polynomials with all roots in `[l, r]`. -/

def vietaLo (l r : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  let k := j.val + 1
  if k % 2 = 0 then (Nat.choose m k : ℝ) / r ^ k else -((Nat.choose m k : ℝ) / l ^ k)

def vietaHi (l r : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  let k := j.val + 1
  if k % 2 = 0 then (Nat.choose m k : ℝ) / l ^ k else -((Nat.choose m k : ℝ) / r ^ k)

def vietaBox (l r : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun j => Icc (vietaLo l r m j) (vietaHi l r m j)

theorem mem_vietaBox_iff {l r : ℝ} {m : ℕ} {a : Fin m → ℝ} :
    a ∈ vietaBox l r m ↔
      ∀ j : Fin m,
        (Nat.choose m (j.val + 1) : ℝ) / r ^ (j.val + 1) ≤ (-1 : ℝ) ^ (j.val + 1) * a j ∧
        (-1 : ℝ) ^ (j.val + 1) * a j ≤ (Nat.choose m (j.val + 1) : ℝ) / l ^ (j.val + 1) := by
  simp only [vietaBox, Set.mem_pi, Set.mem_univ, forall_const, mem_Icc, vietaLo, vietaHi]
  refine forall_congr' fun j => ?_
  by_cases h : (j.val + 1) % 2 = 0
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
    have hp : (-1 : ℝ) ^ (j.val + 1) = 1 := by rw [ht, pow_mul]; norm_num
    simp [h, hp]
  · have hmod : (j.val + 1) % 2 = 1 := by omega
    have hp : (-1 : ℝ) ^ (j.val + 1) = -1 := by
      have hdiv := Nat.div_add_mod (j.val + 1) 2
      rw [← hdiv, hmod, pow_add, pow_mul]; norm_num
    simp only [h, ↓reduceIte, hp, neg_one_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem vietaBox_convex (l r : ℝ) (m : ℕ) : Convex ℝ (vietaBox l r m) :=
  convex_pi fun _ _ => convex_Icc _ _

theorem vietaBox_compact (l r : ℝ) (m : ℕ) : IsCompact (vietaBox l r m) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem vietaBox_nonempty {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (m : ℕ) :
    (vietaBox l r m).Nonempty := by
  refine ⟨fun j => (-1 : ℝ) ^ (j.val + 1) * ((Nat.choose m (j.val + 1) : ℝ) / r ^ (j.val + 1)), ?_⟩
  rw [mem_vietaBox_iff]
  intro j
  have hsq : (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ (j.val + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (-1 : ℝ) ^ (j.val + 1) *
      ((-1 : ℝ) ^ (j.val + 1) * ((Nat.choose m (j.val + 1) : ℝ) / r ^ (j.val + 1))) =
      (Nat.choose m (j.val + 1) : ℝ) / r ^ (j.val + 1) := by
    rw [← mul_assoc, hsq, one_mul]
  rw [hmul]
  refine ⟨le_rfl, div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hl _) ?_⟩
  exact pow_le_pow_left₀ hl.le hlr _

def vietaEval {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  1 + ∑ j : Fin m, a j * t ^ (j.val + 1)

def vietaPoly {m : ℕ} (a : Fin m → ℝ) : ℝ[X] :=
  1 + ∑ j : Fin m, C (a j) * X ^ (j.val + 1)

@[simp] theorem vietaPoly_eval {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    (vietaPoly a).eval t = vietaEval a t := by
  simp [vietaPoly, vietaEval, eval_finsetSum]

@[simp] theorem vietaEval_zero {m : ℕ} (a : Fin m → ℝ) : vietaEval a 0 = 1 := by
  simp [vietaEval]

theorem vietaPoly_natDegree_le {m : ℕ} (a : Fin m → ℝ) :
    (vietaPoly a).natDegree ≤ m := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by simp) ?_
  refine (natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

private theorem full_vieta_of_roots {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∀ (m : ℕ) (c : Fin m → ℝ), (∀ i, c i ∈ Icc l r) →
      ∃ b : Fin (m + 1) → ℝ,
        b 0 = 1 ∧
        (∀ k : Fin (m + 1),
          (Nat.choose m k.val : ℝ) / r ^ k.val ≤ (-1 : ℝ) ^ k.val * b k ∧
          (-1 : ℝ) ^ k.val * b k ≤ (Nat.choose m k.val : ℝ) / l ^ k.val) ∧
        ∀ t : ℝ, ∑ k : Fin (m + 1), b k * t ^ k.val = ∏ i : Fin m, (1 - t / c i)
  | 0, _, _ =>
    ⟨fun _ => 1, rfl, fun k => by
      have hk : k.val = 0 := by omega
      simp, fun t => by simp⟩
  | m + 1, c, hc => by
    obtain ⟨b, hb0, hbnd, hpe⟩ := full_vieta_of_roots hl hlr m (fun i => c i.succ) (fun i => hc i.succ)
    let c₀ := c 0
    have hc₀ : c₀ ∈ Icc l r := hc 0
    have hc₀_pos : 0 < c₀ := hl.trans_le hc₀.1
    have hinv_lo : 1 / r ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀_pos hc₀.2
    have hinv_hi : 1 / c₀ ≤ 1 / l := one_div_le_one_div_of_le hl hc₀.1
    let b' : Fin (m + 2) → ℝ := fun k =>
      (if h : k.val < m + 1 then b ⟨k.val, h⟩ else 0) -
      (1 / c₀) * (if h : 0 < k.val then b ⟨k.val - 1, by omega⟩ else 0)
    refine ⟨b', ?_, ?_, ?_⟩
    · simp [b', hb0]
    · intro k
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · have hke : k = 0 := Fin.ext hk0
        subst hke
        simp [b', hb0]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        have hr_pos : 0 < r := hl.trans_le hlr
        have hprev := hbnd ⟨j, by omega⟩
        have hprev_nonneg : 0 ≤ (-1 : ℝ) ^ j * b ⟨j, by omega⟩ :=
          (div_nonneg (Nat.cast_nonneg _) (pow_pos hr_pos _).le).trans hprev.1
        have hpow_j : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
        by_cases hlt : j + 1 < m + 1
        · have hcurr := hbnd ⟨j + 1, hlt⟩
          have hcurr_nonneg : 0 ≤ (-1 : ℝ) ^ (j + 1) * b ⟨j + 1, hlt⟩ :=
            (div_nonneg (Nat.cast_nonneg _) (pow_pos hr_pos _).le).trans hcurr.1
          have hval : (-1 : ℝ) ^ k.val * b' k =
              (-1 : ℝ) ^ (j + 1) * b ⟨j + 1, hlt⟩ +
              (1 / c₀) * ((-1 : ℝ) ^ j * b ⟨j, by omega⟩) := by
            simp only [b', hj, hlt, ↓reduceDIte, Nat.succ_pos, Nat.succ_sub_one,
              Nat.succ_eq_add_one]
            rw [hpow_j]; ring
          rw [hval, hj]
          have hch : (Nat.choose (m + 1) (j + 1) : ℝ) =
              (Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ) := by
            exact_mod_cast Nat.choose_succ_succ m j
          constructor
          · have h1 := mul_le_mul hinv_lo hprev.1
              (div_nonneg (Nat.cast_nonneg _) (pow_pos hr_pos _).le)
              (one_div_nonneg.mpr hc₀_pos.le)
            have heq : (Nat.choose (m + 1) (j + 1) : ℝ) / r ^ (j + 1) =
                (Nat.choose m (j + 1) : ℝ) / r ^ (j + 1) +
                (1 / r) * ((Nat.choose m j : ℝ) / r ^ j) := by
              rw [hch, pow_succ]; field_simp; ring
            rw [heq]; linarith [hcurr.1]
          · have h1 := mul_le_mul hinv_hi hprev.2 hprev_nonneg (one_div_nonneg.mpr hl.le)
            have heq : (Nat.choose (m + 1) (j + 1) : ℝ) / l ^ (j + 1) =
                (Nat.choose m (j + 1) : ℝ) / l ^ (j + 1) +
                (1 / l) * ((Nat.choose m j : ℝ) / l ^ j) := by
              rw [hch, pow_succ]; field_simp; ring
            rw [heq]; linarith [hcurr.2]
        · have hj_eq : j = m := by omega
          have hval : (-1 : ℝ) ^ k.val * b' k =
              (1 / c₀) * ((-1 : ℝ) ^ m * b ⟨m, by omega⟩) := by
            simp only [b', hj, hj_eq, lt_self_iff_false, ↓reduceDIte, Nat.succ_pos,
              Nat.succ_sub_one]
            rw [pow_succ]; ring
          rw [hval, hj, hj_eq]
          have hch : (Nat.choose (m + 1) (m + 1) : ℝ) = 1 := by simp
          have hchm : (Nat.choose m m : ℝ) = 1 := by simp
          have hpm := hbnd ⟨m, by omega⟩
          simp only [hchm] at hpm
          simp only [hch]
          constructor
          · have h1 := mul_le_mul hinv_lo hpm.1
              (div_nonneg zero_le_one (pow_pos hr_pos _).le)
              (one_div_nonneg.mpr hc₀_pos.le)
            have heq : (1 : ℝ) / r ^ (m + 1) = (1 / r) * (1 / r ^ m) := by
              rw [pow_succ]; field_simp
            rw [heq]; exact h1
          · have hpm_nn : 0 ≤ (-1 : ℝ) ^ m * b ⟨m, by omega⟩ :=
              (div_nonneg zero_le_one (pow_pos hr_pos _).le).trans hpm.1
            have h1 := mul_le_mul hinv_hi hpm.2 hpm_nn (one_div_nonneg.mpr hl.le)
            have heq : (1 : ℝ) / l ^ (m + 1) = (1 / l) * (1 / l ^ m) := by
              rw [pow_succ]; field_simp
            rw [heq]; exact h1
    · intro t
      have hsplit : ∑ k : Fin (m + 2), b' k * t ^ k.val =
          (∑ k : Fin (m + 2), (if h : k.val < m + 1 then b ⟨k.val, h⟩ else 0) * t ^ k.val) -
          (t / c₀) * (∑ k : Fin (m + 2),
            (if h : 0 < k.val then b ⟨k.val - 1, by omega⟩ else 0) * t ^ (k.val - 1)) := by
        simp only [b', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 0 < k.val
        · simp only [hk, ↓reduceDIte]
          have ht : t ^ k.val = t * t ^ (k.val - 1) := by
            conv_lhs => rw [show k.val = (k.val - 1) + 1 by omega]
            rw [pow_succ']
          rw [ht]; ring
        · simp [hk]
      have hs1 : (∑ k : Fin (m + 2),
          (if h : k.val < m + 1 then b ⟨k.val, h⟩ else 0) * t ^ k.val) =
          ∑ j : Fin (m + 1), b j * t ^ j.val := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val < m + 1 := j.isLt
        simp [hj]
      have hs2 : (∑ k : Fin (m + 2),
          (if h : 0 < k.val then b ⟨k.val - 1, by omega⟩ else 0) * t ^ (k.val - 1)) =
          ∑ j : Fin (m + 1), b j * t ^ j.val := by
        rw [Fin.sum_univ_succ]
        simp
      rw [hsplit, hs1, hs2, Fin.prod_univ_succ, ← hpe t]
      ring

theorem vieta_of_roots {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) {m : ℕ}
    (c : Fin m → ℝ) (hc : ∀ i, c i ∈ Icc l r) :
    ∃ a ∈ vietaBox l r m, ∀ t : ℝ, vietaEval a t = ∏ i : Fin m, (1 - t / c i) := by
  obtain ⟨b, hb0, hbnd, hpe⟩ := full_vieta_of_roots hl hlr m c hc
  refine ⟨fun j => b ⟨j.val + 1, by omega⟩, ?_, fun t => ?_⟩
  · rw [mem_vietaBox_iff]
    intro j
    exact hbnd ⟨j.val + 1, by omega⟩
  · rw [← hpe t, Fin.sum_univ_succ, hb0]
    simp only [vietaEval, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rfl

/-! ### 2. Unconstrained squared polynomial majorants of degree `n + 2`. -/

def oddFac (r : ℝ) (n : ℕ) (t : ℝ) : ℝ := if n % 2 = 1 then 1 - t / r else 1

theorem oddFac_nonneg {l r : ℝ} (hl : 0 < l) (n : ℕ) {t : ℝ} (ht : t ∈ Icc l r) :
    0 ≤ oddFac r n t := by
  unfold oddFac
  split_ifs
  · exact sub_nonneg.mpr ((div_le_one (hl.trans_le (ht.1.trans ht.2))).mpr ht.2)
  · exact zero_le_one

def polyEval (s : ℝ) (n : ℕ) (a : Fin (n / 2) → ℝ) (x : ℝ) : ℝ :=
  full s (s - x) (oddFac (s + 2) n (s - x) * (vietaEval a (s - x)) ^ 2)

theorem polyEval_of_canon {s : ℝ} (hs : 2 < s) (n : ℕ)
    (c : Fin (n / 2) → ℝ) (hc : ∀ i, c i ∈ Icc (s - 2) (s + 2)) :
    ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ x : ℝ, polyEval s n a x = canonEval s n c x := by
  obtain ⟨a, ha, he⟩ := vieta_of_roots (sub_pos.mpr hs) (by linarith) c hc
  refine ⟨a, ha, fun x => ?_⟩
  unfold polyEval canonEval shapeVal oddFac
  rw [he (s - x), Finset.prod_pow]
  exact congrArg (full s (s - x)) (mul_comm _ _)

theorem realize_polyEval {s : ℝ} (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (n : ℕ) (a : Fin (n / 2) → ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n + 2 ∧ dominates s q ∧ pass s q ∧
      ∀ t ∈ Icc (s - 2) (s + 2),
        q.eval t = full s t (oddFac (s + 2) n t * (vietaEval a t) ^ 2) := by
  let oddP : ℝ[X] := if n % 2 = 1 then 1 - C (s + 2)⁻¹ * X else 1
  let fP : ℝ[X] := (1 - C (s + 1)⁻¹ * X) ^ 2 * oddP * (vietaPoly a) ^ 2
  have hodd_deg : oddP.natDegree ≤ n % 2 := by
    dsimp [oddP]
    split_ifs with h
    · rw [h]
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    · simp
  have hf_deg : fP.natDegree ≤ n + 2 := by
    have h1 : (1 - C (s + 1)⁻¹ * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have h2 : ((1 - C (s + 1)⁻¹ * X) ^ 2).natDegree ≤ 2 := by
      rw [natDegree_pow]; omega
    have h3 : ((vietaPoly a) ^ 2).natDegree ≤ 2 * (n / 2) := by
      rw [natDegree_pow]; have := vietaPoly_natDegree_le a; omega
    calc fP.natDegree
        ≤ ((1 - C (s + 1)⁻¹ * X) ^ 2 * oddP).natDegree + ((vietaPoly a) ^ 2).natDegree :=
          natDegree_mul_le
      _ ≤ (((1 - C (s + 1)⁻¹ * X) ^ 2).natDegree + oddP.natDegree) +
          ((vietaPoly a) ^ 2).natDegree := Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 2 + n % 2 + 2 * (n / 2) := by omega
      _ = n + 2 := by omega
  have hf0 : fP.eval 0 = 1 := by
    simp [fP, oddP]
    split_ifs <;> simp
  let u : ℝ[X] := 1 + (C (s - 2)⁻¹ * X - 1) * fP
  have hu0 : u.eval 0 = 0 := by simp [u, hf0]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show u.IsRoot 0 from hu0)
  simp only [map_zero, sub_zero] at hq
  have hqd : q.natDegree ≤ n + 2 := by
    by_cases hz : q = 0
    · simp [hz]
    have hud : u.natDegree ≤ n + 3 := by
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) (natDegree_mul_le.trans ?_)
      have h1 : (C (s - 2)⁻¹ * X - 1).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      omega
    rw [hq, natDegree_mul X_ne_zero hz, natDegree_X] at hud
    omega
  have hfe (t : ℝ) : fP.eval t = (1 - t / (s + 1)) ^ 2 * oddFac (s + 2) n t * (vietaEval a t) ^ 2 := by
    simp only [fP, oddP, oddFac, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X,
      vietaPoly_eval]
    split_ifs <;> simp [div_eq_inv_mul]
  have hqe (t : ℝ) : t * q.eval t =
      1 + (t / (s - 2) - 1) * ((1 - t / (s + 1)) ^ 2 * oddFac (s + 2) n t * (vietaEval a t) ^ 2) := by
    have := congrArg (eval t) hq.symm
    simpa [u, hfe, div_eq_inv_mul] using this
  have hqfull (t : ℝ) (ht : t ∈ Icc (s - 2) (s + 2)) :
      q.eval t = full s t (oddFac (s + 2) n t * (vietaEval a t) ^ 2) := by
    have ht0 : 0 < t := (sub_pos.mpr hs).trans_le ht.1
    unfold full
    rw [eq_div_iff ht0.ne', mul_comm, hqe t]
    ring
  have hdom : dominates s q := by
    intro t ht
    have ht0 : 0 < t := (sub_pos.mpr hs).trans_le ht.1
    rw [hqfull t ht]
    unfold full
    apply div_le_div_of_nonneg_right _ ht0.le
    refine le_add_of_nonneg_right (mul_nonneg ?_ ?_)
    · exact mul_nonneg (sub_nonneg.mpr ((one_le_div (sub_pos.mpr hs)).mpr ht.1)) (sq_nonneg _)
    · exact mul_nonneg (oddFac_nonneg (sub_pos.mpr hs) n ht) (sq_nonneg _)
  have hpass : pass s q := by
    unfold pass
    rw [hqfull (s - 2) ⟨le_rfl, by linarith⟩, hqfull (s + 1) ⟨by linarith, by linarith⟩,
        full_at_left hs, full_at_contact hs]
    exact (cycle_identity hs hc).le
  exact ⟨q, hqd, hdom, hpass, hqfull⟩

theorem realize_polyEval_x {s : ℝ} (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (n : ℕ) (a : Fin (n / 2) → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, p.eval x = polyEval s n a x) ∧
      1 + (32 / 3) * p.eval 2 + (16 / 3) * p.eval (-1) = s := by
  obtain ⟨q, hqd, hdom, _, hqe⟩ := realize_polyEval hs hc n a
  let p : ℝ[X] := q.comp (C s - X)
  obtain ⟨hpd, hpe⟩ := shift_poly s q
  refine ⟨p, hpd.trans hqd, ?_, ?_, ?_⟩
  · intro x hx
    rw [hpe x]
    exact hdom (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx
    rw [hpe x, hqe (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    rfl
  · rw [hpe 2, hpe (-1), show s - (-1) = s + 1 by ring,
        hqe (s - 2) ⟨le_rfl, by linarith⟩, hqe (s + 1) ⟨by linarith, by linarith⟩,
        full_at_left hs, full_at_contact hs]
    exact cycle_identity hs hc

/-! ### 3. Price functional, convexity in `a`, and linearity in mixtures. -/

def price (s : ℝ) (n : ℕ) (a : Fin (n / 2) → ℝ) (z : Law × ℝ) : ℝ :=
  evalLaw z.1 (polyEval s n a) - z.2

theorem evalLaw_eq_sum (μ : Law) (g : ℝ → ℝ) :
    evalLaw μ g = μ.sum (fun x w => w * g x) := rfl

theorem evalLaw_add (μ ν : Law) (g : ℝ → ℝ) :
    evalLaw (μ + ν) g = evalLaw μ g + evalLaw ν g := by
  simp only [evalLaw_eq_sum]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem evalLaw_smul (c : ℝ) (μ : Law) (g : ℝ → ℝ) :
    evalLaw (c • μ) g = c * evalLaw μ g := by
  simp only [evalLaw_eq_sum]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem evalLaw_zero (g : ℝ → ℝ) : evalLaw 0 g = 0 := by
  simp [evalLaw]

theorem evalLaw_sum {ι : Type*} (t : Finset ι) (f : ι → Law) (g : ℝ → ℝ) :
    evalLaw (∑ i ∈ t, f i) g = ∑ i ∈ t, evalLaw (f i) g := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [evalLaw_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, evalLaw_add, ih, Finset.sum_insert hi]

theorem evalLaw_single (x w : ℝ) (g : ℝ → ℝ) :
    evalLaw (Finsupp.single x w) g = w * g x := by
  simp [evalLaw_eq_sum]

theorem validLaw_mix {μ ν : Law} (hμ : validLaw μ) (hν : validLaw ν)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : validLaw (α • μ + β • ν) := by
  constructor
  · intro x
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hμ.1 x)) (mul_nonneg hβ (hν.1 x))
  · intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul] at hx
    by_cases h1 : μ x = 0
    · have h2 : ν x ≠ 0 := by intro h; simp [h1, h] at hx
      exact hν.2 x (Finsupp.mem_support_iff.mpr h2)
    · exact hμ.2 x (Finsupp.mem_support_iff.mpr h1)

theorem validLaw_sum_smul {ι : Type*} (t : Finset ι) (w : ι → ℝ) (μ : ι → Law)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hμ : ∀ i ∈ t, validLaw (μ i)) :
    validLaw (∑ i ∈ t, w i • μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => le_rfl, fun x hx => by simp at hx⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := validLaw_mix (hμ i (Finset.mem_insert_self i t))
      (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
          (fun j hj => hμ j (Finset.mem_insert_of_mem hj)))
      (hw i (Finset.mem_insert_self i t)) zero_le_one
    simpa using h1

theorem price_mix {s : ℝ} {n : ℕ} (a : Fin (n / 2) → ℝ)
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (z : ι → Law × ℝ) :
    price s n a (∑ i ∈ t, w i • z i) = ∑ i ∈ t, w i * price s n a (z i) := by
  have hfst : (∑ i ∈ t, w i • z i).1 = ∑ i ∈ t, w i • (z i).1 := by
    simp [Prod.fst_sum]
  have hsnd : (∑ i ∈ t, w i • z i).2 = ∑ i ∈ t, w i * (z i).2 := by
    simp [Prod.snd_sum, smul_eq_mul]
  unfold price
  rw [hfst, hsnd, evalLaw_sum]
  simp only [evalLaw_smul, mul_sub, Finset.sum_sub_distrib]

theorem price_convexOn {s : ℝ} (hs : 2 < s) (n : ℕ) {z : Law × ℝ} (hz : validLaw z.1) :
    ConvexOn ℝ (vietaBox (s - 2) (s + 2) (n / 2)) (fun a => price s n a z) := by
  refine ⟨vietaBox_convex _ _ _, ?_⟩
  intro a _ b _ α β hα hβ hαβ
  have hterm (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) :
      polyEval s n (α • a + β • b) x ≤ α * polyEval s n a x + β * polyEval s n b x := by
    set t := s - x
    have ht : t ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have ht0 : 0 < t := (sub_pos.mpr hs).trans_le ht.1
    have hcoeff : 0 ≤ (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 * oddFac (s + 2) n t / t :=
      div_nonneg (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr ((one_le_div (sub_pos.mpr hs)).mpr ht.1)) (sq_nonneg _))
        (oddFac_nonneg (sub_pos.mpr hs) n ht)) ht0.le
    have haff : vietaEval (α • a + β • b) t = α * vietaEval a t + β * vietaEval b t := by
      unfold vietaEval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_add, Finset.mul_sum]
      have h1 : ∑ j : Fin (n / 2), α * a j * t ^ (j.val + 1) =
          ∑ j : Fin (n / 2), α * (a j * t ^ (j.val + 1)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ j : Fin (n / 2), β * b j * t ^ (j.val + 1) =
          ∑ j : Fin (n / 2), β * (b j * t ^ (j.val + 1)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
      linarith
    have hsq : (α * vietaEval a t + β * vietaEval b t) ^ 2 ≤
        α * (vietaEval a t) ^ 2 + β * (vietaEval b t) ^ 2 := by
      have hd : 0 ≤ α * β * (vietaEval a t - vietaEval b t) ^ 2 :=
        mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
      rw [show β = 1 - α by linarith] at hd ⊢
      linarith [sq_nonneg (vietaEval a t - vietaEval b t)]
    unfold polyEval full
    rw [show s - x = t from rfl, haff]
    have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
    calc (1 + (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 *
          (oddFac (s + 2) n t * (α * vietaEval a t + β * vietaEval b t) ^ 2)) / t
        = 1 / t + (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 * oddFac (s + 2) n t / t *
          (α * vietaEval a t + β * vietaEval b t) ^ 2 := by ring
      _ ≤ 1 / t + (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 * oddFac (s + 2) n t / t *
          (α * (vietaEval a t) ^ 2 + β * (vietaEval b t) ^ 2) := add_le_add_right hmul _
      _ = α * ((1 + (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 *
            (oddFac (s + 2) n t * (vietaEval a t) ^ 2)) / t) +
          β * ((1 + (t / (s - 2) - 1) * (1 - t / (s + 1)) ^ 2 *
            (oddFac (s + 2) n t * (vietaEval b t) ^ 2)) / t) := by
          rw [show β = 1 - α by linarith]; ring
  have hsum : evalLaw z.1 (polyEval s n (α • a + β • b)) ≤
      α * evalLaw z.1 (polyEval s n a) + β * evalLaw z.1 (polyEval s n b) := by
    unfold evalLaw
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have hm := mul_le_mul_of_nonneg_left (hterm x (hz.2 x hx)) (hz.1 x)
    linarith
  simp only [price, smul_eq_mul]
  linarith [show (α + β) * z.2 = z.2 by rw [hαβ, one_mul]]

theorem price_continuous (s : ℝ) (n : ℕ) (z : Law × ℝ) :
    Continuous (fun a : Fin (n / 2) → ℝ => price s n a z) := by
  unfold price evalLaw polyEval full vietaEval
  fun_prop

/-! ### 4. Cycle law and compactness exclusion near the cycle. -/

def zCyc (s : ℝ) : Law × ℝ :=
  (Finsupp.single (2 : ℝ) (32 / 3) + Finsupp.single (-1 : ℝ) (16 / 3), s - 1)

theorem zCyc_valid : validLaw (zCyc s).1 := by
  constructor
  · intro x
    simp only [zCyc, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx
    simp only [zCyc, Finsupp.add_apply, Finsupp.single_apply] at hx
    by_cases h1 : (2 : ℝ) = x
    · subst h1; constructor <;> norm_num
    · by_cases h2 : (-1 : ℝ) = x
      · subst h2; constructor <;> norm_num
      · simp [h1, h2] at hx

theorem evalLaw_zCyc_eq (s : ℝ) (g : ℝ → ℝ) :
    evalLaw (zCyc s).1 g = (32 / 3) * g 2 + (16 / 3) * g (-1) := by
  simp only [zCyc, evalLaw_add, evalLaw_single]

theorem evalLaw_zCyc_le_iff (s : ℝ) (p : ℝ[X]) :
    evalLaw (zCyc s).1 (fun x => p.eval x) ≤ (zCyc s).2 ↔
      1 + (32 / 3) * p.eval 2 + (16 / 3) * p.eval (-1) ≤ s := by
  rw [evalLaw_zCyc_eq]
  simp only [zCyc]
  constructor <;> intro h <;> linarith

def rawEval (s : ℝ) (k : ℕ) (c : Fin (k / 2) → ℝ) (x : ℝ) : ℝ :=
  (1 + ((s - x) / (s - 2) - 1) * shapeVal (s - 2) (s + 2) k c (s - x)) / (s - x)

theorem rawEval_continuousOn {s : ℝ} (hs : 2 < s) (k : ℕ) (x : ℝ) :
    ContinuousOn (fun c : Fin (k / 2) → ℝ => rawEval s k c x)
      (Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)) := by
  have h₀ : 0 < s - 2 := sub_pos.mpr hs
  have hval : ContinuousOn (fun c : Fin (k / 2) → ℝ => shapeVal (s - 2) (s + 2) k c (s - x))
      (Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)) := by
    unfold shapeVal
    refine ContinuousOn.mul ?_ continuousOn_const
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine ContinuousOn.pow ?_ 2
    refine continuousOn_const.sub (continuousOn_const.div (continuous_apply i).continuousOn ?_)
    intro c hc
    exact (h₀.trans_le (hc i (Set.mem_univ i)).1).ne'
  unfold rawEval
  exact (continuousOn_const.add (continuousOn_const.mul hval)).div_const (s - x)

theorem no_poly_near_cycle {s : ℝ} (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (n : ℕ) {y : Law × ℝ} (hy : validLaw y.1)
    (hbad : ∀ a ∈ vietaBox (s - 2) (s + 2) (n / 2), 0 < price s n a y) :
    ∃ ε ∈ Ioo (0 : ℝ) 1,
      let y' : Law × ℝ := (1 - ε) • y + ε • zCyc s
      ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        evalLaw y'.1 (fun x => p.eval x) ≤ y'.2 := by
  let k := n + 2
  let cube : Set (Fin (k / 2) → ℝ) := Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)
  let fy : (Fin (k / 2) → ℝ) → ℝ := fun c => evalLaw y.1 (rawEval s k c) - y.2
  let fc : (Fin (k / 2) → ℝ) → ℝ := fun c => evalLaw (zCyc s).1 (rawEval s k c) - (zCyc s).2
  have hcomp : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed_cube : IsClosed cube := isClosed_set_pi fun _ _ => isClosed_Icc
  have hcube_ne : cube.Nonempty := ⟨fun _ => s, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have hfy_cont : ContinuousOn fy cube := by
    refine (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul
      (rawEval_continuousOn hs k x)).sub continuousOn_const
  have hfc_cont : ContinuousOn fc cube := by
    refine (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul
      (rawEval_continuousOn hs k x)).sub continuousOn_const
  have hraw_ge (c : Fin (k / 2) → ℝ) (hcm : c ∈ cube) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) :
      1 / (s - x) ≤ rawEval s k c x := by
    have ht : s - x ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have ht0 : 0 < s - x := (sub_pos.mpr hs).trans_le ht.1
    have hsh : Shape (s - 2) (s + 2) k (shapeVal (s - 2) (s + 2) k c) :=
      shape_of_params c (fun i => hcm i (Set.mem_univ i))
    unfold rawEval
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ((one_le_div (sub_pos.mpr hs)).mpr ht.1))
        (hsh.nonneg (sub_pos.mpr hs) (s - x) ht))) ht0.le
  have hfc_nonneg (c : Fin (k / 2) → ℝ) (hcm : c ∈ cube) : 0 ≤ fc c := by
    unfold fc
    rw [evalLaw_zCyc_eq]
    have h1 := hraw_ge c hcm 2 ⟨by norm_num, by norm_num⟩
    have h2 := hraw_ge c hcm (-1) ⟨by norm_num, by norm_num⟩
    rw [show s - (-1) = s + 1 by ring] at h2
    have hid := cycle_identity hs hc
    simp only [zCyc]
    linarith
  have hfc_pos (c : Fin (k / 2) → ℝ) (hcm : c ∈ cube) (hfy_le : fy c ≤ 0) : 0 < fc c := by
    by_contra! hle
    have hfc0 : fc c = 0 := le_antisymm hle (hfc_nonneg c hcm)
    have hsh : Shape (s - 2) (s + 2) k (shapeVal (s - 2) (s + 2) k c) :=
      shape_of_params c (fun i => hcm i (Set.mem_univ i))
    obtain ⟨q, hqd, hqe⟩ := hsh.realize
    have hqeq (t : ℝ) (ht : t ∈ Icc (s - 2) (s + 2)) : q.eval t = rawEval s k c (s - t) := by
      have ht0 : 0 < t := (sub_pos.mpr hs).trans_le ht.1
      unfold rawEval
      rw [show s - (s - t) = t by ring, eq_div_iff ht0.ne', mul_comm, hqe t]
    have hqdom : dominates s q := by
      intro t ht
      rw [hqeq t ht]
      have hx : s - t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using hraw_ge c hcm (s - t) hx
    have hqpass : pass s q := by
      unfold pass
      rw [hqeq (s - 2) ⟨le_rfl, by linarith⟩, hqeq (s + 1) ⟨by linarith, by linarith⟩]
      have hsub1 : s - (s - 2) = 2 := by ring
      have hsub2 : s - (s + 1) = -1 := by ring
      rw [hsub1, hsub2]
      unfold fc at hfc0
      rw [evalLaw_zCyc_eq] at hfc0
      simp only [zCyc] at hfc0
      linarith
    obtain ⟨f, hf, hfle⟩ := cycle hs hc hqpass hqdom hqd
    obtain ⟨c', hc', hce⟩ := params_of_shape hf
    obtain ⟨a, ha, hpe⟩ := polyEval_of_canon hs n c' hc'
    have hle_y : price s n a y ≤ fy c := by
      unfold price fy
      refine sub_le_sub_right (evalLaw_mono hy fun x hx => ?_) _
      have ht : s - x ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hpe x]
      unfold canonEval
      rw [← hce (s - x)]
      exact (hfle (s - x) ht).2.trans (by rw [hqeq (s - x) ht, show s - (s - x) = x by ring])
    linarith [hbad a ha, hle_y, hfy_le]
  let A : Set (Fin (k / 2) → ℝ) := {c ∈ cube | fy c ≤ 0}
  have hbound_eps : ∃ ε ∈ Ioo (0 : ℝ) 1,
      ∀ c ∈ cube, 0 < (1 - ε) * fy c + ε * fc c := by
    by_cases hA : A.Nonempty
    · have hA_comp : IsCompact A :=
        hcomp.of_isClosed_subset (hfy_cont.preimage_isClosed_of_isClosed hclosed_cube isClosed_Iic)
          (fun _ hc => hc.1)
      obtain ⟨c₁, hc₁, hmin₁⟩ := hA_comp.exists_isMinOn hA (hfc_cont.mono fun _ hc => hc.1)
      have hη : 0 < fc c₁ := hfc_pos c₁ hc₁.1 hc₁.2
      obtain ⟨c₂, hc₂, hmin₂⟩ := hcomp.exists_isMinOn hcube_ne hfy_cont
      let M : ℝ := max 0 (-fy c₂) + 1
      have hM : 0 < M := by positivity
      let ε : ℝ := 2 * M / (2 * M + fc c₁)
      have hden : 0 < 2 * M + fc c₁ := by linarith
      refine ⟨ε, ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
      intro c hcm
      by_cases hmem : c ∈ A
      · have h1 : -M ≤ fy c := by
          have : -fy c₂ ≤ max 0 (-fy c₂) := le_max_right _ _
          have hm : fy c₂ ≤ fy c := hmin₂ hcm
          dsimp [M]
          linarith
        have h2 : fc c₁ ≤ fc c := hmin₁ hmem
        have h1ε : 1 - ε = fc c₁ / (2 * M + fc c₁) := by dsimp [ε]; field_simp; ring
        have hpos_val : 0 < M * fc c₁ / (2 * M + fc c₁) := div_pos (mul_pos hM hη) hden
        have hcalc : (1 - ε) * (-M) + ε * fc c₁ = M * fc c₁ / (2 * M + fc c₁) := by
          rw [h1ε]; dsimp [ε]; field_simp; ring
        have h1ε_nn : 0 ≤ 1 - ε := by rw [h1ε]; positivity
        have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
        nlinarith
      · have hfy_pos : 0 < fy c := lt_of_not_ge fun h => hmem ⟨hcm, h⟩
        have h1ε_pos : 0 < 1 - ε := by
          have : 1 - ε = fc c₁ / (2 * M + fc c₁) := by dsimp [ε]; field_simp; ring
          rw [this]; positivity
        have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
        nlinarith [hfc_nonneg c hcm]
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro c hcm
      have hfy_pos : 0 < fy c := lt_of_not_ge fun h => hA ⟨c, hcm, h⟩
      linarith [hfc_nonneg c hcm]
  obtain ⟨ε, hε, hpos⟩ := hbound_eps
  refine ⟨ε, hε, ?_⟩
  dsimp only
  rintro ⟨p, hpd, hpdom, hpbound⟩
  let q : ℝ[X] := p.comp (C s - X)
  obtain ⟨hqd, hqe⟩ := shift_poly s p
  have hqdom : ∀ t ∈ Icc (s - 2) (s + 2), 1 / t ≤ q.eval t := by
    intro t ht
    rw [hqe t]
    simpa using hpdom (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨f, hf, hfle⟩ := majorant (sub_pos.mpr hs) (by linarith) (hqd.trans hpd) hqdom
  obtain ⟨c, hcm, hce⟩ := params_of_shape hf
  have hcm' : c ∈ cube := fun i _ => hcm i
  have hraw_le (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) : rawEval s k c x ≤ p.eval x := by
    have ht : s - x ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := (hfle (s - x) ht).2
    rw [hqe (s - x), show s - (s - x) = x by ring, hce (s - x)] at h1
    exact h1
  have hy_le : fy c ≤ evalLaw y.1 (fun x => p.eval x) - y.2 :=
    sub_le_sub_right (evalLaw_mono hy hraw_le) _
  have hc_le : fc c ≤ evalLaw (zCyc s).1 (fun x => p.eval x) - (zCyc s).2 :=
    sub_le_sub_right (evalLaw_mono zCyc_valid hraw_le) _
  have hmix : evalLaw ((1 - ε) • y + ε • zCyc s).1 (fun x => p.eval x) -
      ((1 - ε) • y + ε • zCyc s).2 =
      (1 - ε) * (evalLaw y.1 (fun x => p.eval x) - y.2) +
      ε * (evalLaw (zCyc s).1 (fun x => p.eval x) - (zCyc s).2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      evalLaw_add, evalLaw_smul, smul_eq_mul]
    ring
  have := hpos c hcm'
  nlinarith [hε.1, hε.2]

/-! ### 5. All-degree Helly-Sion minimax and unified equivalence. -/

def mixDatum {ι : Type*} (t : Finset ι) (w : ι → ℝ) (z : ι → Law × ℝ) : Law × ℝ :=
  ∑ i ∈ t, w i • z i

private theorem convex_mix_mem {S : Set (Law × ℝ)} (hc : Convex ℝ S)
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (z : ι → Law × ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ S) :
    mixDatum t w z ∈ S := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat] at hsum
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
    have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hrest_nn : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg hwt
    have hmem_a : z a ∈ S := hz a (Finset.mem_insert_self a t)
    have hmem_t : ∀ i ∈ t, z i ∈ S := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    unfold mixDatum
    rw [Finset.sum_insert hat]
    rcases hrest_nn.eq_or_lt with h0 | hpos
    · have hwa1 : w a = 1 := by linarith
      have hw0 : ∀ i ∈ t, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hwt).mp h0.symm
      have hzt : ∑ i ∈ t, w i • z i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_smul]
      rw [hwa1, one_smul, hzt, add_zero]
      exact hmem_a
    · let r := ∑ i ∈ t, w i
      have hsub : mixDatum t (fun i => w i / r) z ∈ S := by
        apply ih (fun i => w i / r)
        · intro i hi; exact div_nonneg (hwt i hi) hpos.le
        · simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']
        · exact hmem_t
      have heq : w a • z a + ∑ i ∈ t, w i • z i =
          w a • z a + r • mixDatum t (fun i => w i / r) z := by
        unfold mixDatum
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
      rw [heq]
      exact hc hmem_a hsub hwa hpos.le hsum

theorem helly_sion_common {s : ℝ} (hs : 2 < s) (n : ℕ)
    {S : Set (Law × ℝ)} (hc : Convex ℝ S) (hvalid : ∀ z ∈ S, validLaw z.1)
    (no : ¬ ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ z ∈ S, price s n a z ≤ 0) :
    ∃ V : Finset S, V.card ≤ n / 2 + 1 ∧
      (¬ ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ z ∈ V, price s n a z.val ≤ 0) ∧
      ∃ w : V → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z : V, w z = 1) ∧
        mixDatum Finset.univ w (fun z => z.val.val) ∈ S ∧
        ∀ a ∈ vietaBox (s - 2) (s + 2) (n / 2),
          0 < price s n a (mixDatum Finset.univ w (fun z => z.val.val)) := by
  classical
  let box := vietaBox (s - 2) (s + 2) (n / 2)
  let allowed : S → Set (Fin (n / 2) → ℝ) := fun z => box ∩ {a | price s n a z.val ≤ 0}
  have hV : ∃ V : Finset S, V.card ≤ n / 2 + 1 ∧
      ¬ ∃ a ∈ box, ∀ z ∈ V, price s n a z.val ≤ 0 := by
    by_contra! good
    have h1 (z : S) : Convex ℝ (allowed z) :=
      (price_convexOn hs n (hvalid _ z.property)).quasiconvexOn 0
    have h2 (z : S) : IsCompact (allowed z) :=
      (vietaBox_compact _ _ _).inter_right (isClosed_le (price_continuous s n z.val) continuous_const)
    have h3 (V : Finset S) (hcard : V.card ≤ Module.finrank ℝ (Fin (n / 2) → ℝ) + 1) :
        (⋂ z ∈ V, allowed z).Nonempty := by
      have hdim : Module.finrank ℝ (Fin (n / 2) → ℝ) = n / 2 := by
        simp [Module.finrank_pi (R := ℝ) (ι := Fin (n / 2))]
      obtain ⟨a, ha, hu⟩ := good V (by rw [hdim] at hcard; exact hcard)
      exact ⟨a, mem_iInter₂.mpr fun z hz => ⟨ha, hu z hz⟩⟩
    obtain ⟨a, ha⟩ := Convex.helly_theorem_compact' h1 h2 h3
    rcases S.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
    · have hlr : s - 2 ≤ s + 2 := by linarith
      obtain ⟨a₀, ha₀⟩ := vietaBox_nonempty (sub_pos.mpr hs) hlr (n / 2)
      exact no ⟨a₀, ha₀, by simp [h]⟩
    · have he (z : S) := mem_iInter.mp ha z
      exact no ⟨a, (he ⟨z₀, hz₀⟩).1, fun z hz => (he ⟨z, hz⟩).2⟩
  obtain ⟨V, hVcard, hVno⟩ := hV
  let f : (Fin (n / 2) → ℝ) → (V → ℝ) → ℝ := fun a w =>
    ∑ z : V, w z * price s n a z.val.val
  let t : Set (V → ℝ) := Set.range fun z : V => Pi.single z (1 : ℝ)
  have ht_fin : t.Finite := Set.finite_range _
  have hconv_w : Convex ℝ (convexHull ℝ t) := convex_convexHull ℝ t
  have hw_simp (w : V → ℝ) (hw : w ∈ convexHull ℝ t) :
      (∀ z : V, 0 ≤ w z) ∧ ∑ z : V, w z = 1 := by
    have hsub : t ⊆ stdSimplex ℝ V := by
      rintro _ ⟨z, rfl⟩
      exact ⟨fun i => by simp [Pi.single_apply]; split_ifs <;> norm_num,
        by simp [Pi.single_apply]⟩
    have hm := convexHull_min hsub (convex_stdSimplex ℝ V) hw
    exact ⟨hm.1, hm.2⟩
  have hfin_pos (a : Fin (n / 2) → ℝ) (ha : a ∈ box) : ∃ w ∈ t, 0 < f a w := by
    by_contra! hle
    apply hVno
    refine ⟨a, ha, fun z hz => ?_⟩
    have := hle (Pi.single ⟨z, hz⟩ 1) ⟨⟨z, hz⟩, rfl⟩
    simpa [f, Pi.single_apply] using this
  have hleft_cvx (w : V → ℝ) (hw : w ∈ convexHull ℝ t) : ConvexOn ℝ box (fun a => f a w) := by
    obtain ⟨hwnn, _⟩ := hw_simp w hw
    refine ⟨vietaBox_convex _ _ _, fun a ha b hb α β hα hβ hαβ => ?_⟩
    dsimp [f]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hc' := (price_convexOn hs n (hvalid _ z.val.property)).2 ha hb hα hβ hαβ
    simp only [smul_eq_mul] at hc' ⊢
    nlinarith [hwnn z]
  have hleft_cont (w : V → ℝ) : Continuous (fun a => f a w) := by
    refine continuous_finsetSum _ fun z _ => continuous_const.mul (price_continuous s n z.val.val)
  have hright_lin (a : Fin (n / 2) → ℝ) : ConcaveOn ℝ (convexHull ℝ t) (f a) := by
    refine ⟨hconv_w, fun w₁ _ w₂ _ α β _ _ _ => ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    have h1 : ∑ z : V, α * (w₁ z * price s n a z.val.val) =
        ∑ z : V, α * w₁ z * price s n a z.val.val :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ z : V, β * (w₂ z * price s n a z.val.val) =
        ∑ z : V, β * w₂ z * price s n a z.val.val :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
  have hright_cont (a : Fin (n / 2) → ℝ) : Continuous (f a) := by
    dsimp [f]; fun_prop
  obtain ⟨w, hw, hwpos⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := f)
    (vietaBox_nonempty (sub_pos.mpr hs) (by linarith) (n / 2))
    (vietaBox_compact _ _ _)
    (fun w _ => (hleft_cont w).continuousOn.lowerSemicontinuousOn)
    (fun w hw => (hleft_cvx w hw).quasiconvexOn)
    hconv_w
    (fun a _ => (hright_cont a).continuousOn.upperSemicontinuousOn)
    (fun a _ => (hright_lin a).quasiconcaveOn)
    (vietaBox_convex _ _ _)
    ht_fin
    (subset_convexHull ℝ t)
    hfin_pos
  obtain ⟨hwnn, hwsum⟩ := hw_simp w hw
  have hmem : mixDatum Finset.univ w (fun z => z.val.val) ∈ S :=
    convex_mix_mem hc Finset.univ w (fun z => z.val.val) (fun z _ => hwnn z) hwsum
      (fun z _ => z.val.property)
  refine ⟨V, hVcard, hVno, w, hwnn, hwsum, hmem, fun a ha => ?_⟩
  rw [mixDatum, price_mix a Finset.univ w (fun z => z.val.val)]
  exact hwpos a ha

theorem finite_mixture_obstruction {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) (n : ℕ)
    {S : Set (Law × ℝ)} (hconv : Convex ℝ S) (hvalid : ∀ z ∈ S, validLaw z.1)
    (hcyc_mem : zCyc s ∈ S)
    (no : ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) :
    ∃ (k : ℕ) (_hk : k ≤ n / 2 + 2) (z : Fin k → Law × ℝ) (w : Fin k → ℝ),
      (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        evalLaw (∑ i, w i • z i).1 (fun x => p.eval x) ≤ (∑ i, w i • z i).2 := by
  have no_box : ¬ ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ z ∈ S, price s n a z ≤ 0 := by
    rintro ⟨a, _, ha⟩
    obtain ⟨p, hpd, hpdom, hpeq, _⟩ := realize_polyEval_x hs hc n a
    apply no
    refine ⟨p, hpd, hpdom, fun z hz => ?_⟩
    have he := evalLaw_mono (hvalid z hz) (fun x hx => (hpeq x hx).le)
    have hp := ha z hz
    unfold price at hp
    linarith
  obtain ⟨V, hVcard, _, w, hwnn, hwsum, hmem, hbad⟩ :=
    helly_sion_common hs n hconv hvalid no_box
  let y := mixDatum Finset.univ w (fun z => z.val.val)
  obtain ⟨ε, hε, hno_y'⟩ := no_poly_near_cycle hs hc n (hvalid y hmem) hbad
  let e : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let z' : Fin (V.card + 1) → Law × ℝ := Fin.cons (zCyc s) (fun i => (e i).val.val)
  let w' : Fin (V.card + 1) → ℝ := Fin.cons ε (fun i => (1 - ε) * w (e i))
  refine ⟨V.card + 1, by omega, z', w', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [z', hcyc_mem]
    · intro j; simp [z', (e j).val.property]
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [w'] using hε.1.le
    · intro j; simpa [w'] using mul_nonneg (sub_nonneg.mpr hε.2.le) (hwnn (e j))
  · rw [Fin.sum_univ_succ]
    simp only [w', Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    rw [Equiv.sum_comp e w, hwsum]
    ring
  · have hsum_eq : ∑ i : Fin (V.card + 1), w' i • z' i = (1 - ε) • y + ε • zCyc s := by
      rw [Fin.sum_univ_succ]
      simp only [z', w', Fin.cons_zero, Fin.cons_succ]
      have htail : ∑ j : Fin V.card, ((1 - ε) * w (e j)) • (e j).val.val = (1 - ε) • y := by
        unfold y mixDatum
        rw [Finset.smul_sum, ← Equiv.sum_comp e (fun v => (1 - ε) • (w v • v.val.val))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      rw [htail, add_comm]
    rw [hsum_eq]
    exact hno_y'

theorem all_degree_equivalence {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) (n : ℕ)
    {S : Set (Law × ℝ)} (hconv : Convex ℝ S) (hvalid : ∀ z ∈ S, validLaw z.1)
    (hcyc_mem : zCyc s ∈ S) :
    ((∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2)
      ↔
      (∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
        ∀ z ∈ S, evalLaw z.1 (canonEval s n c) ≤ z.2)) ∧
    ((∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2)
      ↔
      (∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ z ∈ S, price s n a z ≤ 0)) ∧
    ((∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2)
      ↔
      (∀ z ∈ S, ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        evalLaw z.1 (fun x => p.eval x) ≤ z.2)) ∧
    ((∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2)
      ↔
      (∀ (V : Finset S), V.card ≤ n / 2 + 1 →
        ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
          (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
          pass s (p.comp (C s - X)) ∧
          ∀ z ∈ V, evalLaw z.val.1 (fun x => p.eval x) ≤ z.val.2)) := by
  have hcyc : ∀ p : ℝ[X], (∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) →
      1 + (32 / 3) * p.eval 2 + (16 / 3) * p.eval (-1) ≤ s := fun p hp =>
    (evalLaw_zCyc_le_iff s p).mp (hp (zCyc s) hcyc_mem)
  have h1 := exists_common_iff_params (n := n) hs hc S hvalid hcyc
  have h2 : (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) ↔
      (∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2), ∀ z ∈ S, price s n a z ≤ 0) := by
    rw [h1]
    constructor
    · rintro ⟨c, hcm, hcb⟩
      obtain ⟨a, ha, hpe⟩ := polyEval_of_canon hs n c hcm
      exact ⟨a, ha, fun z hz => by
        unfold price
        have heq : evalLaw z.1 (polyEval s n a) = evalLaw z.1 (canonEval s n c) := by
          unfold evalLaw; exact Finset.sum_congr rfl fun x _ => by rw [hpe x]
        linarith [hcb z hz]⟩
    · rintro ⟨a, ha, hab⟩
      obtain ⟨p, hpd, hpdom, hpeq, _⟩ := realize_polyEval_x hs hc n a
      exact h1.mp ⟨p, hpd, hpdom, fun z hz => by
        have he := evalLaw_mono (hvalid z hz) (fun x hx => (hpeq x hx).le)
        have hp := hab z hz
        unfold price at hp
        linarith⟩
  have h3 : (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) ↔
      (∀ z ∈ S, ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        evalLaw z.1 (fun x => p.eval x) ≤ z.2) := by
    constructor
    · rintro ⟨p, hpd, hpdom, hbound⟩ z hz
      exact ⟨p, hpd, hpdom, hbound z hz⟩
    · intro hall
      by_contra no
      obtain ⟨k, _, z, w, hz, hw, hws, hbad⟩ :=
        finite_mixture_obstruction hs hc n hconv hvalid hcyc_mem no
      have hm : ∑ i, w i • z i ∈ S :=
        convex_mix_mem hconv Finset.univ w z (fun i _ => hw i) hws (fun i _ => hz i)
      exact hbad (hall _ hm)
  have h4 : (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) ↔
      (∀ (V : Finset S), V.card ≤ n / 2 + 1 →
        ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
          (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
          pass s (p.comp (C s - X)) ∧
          ∀ z ∈ V, evalLaw z.val.1 (fun x => p.eval x) ≤ z.val.2) := by
    constructor
    · intro h V _
      obtain ⟨a, _, hab⟩ := h2.mp h
      obtain ⟨p, hpd, hpdom, hpeq, hpc⟩ := realize_polyEval_x hs hc n a
      refine ⟨p, hpd, hpdom, ?_, fun z _ => ?_⟩
      · unfold pass
        simp only [eval_comp, eval_sub, eval_C, eval_X]
        rw [show s - (s - 2) = 2 by ring, show s - (s + 1) = -1 by ring]
        exact hpc.le
      · have he := evalLaw_mono (hvalid z.val z.property) (fun x hx => (hpeq x hx).le)
        have hp := hab z.val z.property
        unfold price at hp
        linarith
    · intro hV
      rw [h2]
      by_contra no_box
      obtain ⟨V, hVcard, hVno, _⟩ := helly_sion_common hs n hconv hvalid no_box
      obtain ⟨p, hpd, hpdom, hpass, hpV⟩ := hV V hVcard
      let q : ℝ[X] := p.comp (C s - X)
      obtain ⟨hqd, hqe⟩ := shift_poly s p
      have hqdom : dominates s q := by
        intro t ht
        rw [hqe t]
        simpa using hpdom (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨f, hf, hfle⟩ := cycle hs hc hpass hqdom (hqd.trans hpd)
      obtain ⟨c, hcm, hce⟩ := params_of_shape hf
      obtain ⟨a, ha, hpe⟩ := polyEval_of_canon hs n c hcm
      apply hVno
      refine ⟨a, ha, fun z hz => ?_⟩
      unfold price
      have hle : evalLaw z.val.1 (polyEval s n a) ≤ evalLaw z.val.1 (fun x => p.eval x) :=
        evalLaw_mono (hvalid z.val z.property) fun x hx => by
          have ht : s - x ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rw [hpe x]
          unfold canonEval
          rw [← hce (s - x)]
          have := (hfle (s - x) ht).2
          rw [hqe (s - x), show s - (s - x) = x by ring] at this
          exact this
      linarith [hpV z hz]
  exact ⟨h1, h2, h3, h4⟩

end Clone2.Normal
