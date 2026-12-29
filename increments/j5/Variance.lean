import JointContact
import Mathlib.Analysis.Real.Sqrt

/-! Full formalization of `a22886/low-dim-ASEP-APPT`, Lemma `lem:variance`
(`main.tex:1726-1815`, `checks/variance.py`):

1. Elementary extreme-point characterization (`polytope_extreme_induction`) for any two-constraint
   nonnegative orthant polytope `{y : Fin 7 → ℝ | y ≥ 0 ∧ ∑ y_i ≤ 2 ∧ b · y ≤ 2.1108}` with `b > 0`,
   proving without any external solver or `native_decide` that every convex-closed predicate holding
   at the origin, the 7 singletons `y_i = min(2, 2.1108 / b_i)`, and the straddling two-entry
   vertices (`min(b_i, b_j) < 1.0554 < max(b_i, b_j)`) holds on the entire polytope.
2. Exact 19-vertex rational-square verification (pure kernel reduction, ZERO `native_decide`) for
   both `bFixed` (`d = 1/2`) and `bRelaxed` (`t₀ ∈ {1, 2}`), plus Minkowski norm convexity and
   `t₀ ∈ [1, 2]` concavity proving `eq:variance` (`polytope_fixed_bounds`,
   `polytope_relaxed_concavity`, `eq_variance_of_scaled`).
3. Full `lem:variance` (`lem_variance_scaled`, `lem_variance_certificate`,
   `lem_variance_contactPair`) connecting active kernels `(1, v, w)` of `H x 5 6` ($M_7$) or
   `H x 6 5` ($M_6$) and `M = 1 + N_8` (convex average of `1 / (1 + v^2 + w^2)`) to Row 0 of
   Theorem `thm:comparison`:
   - `0 < ε ∧ ε ≤ 0.375` where `ε = (1 - M) / M`,
   - `m ≥ 1.202 * √V₀`,
   - `m + x 8 / ε ≥ max 2.220 (√(2 / (3 * ε))) * √V₀`. -/

namespace Qutrit.Variance
noncomputable section
open Qutrit Matrix Set
open scoped BigOperators

/-! ### 1. Mean, sum of squared deviations, and `z`-space representation -/

/-- Mean `m` of the first eight eigenvalues `x 0, ..., x 7` (`λ₁, ..., λ₈`). -/
def mean8 (x : Spec) : ℝ :=
  (∑ j : Fin 8, x j.castSucc) / 8

/-- Sum of squared deviations `V₀` of the first eight eigenvalues `x 0, ..., x 7`. -/
def var8 (x : Spec) : ℝ :=
  ∑ j : Fin 8, (x j.castSucc - mean8 x) ^ 2

/-- Tail sums `s_j(z) = ∑_{k ≥ j} z_k` for `z : Fin 7 → ℝ` and `j : Fin 8`. -/
def tailSum (z : Fin 7 → ℝ) (j : Fin 8) : ℝ :=
  ∑ k : Fin 7, if j.val ≤ k.val then z k else 0

/-- Normalized mean `a(z) = (1/8) ∑_{k=0}^6 (k + 1) z_k` (`data(z)[0]` in `variance.py`). -/
def aData (z : Fin 7 → ℝ) : ℝ :=
  (∑ k : Fin 7, ((k.val + 1 : ℕ) : ℝ) * z k) / 8

/-- Normalized sum of squared deviations `v₀(z)` (`data(z)[1]` in `variance.py`). -/
def v0Data (z : Fin 7 → ℝ) : ℝ :=
  ∑ j : Fin 8, (tailSum z j - aData z) ^ 2

/-- `z(y, t₀)` agreeing with `y` on `0..5` and scaling entry `6` (`z_7` in 1-indexed TeX) by `t₀`. -/
def zScale (y : Fin 7 → ℝ) (t : ℝ) : Fin 7 → ℝ :=
  fun k => if k = 6 then t * y 6 else y k

theorem aData_linear (α β : ℝ) (z₁ z₂ : Fin 7 → ℝ) :
    aData (fun k => α * z₁ k + β * z₂ k) = α * aData z₁ + β * aData z₂ := by
  simp only [aData, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  ring

theorem tailSum_linear (α β : ℝ) (z₁ z₂ : Fin 7 → ℝ) (j : Fin 8) :
    tailSum (fun k => α * z₁ k + β * z₂ k) j = α * tailSum z₁ j + β * tailSum z₂ j := by
  unfold tailSum
  have h (k : Fin 7) :
      (if j.val ≤ k.val then α * z₁ k + β * z₂ k else 0) =
      α * (if j.val ≤ k.val then z₁ k else 0) + β * (if j.val ≤ k.val then z₂ k else 0) := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem zScale_linear_y (α β : ℝ) (y₁ y₂ : Fin 7 → ℝ) (t : ℝ) :
    zScale (fun k => α * y₁ k + β * y₂ k) t =
      fun k => α * zScale y₁ t k + β * zScale y₂ t k := by
  funext k
  unfold zScale
  split_ifs <;> ring

/-! ### 2. Euclidean norm convexity on `Fin 8 → ℝ` (elementary Cauchy-Schwarz + Minkowski) -/

private theorem cauchy_schwarz_fin8 (u w : Fin 8 → ℝ) :
    (∑ j : Fin 8, u j * w j) ^ 2 ≤ (∑ j : Fin 8, u j ^ 2) * (∑ j : Fin 8, w j ^ 2) := by
  have hid :
      2 * ((∑ i : Fin 8, u i ^ 2) * (∑ j : Fin 8, w j ^ 2) - (∑ i : Fin 8, u i * w i) ^ 2) =
      ∑ i : Fin 8, ∑ j : Fin 8, (u i * w j - u j * w i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin 8, ∑ j : Fin 8, (u i * w j) ^ 2) =
        (∑ i : Fin 8, u i ^ 2) * (∑ j : Fin 8, w j ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ i : Fin 8, ∑ j : Fin 8, (u j * w i) ^ 2) =
        (∑ i : Fin 8, u i ^ 2) * (∑ j : Fin 8, w j ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ i : Fin 8, ∑ j : Fin 8, 2 * (u i * w j) * (u j * w i)) =
        2 * (∑ i : Fin 8, u i * w i) ^ 2 := by
      have hterm (i j : Fin 8) :
          2 * (u i * w j) * (u j * w i) = 2 * ((u i * w i) * (u j * w j)) := by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    linarith
  have hnn : 0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, (u i * w j - u j * w i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem sqrt_sum_sq_add_le (u w : Fin 8 → ℝ) :
    Real.sqrt (∑ j : Fin 8, (u j + w j) ^ 2) ≤
      Real.sqrt (∑ j : Fin 8, u j ^ 2) + Real.sqrt (∑ j : Fin 8, w j ^ 2) := by
  have hu : 0 ≤ ∑ j : Fin 8, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ ∑ j : Fin 8, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := cauchy_schwarz_fin8 u w
  have hdot : ∑ j : Fin 8, u j * w j ≤
      Real.sqrt (∑ j : Fin 8, u j ^ 2) * Real.sqrt (∑ j : Fin 8, w j ^ 2) := by
    rw [← Real.sqrt_mul hu]
    calc ∑ j : Fin 8, u j * w j
        ≤ |∑ j : Fin 8, u j * w j| := le_abs_self _
      _ = Real.sqrt ((∑ j : Fin 8, u j * w j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ j : Fin 8, u j ^ 2) * (∑ j : Fin 8, w j ^ 2)) := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_le_left (by positivity)]
  have hexp : ∑ j : Fin 8, (u j + w j) ^ 2 =
      (∑ j : Fin 8, u j ^ 2) + 2 * (∑ j : Fin 8, u j * w j) + (∑ j : Fin 8, w j ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib]
    have h2 : ∑ j : Fin 8, 2 * u j * w j = 2 * ∑ j : Fin 8, u j * w j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw]
  linarith

private theorem sqrt_v0Data_convex (u w : Fin 7 → ℝ) (s t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (v0Data (zScale (fun k => (1 - t) * u k + t * w k) s)) ≤
      (1 - t) * Real.sqrt (v0Data (zScale u s)) + t * Real.sqrt (v0Data (zScale w s)) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  let du : Fin 8 → ℝ := fun j => tailSum (zScale u s) j - aData (zScale u s)
  let dw : Fin 8 → ℝ := fun j => tailSum (zScale w s) j - aData (zScale w s)
  have hdev : (fun j : Fin 8 =>
      tailSum (zScale (fun k => (1 - t) * u k + t * w k) s) j -
        aData (zScale (fun k => (1 - t) * u k + t * w k) s)) =
      fun j => (1 - t) * du j + t * dw j := by
    funext j
    rw [zScale_linear_y, tailSum_linear, aData_linear]
    dsimp only [du, dw]
    ring
  unfold v0Data
  simp_rw [congrFun hdev]
  calc Real.sqrt (∑ j : Fin 8, ((1 - t) * du j + t * dw j) ^ 2)
      ≤ Real.sqrt (∑ j : Fin 8, ((1 - t) * du j) ^ 2) +
          Real.sqrt (∑ j : Fin 8, (t * dw j) ^ 2) :=
        sqrt_sum_sq_add_le (fun j => (1 - t) * du j) (fun j => t * dw j)
    _ = (1 - t) * Real.sqrt (∑ j : Fin 8, du j ^ 2) +
          t * Real.sqrt (∑ j : Fin 8, dw j ^ 2) := by
        have hscale (c : ℝ) (hc : 0 ≤ c) (f : Fin 8 → ℝ) :
            Real.sqrt (∑ j : Fin 8, (c * f j) ^ 2) = c * Real.sqrt (∑ j : Fin 8, f j ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
        rw [hscale (1 - t) h1t du, hscale t ht0 dw]

private theorem v0Data_convex (u w : Fin 7 → ℝ) (s t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    v0Data (zScale (fun k => (1 - t) * u k + t * w k) s) ≤
      (1 - t) * v0Data (zScale u s) + t * v0Data (zScale w s) := by
  let du : Fin 8 → ℝ := fun j => tailSum (zScale u s) j - aData (zScale u s)
  let dw : Fin 8 → ℝ := fun j => tailSum (zScale w s) j - aData (zScale w s)
  have hdev (j : Fin 8) :
      tailSum (zScale (fun k => (1 - t) * u k + t * w k) s) j -
        aData (zScale (fun k => (1 - t) * u k + t * w k) s) =
      (1 - t) * du j + t * dw j := by
    rw [zScale_linear_y, tailSum_linear, aData_linear]
    dsimp only [du, dw]
    ring
  unfold v0Data
  simp_rw [hdev]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : 0 ≤ t * (1 - t) * (du j - dw j) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
  linarith

/-! ### 3. Two-constraint nonnegative-orthant polytope extreme-point characterization -/

/-- The two-constraint polytope `{y ≥ 0 | ∑ y_i ≤ 2 ∧ b · y ≤ 2.1108}`. -/
def InPolytope (b : Fin 7 → ℝ) (y : Fin 7 → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∑ i, y i ≤ 2) ∧ (∑ i, b i * y i ≤ (2.1108 : ℝ))

def pt1 (i : Fin 7) (a : ℝ) : Fin 7 → ℝ :=
  fun u => if u = i then a else 0

def pt2 (i j : Fin 7) (a c : ℝ) : Fin 7 → ℝ :=
  fun u => if u = i then a else if u = j then c else 0

/-- Singleton nonzero vertex `y_i = min(2, 2.1108 / b_i)`. -/
def singletonVertex (b : Fin 7 → ℝ) (i : Fin 7) : Fin 7 → ℝ :=
  pt1 i (min 2 ((2.1108 : ℝ) / b i))

/-- Two-entry nonzero vertex with both constraints tight (`y_i + y_j = 2`, `b_i y_i + b_j y_j = 2.1108`). -/
def pairVertex (b : Fin 7 → ℝ) (i j : Fin 7) : Fin 7 → ℝ :=
  let u := ((2.1108 : ℝ) - 2 * b j) / (b i - b j)
  pt2 i j u (2 - u)

/-- Straddling condition `i < j` and `min(b_i, b_j) < 1.0554 < max(b_i, b_j)`. -/
def straddles (b : Fin 7 → ℝ) (i j : Fin 7) : Prop :=
  i < j ∧ min (b i) (b j) < (1.0554 : ℝ) ∧ (1.0554 : ℝ) < max (b i) (b j)

private def supp (y : Fin 7 → ℝ) : Finset (Fin 7) :=
  open Classical in
  Finset.univ.filter fun k => 0 < y k

private theorem sum_pt1 (i : Fin 7) (a : ℝ) : ∑ k : Fin 7, pt1 i a k = a := by
  simp [pt1]

private theorem dot_pt1 (b : Fin 7 → ℝ) (i : Fin 7) (a : ℝ) :
    ∑ k : Fin 7, b k * pt1 i a k = b i * a := by
  have h (k : Fin 7) : b k * pt1 i a k = if k = i then b i * a else 0 := by
    unfold pt1; split_ifs with hk
    · subst hk; rfl
    · ring
  simp_rw [h]
  simp

private theorem sum_pt2 {i j : Fin 7} (hij : i ≠ j) (a c : ℝ) :
    ∑ k : Fin 7, pt2 i j a c k = a + c := by
  have h (k : Fin 7) : pt2 i j a c k = pt1 i a k + pt1 j c k := by
    unfold pt2 pt1
    split_ifs with h1 h2
    · exfalso; exact hij (h1.symm.trans h2)
    · ring
    · ring
    · ring
  simp_rw [h, Finset.sum_add_distrib, sum_pt1]

private theorem dot_pt2 (b : Fin 7 → ℝ) {i j : Fin 7} (hij : i ≠ j) (a c : ℝ) :
    ∑ k : Fin 7, b k * pt2 i j a c k = b i * a + b j * c := by
  have h (k : Fin 7) : b k * pt2 i j a c k = b k * pt1 i a k + b k * pt1 j c k := by
    unfold pt2 pt1
    split_ifs with h1 h2
    · exfalso; exact hij (h1.symm.trans h2)
    · ring
    · ring
    · ring
  simp_rw [h, Finset.sum_add_distrib, dot_pt1]

private theorem card_supp_pt1_le (i : Fin 7) (a : ℝ) : (supp (pt1 i a)).card ≤ 1 := by
  classical
  calc (supp (pt1 i a)).card
      ≤ ({i} : Finset (Fin 7)).card := by
        apply Finset.card_le_card
        intro k hk
        by_contra hne
        simp only [Finset.mem_singleton] at hne
        have hk' : 0 < pt1 i a k := (Finset.mem_filter.mp hk).2
        simp only [pt1, if_neg hne] at hk'
        exact lt_irrefl 0 hk'
    _ = 1 := Finset.card_singleton i

/-- Ray perturbation step for support size `≥ 3`: moving along a zero-sum, `b`-orthogonal
direction supported inside `supp y` hits a boundary point of strictly smaller support. -/
private theorem ray_endpoint {b y δ : Fin 7 → ℝ}
    (hy : InPolytope b y)
    (hsupp : ∀ m, m ∉ supp y → δ m = 0)
    (hsum0 : ∑ m, δ m = 0)
    (hdot0 : ∑ m, b m * δ m = 0)
    (hneg : ∃ m, δ m < 0) :
    ∃ t : ℝ, 0 < t ∧ InPolytope b (fun m => y m + t * δ m) ∧
      (supp (fun m => y m + t * δ m)).card < (supp y).card := by
  classical
  let Neg : Finset (Fin 7) := Finset.univ.filter fun m => δ m < 0
  obtain ⟨m₀, hm₀⟩ := hneg
  have hNeg_ne : Neg.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ :=
    Finset.exists_min_image Neg (fun m => y m / (-δ m)) hNeg_ne
  have hδ₁ : δ m₁ < 0 := (Finset.mem_filter.mp hm₁_mem).2
  have hm₁_supp : m₁ ∈ supp y := by
    by_contra hnot
    have := hsupp m₁ hnot
    linarith
  have hy₁ : 0 < y m₁ := (Finset.mem_filter.mp hm₁_supp).2
  let t := y m₁ / (-δ m₁)
  have ht_pos : 0 < t := div_pos hy₁ (neg_pos.mpr hδ₁)
  refine ⟨t, ht_pos, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m
    by_cases hdm : δ m < 0
    · have hle : t ≤ y m / (-δ m) :=
        hm₁_min m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hdm⟩)
      have hmul : t * (-δ m) ≤ y m := (le_div_iff₀ (neg_pos.mpr hdm)).mp hle
      linarith
    · push Not at hdm
      nlinarith [hy.1 m, ht_pos]
  · change ∑ m, (y m + t * δ m) ≤ 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero]
    exact hy.2.1
  · change ∑ m, b m * (y m + t * δ m) ≤ (2.1108 : ℝ)
    have hdot : ∑ m, b m * (y m + t * δ m) = ∑ m, b m * y m + t * ∑ m, b m * δ m := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hdot, hdot0, mul_zero, add_zero]
    exact hy.2.2
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨m₁, hm₁_supp, ?_⟩
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hval : y m₁ + t * δ m₁ = 0 := by
        dsimp only [t]
        have hne : δ m₁ ≠ 0 := hδ₁.ne
        field_simp [hne]
        ring
      linarith
    · intro m hm
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      by_contra hnot
      have hd0 : δ m = 0 := hsupp m hnot
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hy0 : y m = 0 := le_antisymm hnot (hy.1 m)
      change 0 < y m + t * δ m at hm
      rw [hy0, hd0, mul_zero, add_zero] at hm
      exact lt_irrefl 0 hm

set_option maxHeartbeats 800000 in
/-- Elementary extreme-point induction for `InPolytope b`: every convex-closed predicate `Φ`
holding at `0`, the 7 `singletonVertex b i`, and the straddling `pairVertex b i j` holds on the
entire polytope `InPolytope b`. -/
theorem polytope_extreme_induction {b : Fin 7 → ℝ} (hb : ∀ i, 0 < b i)
    {Φ : (Fin 7 → ℝ) → Prop}
    (hconv : ∀ u w : Fin 7 → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Φ u → Φ w →
      Φ (fun k => (1 - t) * u k + t * w k))
    (h0 : Φ 0)
    (h1 : ∀ i : Fin 7, Φ (singletonVertex b i))
    (h2 : ∀ i j : Fin 7, straddles b i j → Φ (pairVertex b i j))
    {y : Fin 7 → ℝ} (hy : InPolytope b y) : Φ y := by
  classical
  have hradial : ∀ z : Fin 7 → ℝ, ∀ τ : ℝ, 1 ≤ τ → Φ (fun k => τ * z k) → Φ z := by
    intro z τ hτ hΦz
    have hτpos : 0 < τ := by linarith
    have heq : z = fun k => (1 - 1 / τ) * (0 : Fin 7 → ℝ) k + (1 / τ) * (τ * z k) := by
      funext k
      simp only [Pi.zero_apply, mul_zero, zero_add]
      field_simp [hτpos.ne']
    rw [heq]
    exact hconv 0 (fun k => τ * z k) (1 / τ) (by positivity)
      (div_le_one_of_le₀ hτ hτpos.le) h0 hΦz
  suffices hmain : ∀ n : ℕ, ∀ z : Fin 7 → ℝ, (supp z).card ≤ n → InPolytope b z → Φ z from
    hmain (supp y).card y le_rfl hy
  intro n
  induction n with
  | zero =>
    intro z hcard hz
    have hz0 : z = 0 := by
      funext k
      have hk_not : k ∉ supp z := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]; exact Finset.notMem_empty k
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      exact le_antisymm hk_not (hz.1 k)
    rwa [hz0]
  | succ n ih =>
    intro z hcard hz
    rcases Nat.lt_or_eq_of_le hcard with hlt | heq
    · exact ih z (Nat.lt_succ_iff.mp hlt) hz
    by_cases hn0 : n = 0
    · -- Support size = 1
      subst hn0
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp heq
      have hi_mem : i ∈ supp z := by rw [hi_eq]; exact Finset.mem_singleton_self i
      have hzi_pos : 0 < z i := (Finset.mem_filter.mp hi_mem).2
      have hzk_zero (k : Fin 7) (hk : k ≠ i) : z k = 0 := by
        have hnot : k ∉ supp z := by rw [hi_eq]; simpa using hk
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hz.1 k)
      have hz_pt : z = pt1 i (z i) := by
        funext k; unfold pt1; split_ifs with hk
        · subst hk; rfl
        · exact hzk_zero k hk
      have hsum_i : z i ≤ 2 := by
        have := hz.2.1; rw [hz_pt, sum_pt1] at this; exact this
      have hdot_i : z i ≤ (2.1108 : ℝ) / b i := by
        have := hz.2.2; rw [hz_pt, dot_pt1] at this
        rw [le_div_iff₀ (hb i)]; linarith
      let M := min (2 : ℝ) ((2.1108 : ℝ) / b i)
      have hzi_le : z i ≤ M := le_min hsum_i hdot_i
      have hM_pos : 0 < M := lt_of_lt_of_le hzi_pos hzi_le
      refine hradial z (M / z i) ((one_le_div hzi_pos).mpr hzi_le) ?_
      have hsing : (fun k => M / z i * z k) = singletonVertex b i := by
        funext k
        rw [hz_pt]
        unfold singletonVertex pt1
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte]; exact div_mul_cancel₀ M hzi_pos.ne'
        · simp [hk]
      rw [hsing]
      exact h1 i
    by_cases hn1 : n = 1
    · -- Support size = 2
      subst hn1
      obtain ⟨a, c, hac, hsupp_eq⟩ := Finset.card_eq_two.mp heq
      have ⟨i, j, hij_lt, hij_eq⟩ : ∃ i j : Fin 7, i < j ∧ supp z = {i, j} := by
        rcases lt_trichotomy a c with hlt | rfl | hgt
        · exact ⟨a, c, hlt, hsupp_eq⟩
        · exact (hac rfl).elim
        · refine ⟨c, a, hgt, ?_⟩; rw [hsupp_eq, Finset.pair_comm]
      have hij : i ≠ j := hij_lt.ne
      have hzi_pos : 0 < z i :=
        (Finset.mem_filter.mp (by rw [hij_eq]; simp : i ∈ supp z)).2
      have hzj_pos : 0 < z j :=
        (Finset.mem_filter.mp (by rw [hij_eq]; simp : j ∈ supp z)).2
      have hz_pt : z = pt2 i j (z i) (z j) := by
        funext k
        unfold pt2
        split_ifs with hki hkj
        · subst hki; rfl
        · subst hkj; rfl
        · have hnot : k ∉ supp z := by rw [hij_eq]; simp [hki, hkj]
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hz.1 k)
      have hs_eq : ∑ k, z k = z i + z j := by
        conv_lhs => rw [hz_pt]
        exact sum_pt2 hij _ _
      have hr_eq : ∑ k, b k * z k = b i * z i + b j * z j := by
        conv_lhs => rw [hz_pt]
        exact dot_pt2 b hij _ _
      have hs_pos : 0 < z i + z j := by linarith
      have hr_pos : 0 < b i * z i + b j * z j := by nlinarith [hb i, hb j]
      have hs_le : z i + z j ≤ 2 := by linarith [hz.2.1]
      have hr_le : b i * z i + b j * z j ≤ 2.1108 := by linarith [hz.2.2]
      -- Helper for any two-entry point `pt2 i j u v` with `0 < u`, `0 < v`, `u + v = 2`,
      -- `b i * u + b j * v ≤ 2.1108` and `b i ≠ b j`:
      have hsum2 : ∀ u : ℝ, 0 < u → u < 2 →
          b i * u + b j * (2 - u) ≤ (2.1108 : ℝ) → b i ≠ b j →
          Φ (pt2 i j u (2 - u)) := by
        intro u hu0 hu2 hbu hbij
        rcases lt_or_gt_of_ne hbij with hlt_b | hgt_b
        · -- `b i < b j`
          have hbi_ok : InPolytope b (pt1 i 2) := by
            refine ⟨fun k => by unfold pt1; split_ifs <;> norm_num,
              by rw [sum_pt1], ?_⟩
            rw [dot_pt1]; nlinarith
          have hR : Φ (pt2 i j 2 0) := by
            have heqR : pt2 i j 2 0 = pt1 i 2 := by
              funext k; unfold pt2 pt1; split_ifs <;> rfl
            rw [heqR]
            exact ih _ (card_supp_pt1_le i 2) hbi_ok
          let uStar := ((2.1108 : ℝ) - 2 * b j) / (b i - b j)
          have hden_neg : b i - b j < 0 := by linarith
          have huStar_le_u : uStar ≤ u := by
            dsimp only [uStar]
            rw [div_le_iff_of_neg hden_neg]
            linarith
          by_cases huStar_pos : uStar ≤ 0
          · have hbj_le : 2 * b j ≤ (2.1108 : ℝ) := by
              dsimp only [uStar] at huStar_pos
              have := mul_nonneg_of_nonpos_of_nonpos huStar_pos hden_neg.le
              rw [div_mul_cancel₀ _ hden_neg.ne] at this
              linarith
            have hbj_ok : InPolytope b (pt1 j 2) :=
              ⟨fun k => by unfold pt1; split_ifs <;> norm_num,
                by rw [sum_pt1], by rw [dot_pt1]; linarith⟩
            have hL : Φ (pt2 i j 0 2) := by
              have heqL : pt2 i j 0 2 = pt1 j 2 := by
                funext k; unfold pt2 pt1; split_ifs with h1 h2
                · exfalso; exact hij (h1.symm.trans h2)
                · rfl
                · rfl
                · rfl
              rw [heqL]; exact ih _ (card_supp_pt1_le j 2) hbj_ok
            have hcomb : pt2 i j u (2 - u) =
                fun k => (1 - u / 2) * pt2 i j 0 2 k + (u / 2) * pt2 i j 2 0 k := by
              funext k; unfold pt2; split_ifs <;> ring
            rw [hcomb]
            exact hconv _ _ (u / 2) (by linarith) (by linarith) hL hR
          · push Not at huStar_pos
            have hstr : straddles b i j := by
              refine ⟨hij_lt, ?_, ?_⟩
              · rw [min_eq_left hlt_b.le]
                have huStar_lt2 : uStar < 2 := lt_of_le_of_lt huStar_le_u hu2
                dsimp only [uStar] at huStar_lt2
                have := (div_lt_iff_of_neg hden_neg).mp huStar_lt2
                linarith
              · rw [max_eq_right hlt_b.le]
                dsimp only [uStar] at huStar_pos
                have := (lt_div_iff_of_neg hden_neg).mp huStar_pos
                linarith
            have hL : Φ (pt2 i j uStar (2 - uStar)) := h2 i j hstr
            let t := (u - uStar) / (2 - uStar)
            have hden2 : 0 < 2 - uStar := by linarith
            have ht0 : 0 ≤ t := div_nonneg (by linarith) hden2.le
            have ht1 : t ≤ 1 := (div_le_one hden2).mpr (by linarith)
            have hcomb : pt2 i j u (2 - u) =
                fun k => (1 - t) * pt2 i j uStar (2 - uStar) k + t * pt2 i j 2 0 k := by
              funext k; unfold pt2; dsimp only [t]
              split_ifs <;> (field_simp [hden2.ne']; ring)
            rw [hcomb]
            exact hconv _ _ t ht0 ht1 hL hR
        · -- `b j < b i`
          have hbj_ok : InPolytope b (pt1 j 2) := by
            refine ⟨fun k => by unfold pt1; split_ifs <;> norm_num,
              by rw [sum_pt1], ?_⟩
            rw [dot_pt1]; nlinarith
          have hL : Φ (pt2 i j 0 2) := by
            have heqL : pt2 i j 0 2 = pt1 j 2 := by
              funext k; unfold pt2 pt1; split_ifs with h1 h2
              · exfalso; exact hij (h1.symm.trans h2)
              · rfl
              · rfl
              · rfl
            rw [heqL]; exact ih _ (card_supp_pt1_le j 2) hbj_ok
          let uStar := ((2.1108 : ℝ) - 2 * b j) / (b i - b j)
          have hden_pos : 0 < b i - b j := by linarith
          have hu_le_uStar : u ≤ uStar := by
            dsimp only [uStar]
            rw [le_div_iff₀ hden_pos]
            linarith
          by_cases huStar_ge2 : 2 ≤ uStar
          · have hbi_le : 2 * b i ≤ (2.1108 : ℝ) := by
              dsimp only [uStar] at huStar_ge2
              have := (le_div_iff₀ hden_pos).mp huStar_ge2
              linarith
            have hbi_ok : InPolytope b (pt1 i 2) :=
              ⟨fun k => by unfold pt1; split_ifs <;> norm_num,
                by rw [sum_pt1], by rw [dot_pt1]; linarith⟩
            have hR : Φ (pt2 i j 2 0) := by
              have heqR : pt2 i j 2 0 = pt1 i 2 := by
                funext k; unfold pt2 pt1; split_ifs <;> rfl
              rw [heqR]; exact ih _ (card_supp_pt1_le i 2) hbi_ok
            have hcomb : pt2 i j u (2 - u) =
                fun k => (1 - u / 2) * pt2 i j 0 2 k + (u / 2) * pt2 i j 2 0 k := by
              funext k; unfold pt2; split_ifs <;> ring
            rw [hcomb]
            exact hconv _ _ (u / 2) (by linarith) (by linarith) hL hR
          · push Not at huStar_ge2
            have huStar_pos : 0 < uStar := lt_of_lt_of_le hu0 hu_le_uStar
            have hstr : straddles b i j := by
              refine ⟨hij_lt, ?_, ?_⟩
              · rw [min_eq_right hgt_b.le]
                dsimp only [uStar] at huStar_pos
                have := (div_pos_iff_of_pos_right hden_pos).mp huStar_pos
                linarith
              · rw [max_eq_left hgt_b.le]
                dsimp only [uStar] at huStar_ge2
                have := (div_lt_iff₀ hden_pos).mp huStar_ge2
                linarith
            have hR : Φ (pt2 i j uStar (2 - uStar)) := h2 i j hstr
            let t := u / uStar
            have ht0 : 0 ≤ t := div_nonneg hu0.le huStar_pos.le
            have ht1 : t ≤ 1 := (div_le_one huStar_pos).mpr hu_le_uStar
            have hcomb : pt2 i j u (2 - u) =
                fun k => (1 - t) * pt2 i j 0 2 k + t * pt2 i j uStar (2 - uStar) k := by
              funext k; unfold pt2; dsimp only [t]
              split_ifs <;> (field_simp [huStar_pos.ne']; ring)
            rw [hcomb]
            exact hconv _ _ t ht0 ht1 hL hR
      -- First handle `b i = b j` directly without radial scaling:
      by_cases hbij : b i = b j
      · let S := z i + z j
        have h1_ok : InPolytope b (pt1 i S) :=
          ⟨fun k => by unfold pt1; split_ifs <;> linarith,
            by rw [sum_pt1]; exact hs_le,
            by rw [dot_pt1]; dsimp only [S]; rw [mul_add, hbij]; nth_rw 1 [← hbij]; exact hr_le⟩
        have h2_ok : InPolytope b (pt1 j S) :=
          ⟨fun k => by unfold pt1; split_ifs <;> linarith,
            by rw [sum_pt1]; exact hs_le,
            by rw [dot_pt1]; dsimp only [S]; rw [mul_add, ← hbij]; nth_rw 2 [hbij]; exact hr_le⟩
        have hΦ1 := ih _ (card_supp_pt1_le i S) h1_ok
        have hΦ2 := ih _ (card_supp_pt1_le j S) h2_ok
        let t := z j / S
        have hcomb : z = fun k => (1 - t) * pt1 i S k + t * pt1 j S k := by
          funext k
          rw [hz_pt]
          unfold pt2 pt1
          dsimp only [t, S]
          split_ifs with h1 h2
          · exfalso; exact hij (h1.symm.trans h2)
          · field_simp [hs_pos.ne']; ring
          · field_simp [hs_pos.ne']; ring
          · ring
        rw [hcomb]
        exact hconv _ _ t (div_nonneg hzj_pos.le hs_pos.le)
          ((div_le_one hs_pos).mpr (by linarith)) hΦ1 hΦ2
      -- Now `b i ≠ b j`: radially scale `z` so one constraint becomes tight!
      let τ := min (2 / (z i + z j)) ((2.1108 : ℝ) / (b i * z i + b j * z j))
      have hτ1 : 1 ≤ τ := le_min ((one_le_div hs_pos).mpr hs_le) ((one_le_div hr_pos).mpr hr_le)
      have hτpos : 0 < τ := by linarith
      refine hradial z τ hτ1 ?_
      let u := τ * z i
      let v := τ * z j
      have hu_pos : 0 < u := mul_pos hτpos hzi_pos
      have hv_pos : 0 < v := mul_pos hτpos hzj_pos
      have hτz : (fun k => τ * z k) = pt2 i j u v := by
        funext k; rw [hz_pt]; unfold pt2; split_ifs <;> ring
      rw [hτz]
      have huv_le : u + v ≤ 2 := by
        calc u + v = τ * (z i + z j) := by dsimp only [u, v]; ring
          _ ≤ (2 / (z i + z j)) * (z i + z j) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hs_pos.le
          _ = 2 := div_mul_cancel₀ 2 hs_pos.ne'
      have hbuv_le : b i * u + b j * v ≤ (2.1108 : ℝ) := by
        calc b i * u + b j * v = τ * (b i * z i + b j * z j) := by dsimp only [u, v]; ring
          _ ≤ ((2.1108 : ℝ) / (b i * z i + b j * z j)) * (b i * z i + b j * z j) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
          _ = 2.1108 := div_mul_cancel₀ _ hr_pos.ne'
      rcases min_cases (2 / (z i + z j)) ((2.1108 : ℝ) / (b i * z i + b j * z j)) with
        ⟨hτ_eq, _⟩ | ⟨hτ_eq, _⟩
      · have huv2 : u + v = 2 := by
          calc u + v = τ * (z i + z j) := by dsimp only [u, v]; ring
            _ = 2 := by dsimp only [τ]; rw [hτ_eq]; exact div_mul_cancel₀ 2 hs_pos.ne'
        have hv_eq : v = 2 - u := by linarith
        rw [hv_eq]
        exact hsum2 u hu_pos (by linarith) (hv_eq ▸ hbuv_le) hbij
      · have hbuv_eq : b i * u + b j * v = (2.1108 : ℝ) := by
          calc b i * u + b j * v = τ * (b i * z i + b j * z j) := by dsimp only [u, v]; ring
            _ = 2.1108 := by dsimp only [τ]; rw [hτ_eq]; exact div_mul_cancel₀ _ hr_pos.ne'
        rcases eq_or_lt_of_le huv_le with huv2 | huv_lt2
        · have hv_eq : v = 2 - u := by linarith
          rw [hv_eq]
          exact hsum2 u hu_pos (by linarith) (hv_eq ▸ hbuv_le) hbij
        · -- `b i * u + b j * v = 2.1108` and `u + v < 2`
          let ci := (2.1108 : ℝ) / b i
          let cj := (2.1108 : ℝ) / b j
          have hbi_pos : 0 < b i := hb i
          have hbj_pos : 0 < b j := hb j
          have hbi_ne : b i ≠ 0 := hbi_pos.ne'
          have hbj_ne : b j ≠ 0 := hbj_pos.ne'
          have hci_pos : 0 < ci := div_pos (by norm_num) hbi_pos
          have hcj_pos : 0 < cj := div_pos (by norm_num) hbj_pos
          let θ₀ := b i * u / (2.1108 : ℝ)
          have hθ₀_pos : 0 < θ₀ := div_pos (mul_pos hbi_pos hu_pos) (by norm_num)
          have h1θ₀ : 1 - θ₀ = b j * v / (2.1108 : ℝ) := by
            dsimp only [θ₀]; field_simp; linarith
          have hθ₀_lt1 : θ₀ < 1 := by
            have : 0 < b j * v / (2.1108 : ℝ) := div_pos (mul_pos hbj_pos hv_pos) (by norm_num)
            linarith
          have hw_θ₀ : pt2 i j u v = pt2 i j (θ₀ * ci) ((1 - θ₀) * cj) := by
            congr 1
            · dsimp only [θ₀, ci]; field_simp [hbi_ne]
            · rw [h1θ₀]; dsimp only [cj]; field_simp [hbj_ne]
          have hS_θ₀ : θ₀ * ci + (1 - θ₀) * cj < 2 := by
            have hu_ci : θ₀ * ci = u := by dsimp only [θ₀, ci]; field_simp [hbi_ne]
            have hv_cj : (1 - θ₀) * cj = v := by
              rw [h1θ₀]; dsimp only [cj]; field_simp [hbj_ne]
            linarith
          rcases lt_or_gt_of_ne hbij with hlt_b | hgt_b
          · -- `b i < b j`, so `cj < ci`
            have hcj_lt_ci : cj < ci :=
              div_lt_div_of_pos_left (by norm_num) (hb i) hlt_b
            have hcj_lt2 : cj < 2 := by nlinarith
            have hj_ok : InPolytope b (pt1 j cj) :=
              ⟨fun k => by unfold pt1; split_ifs <;> positivity,
                by rw [sum_pt1]; exact hcj_lt2.le,
                by rw [dot_pt1]; dsimp only [cj]; rw [mul_div_cancel₀ _ hbj_ne]⟩
            have hL : Φ (pt2 i j 0 cj) := by
              have heqL : pt2 i j 0 cj = pt1 j cj := by
                funext k; unfold pt2 pt1; split_ifs with h1 h2
                · exfalso; exact hij (h1.symm.trans h2)
                · rfl
                · rfl
                · rfl
              rw [heqL]; exact ih _ (card_supp_pt1_le j cj) hj_ok
            by_cases hci_le2 : ci ≤ 2
            · have hi_ok : InPolytope b (pt1 i ci) :=
                ⟨fun k => by unfold pt1; split_ifs <;> positivity,
                  by rw [sum_pt1]; exact hci_le2,
                  by rw [dot_pt1]; dsimp only [ci]; rw [mul_div_cancel₀ _ hbi_ne]⟩
              have hR : Φ (pt2 i j ci 0) := by
                have heqR : pt2 i j ci 0 = pt1 i ci := by
                  funext k; unfold pt2 pt1; split_ifs <;> rfl
                rw [heqR]; exact ih _ (card_supp_pt1_le i ci) hi_ok
              rw [hw_θ₀]
              have hcomb : pt2 i j (θ₀ * ci) ((1 - θ₀) * cj) =
                  fun k => (1 - θ₀) * pt2 i j 0 cj k + θ₀ * pt2 i j ci 0 k := by
                funext k; unfold pt2; split_ifs <;> ring
              rw [hcomb]
              exact hconv _ _ θ₀ hθ₀_pos.le hθ₀_lt1.le hL hR
            · push Not at hci_le2
              let θR := (2 - cj) / (ci - cj)
              have hden_c : 0 < ci - cj := by linarith
              have hθR_pos : 0 < θR := div_pos (by linarith) hden_c
              have hθR_lt1 : θR < 1 := (div_lt_one hden_c).mpr (by linarith)
              have hθ₀_lt_θR : θ₀ < θR := by
                dsimp only [θR]
                rw [lt_div_iff₀ hden_c]
                linarith
              have hsum_θR : θR * ci + (1 - θR) * cj = 2 := by
                dsimp only [θR]; field_simp [hden_c.ne']; ring
              have hdot_θR : b i * (θR * ci) + b j * ((1 - θR) * cj) ≤ (2.1108 : ℝ) := by
                dsimp only [ci, cj]
                have : b i * (θR * ((2.1108 : ℝ) / b i)) +
                    b j * ((1 - θR) * ((2.1108 : ℝ) / b j)) = 2.1108 := by
                  field_simp [hbi_ne, hbj_ne]; ring
                linarith
              have hR : Φ (pt2 i j (θR * ci) ((1 - θR) * cj)) := by
                have hvR : (1 - θR) * cj = 2 - θR * ci := by linarith
                rw [hvR]
                exact hsum2 (θR * ci) (by positivity)
                  (by have : 0 < (1 - θR) * cj := mul_pos (by linarith) (by positivity); linarith)
                  (hvR ▸ hdot_θR) hbij
              let t := θ₀ / θR
              rw [hw_θ₀]
              have hcomb : pt2 i j (θ₀ * ci) ((1 - θ₀) * cj) =
                  fun k => (1 - t) * pt2 i j 0 cj k +
                    t * pt2 i j (θR * ci) ((1 - θR) * cj) k := by
                funext k; unfold pt2; dsimp only [t]
                split_ifs <;> (field_simp [hθR_pos.ne']; ring)
              rw [hcomb]
              exact hconv _ _ t (div_nonneg hθ₀_pos.le hθR_pos.le)
                ((div_le_one hθR_pos).mpr hθ₀_lt_θR.le) hL hR
          · -- `b j < b i`, so `ci < cj`
            have hci_lt_cj : ci < cj :=
              div_lt_div_of_pos_left (by norm_num) (hb j) hgt_b
            have hci_lt2 : ci < 2 := by nlinarith
            have hi_ok : InPolytope b (pt1 i ci) :=
              ⟨fun k => by unfold pt1; split_ifs <;> positivity,
                by rw [sum_pt1]; exact hci_lt2.le,
                by rw [dot_pt1]; dsimp only [ci]; rw [mul_div_cancel₀ _ hbi_ne]⟩
            have hR : Φ (pt2 i j ci 0) := by
              have heqR : pt2 i j ci 0 = pt1 i ci := by
                funext k; unfold pt2 pt1; split_ifs <;> rfl
              rw [heqR]; exact ih _ (card_supp_pt1_le i ci) hi_ok
            by_cases hcj_le2 : cj ≤ 2
            · have hj_ok : InPolytope b (pt1 j cj) :=
                ⟨fun k => by unfold pt1; split_ifs <;> positivity,
                  by rw [sum_pt1]; exact hcj_le2,
                  by rw [dot_pt1]; dsimp only [cj]; rw [mul_div_cancel₀ _ hbj_ne]⟩
              have hL : Φ (pt2 i j 0 cj) := by
                have heqL : pt2 i j 0 cj = pt1 j cj := by
                  funext k; unfold pt2 pt1; split_ifs with h1 h2
                  · exfalso; exact hij (h1.symm.trans h2)
                  · rfl
                  · rfl
                  · rfl
                rw [heqL]; exact ih _ (card_supp_pt1_le j cj) hj_ok
              rw [hw_θ₀]
              have hcomb : pt2 i j (θ₀ * ci) ((1 - θ₀) * cj) =
                  fun k => (1 - θ₀) * pt2 i j 0 cj k + θ₀ * pt2 i j ci 0 k := by
                funext k; unfold pt2; split_ifs <;> ring
              rw [hcomb]
              exact hconv _ _ θ₀ hθ₀_pos.le hθ₀_lt1.le hL hR
            · push Not at hcj_le2
              let θL := (cj - 2) / (cj - ci)
              have hden_c : 0 < cj - ci := by linarith
              have hθL_pos : 0 < θL := div_pos (by linarith) hden_c
              have hθL_lt1 : θL < 1 := (div_lt_one hden_c).mpr (by linarith)
              have hθL_lt_θ₀ : θL < θ₀ := by
                dsimp only [θL]
                rw [div_lt_iff₀ hden_c]
                linarith
              have hsum_θL : θL * ci + (1 - θL) * cj = 2 := by
                dsimp only [θL]; field_simp [hden_c.ne']; ring
              have hdot_θL : b i * (θL * ci) + b j * ((1 - θL) * cj) ≤ (2.1108 : ℝ) := by
                dsimp only [ci, cj]
                have : b i * (θL * ((2.1108 : ℝ) / b i)) +
                    b j * ((1 - θL) * ((2.1108 : ℝ) / b j)) = 2.1108 := by
                  field_simp [hbi_ne, hbj_ne]; ring
                linarith
              have hL : Φ (pt2 i j (θL * ci) ((1 - θL) * cj)) := by
                have hvL : (1 - θL) * cj = 2 - θL * ci := by linarith
                rw [hvL]
                exact hsum2 (θL * ci) (by positivity)
                  (by have : 0 < (1 - θL) * cj := mul_pos (by linarith) (by positivity); linarith)
                  (hvL ▸ hdot_θL) hbij
              let t := (θ₀ - θL) / (1 - θL)
              have h1θL : 0 < 1 - θL := by linarith
              rw [hw_θ₀]
              have hcomb : pt2 i j (θ₀ * ci) ((1 - θ₀) * cj) =
                  fun k => (1 - t) * pt2 i j (θL * ci) ((1 - θL) * cj) k +
                    t * pt2 i j ci 0 k := by
                funext k; unfold pt2; dsimp only [t]
                split_ifs <;> (field_simp [h1θL.ne']; ring)
              rw [hcomb]
              exact hconv _ _ t (div_nonneg (by linarith) h1θL.le)
                ((div_le_one h1θL).mpr (by linarith)) hL hR
    · -- Support size `≥ 3`
      have hcard3 : 3 ≤ (supp z).card := by omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard3
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hT_card
      have hi_s : i ∈ supp z := hT_sub (by simp)
      have hj_s : j ∈ supp z := hT_sub (by simp)
      have hk_s : k ∈ supp z := hT_sub (by simp)
      let δ : Fin 7 → ℝ :=
        if b i = b j then
          fun m => if m = i then 1 else if m = j then -1 else 0
        else
          fun m => if m = i then b j - b k else if m = j then b k - b i
            else if m = k then b i - b j else 0
      have hδ_supp : ∀ m, m ∉ supp z → δ m = 0 := by
        intro m hm
        have hmi : m ≠ i := fun h => hm (h ▸ hi_s)
        have hmj : m ≠ j := fun h => hm (h ▸ hj_s)
        have hmk : m ≠ k := fun h => hm (h ▸ hk_s)
        dsimp only [δ]
        by_cases hbij : b i = b j
        · simp [hbij, hmi, hmj]
        · simp [hbij, hmi, hmj, hmk]
      have hδ_decomp : ∀ m, δ m =
          (if b i = b j then 1 else b j - b k) * pt1 i 1 m +
          (if b i = b j then -1 else b k - b i) * pt1 j 1 m +
          (if b i = b j then 0 else b i - b j) * pt1 k 1 m := by
        intro m
        dsimp only [δ, pt1]
        by_cases hbij : b i = b j
        · simp only [if_pos hbij]
          by_cases hmi : m = i
          · subst hmi; simp [hij]
          · by_cases hmj : m = j
            · subst hmj; simp [hmi]
            · simp [hmi, hmj]
        · simp only [if_neg hbij]
          by_cases hmi : m = i
          · subst hmi; simp [hij, hik]
          · by_cases hmj : m = j
            · subst hmj; simp [hmi, hjk]
            · by_cases hmk : m = k
              · subst hmk; simp [hmi, hmj]
              · simp [hmi, hmj, hmk]
      have hδ_sum : ∑ m, δ m = 0 := by
        simp_rw [hδ_decomp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pt1]
        split_ifs <;> ring
      have hδ_dot : ∑ m, b m * δ m = 0 := by
        have hmul (m : Fin 7) : b m * δ m =
            (if b i = b j then 1 else b j - b k) * (b m * pt1 i 1 m) +
            (if b i = b j then -1 else b k - b i) * (b m * pt1 j 1 m) +
            (if b i = b j then 0 else b i - b j) * (b m * pt1 k 1 m) := by
          rw [hδ_decomp m]; ring
        simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, dot_pt1]
        split_ifs with hbij
        · simp [hbij]
        · ring
      have hδ_ne : ∃ m, δ m ≠ 0 := by
        by_cases hbij : b i = b j
        · refine ⟨i, ?_⟩; dsimp only [δ]; simp [hbij]
        · refine ⟨k, ?_⟩; dsimp only [δ]; simp [hbij, Ne.symm hik, Ne.symm hjk, sub_ne_zero.mpr hbij]
      have hδ_neg : ∃ m, δ m < 0 := by
        by_contra hall_nn; push Not at hall_nn
        obtain ⟨m₀, hm₀⟩ := hδ_ne
        have hpos₀ : 0 < δ m₀ := (hall_nn m₀).lt_of_ne' hm₀
        have : 0 < ∑ m, δ m :=
          Finset.sum_pos' (fun m _ => hall_nn m) ⟨m₀, Finset.mem_univ m₀, hpos₀⟩
        linarith
      have hδ_pos : ∃ m, -δ m < 0 := by
        by_contra hall_np; push Not at hall_np
        obtain ⟨m₀, hm₀⟩ := hδ_neg
        have : 0 < ∑ m, (-δ m) :=
          Finset.sum_pos' (fun m _ => hall_np m) ⟨m₀, Finset.mem_univ m₀, by linarith⟩
        simp only [Finset.sum_neg_distrib] at this
        linarith
      obtain ⟨t₁, ht₁, hpoly₁, hcard₁⟩ := ray_endpoint hz hδ_supp hδ_sum hδ_dot hδ_neg
      obtain ⟨t₂, ht₂, hpoly₂, hcard₂⟩ := ray_endpoint (δ := fun m => -δ m) hz
        (fun m hm => by simp [hδ_supp m hm])
        (by simp [Finset.sum_neg_distrib, hδ_sum])
        (by simp_rw [mul_neg]; simp [Finset.sum_neg_distrib, hδ_dot])
        hδ_pos
      rw [heq] at hcard₁ hcard₂
      have hΦ₁ : Φ (fun m => z m + t₁ * δ m) := ih _ (Nat.lt_succ_iff.mp hcard₁) hpoly₁
      have hΦ₂ : Φ (fun m => z m + t₂ * (-δ m)) := ih _ (Nat.lt_succ_iff.mp hcard₂) hpoly₂
      let lam := t₁ / (t₁ + t₂)
      have hden_t : 0 < t₁ + t₂ := by linarith
      have hcomb : z = fun m =>
          (1 - lam) * (z m + t₁ * δ m) + lam * (z m + t₂ * (-δ m)) := by
        funext m; dsimp only [lam]; field_simp [hden_t.ne']; ring
      rw [hcomb]
      exact hconv _ _ lam (div_nonneg ht₁.le hden_t.le)
        ((div_le_one hden_t).mpr (by linarith)) hΦ₁ hΦ₂

end

/-! ### 4. Pure kernel 19-vertex rational verification (`checks/variance.py`) -/

section ComputableVertices

def bFixedQ : Fin 7 → ℚ
  | 0 => 88/100
  | 1 => 146/100
  | 2 => 17152/10000
  | 3 => 1547/1000
  | 4 => 12918/10000
  | 5 => 9046/10000
  | 6 => 6492/10000

def bRelaxedQ : Fin 7 → ℚ
  | 0 => 88/100
  | 1 => 146/100
  | 2 => 146/100
  | 3 => 146/100
  | 4 => 12918/10000
  | 5 => 9046/10000
  | 6 => 6492/10000

def bFixed : Fin 7 → ℝ := fun i => (bFixedQ i : ℝ)
def bRelaxed : Fin 7 → ℝ := fun i => (bRelaxedQ i : ℝ)

def tailSumQ (z : Fin 7 → ℚ) (j : Fin 8) : ℚ :=
  ((List.finRange 7).map fun k => if j.val ≤ k.val then z k else 0).sum

def aDataQ (z : Fin 7 → ℚ) : ℚ :=
  (((List.finRange 7).map fun k => ((k.val + 1 : ℕ) : ℚ) * z k).sum) / 8

def v0DataQ (z : Fin 7 → ℚ) : ℚ :=
  ((List.finRange 8).map fun j => (tailSumQ z j - aDataQ z) ^ 2).sum

def zScaleQ (y : Fin 7 → ℚ) (t : ℚ) : Fin 7 → ℚ :=
  fun k => if k = 6 then t * y 6 else y k

def minQ (x y : ℚ) : ℚ := if x ≤ y then x else y
def maxQ (x y : ℚ) : ℚ := if x ≤ y then y else x

def singletonVertexQ (b : Fin 7 → ℚ) (i : Fin 7) : Fin 7 → ℚ :=
  fun u => if u = i then minQ 2 ((21108 / 10000) / b i) else 0

def pairVertexQ (b : Fin 7 → ℚ) (i j : Fin 7) : Fin 7 → ℚ :=
  let u := ((21108 / 10000) - 2 * b j) / (b i - b j)
  fun k => if k = i then u else if k = j then 2 - u else 0

def straddlesQ (b : Fin 7 → ℚ) (i j : Fin 7) : Bool :=
  decide (i.val < j.val) && decide (minQ (b i) (b j) < 10554 / 10000) &&
    decide (10554 / 10000 < maxQ (b i) (b j))

/-- The exact nonzero vertex list generated by `vertices(row)` in `checks/variance.py`. -/
def allVerticesQ (b : Fin 7 → ℚ) : List (Fin 7 → ℚ) :=
  (List.finRange 7).map (singletonVertexQ b) ++
  ((List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter fun j => straddlesQ b i j).map (pairVertexQ b i))

def checkFixedVertexQ (y : Fin 7 → ℚ) : Bool :=
  let z := zScaleQ y 2
  let a := aDataQ z
  let V := v0DataQ z
  let x := 4 + a + z 6 - z 2 / 2 - (20711 / 100000) * z 3
  decide ((1202 / 1000) ^ 2 * V ≤ (2 + a) ^ 2) &&
    decide (0 ≤ x) &&
    decide ((222 / 100) ^ 2 * V ≤ x ^ 2)

def checkRelaxedVertexQ (y : Fin 7 → ℚ) : Bool :=
  let z1 := zScaleQ y 1
  let V1 := v0DataQ z1
  let z2 := zScaleQ y 2
  let a2 := aDataQ z2
  let V2 := v0DataQ z2
  decide (V1 ≤ 6) &&
    decide (V2 ≤ 6 * (1 + (1 / 2) * a2))

/-- Exact count `(a1, a2) = (19, 19)` of nonzero vertices for `fixed` and `relaxed`. -/
theorem fixed_vertices_count : (allVerticesQ bFixedQ).length = 19 := by decide +kernel
theorem relaxed_vertices_count : (allVerticesQ bRelaxedQ).length = 19 := by decide +kernel

/-- Pure kernel verification of all 19 nonzero vertices of `bFixed` (ZERO `native_decide`). -/
theorem fixed_vertices_check :
    (allVerticesQ bFixedQ).all checkFixedVertexQ = true := by decide +kernel

/-- Pure kernel verification of all 19 nonzero vertices of `bRelaxed` at `t₀ = 1, 2`
(ZERO `native_decide`). -/
theorem relaxed_vertices_check :
    (allVerticesQ bRelaxedQ).all checkRelaxedVertexQ = true := by decide +kernel

end ComputableVertices

noncomputable section
open Qutrit Matrix Set
open scoped BigOperators

private theorem minQ_eq_min (x y : ℚ) : minQ x y = min x y := by
  unfold minQ; simp [min_def]

private theorem maxQ_eq_max (x y : ℚ) : maxQ x y = max x y := by
  unfold maxQ; by_cases h : x ≤ y
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

private theorem cast_zScaleQ (y : Fin 7 → ℚ) (t : ℚ) :
    (fun k => ((zScaleQ y t k : ℚ) : ℝ)) = zScale (fun k => (y k : ℝ)) (t : ℝ) := by
  funext k; unfold zScaleQ zScale; split_ifs <;> push_cast <;> rfl

private theorem cast_aDataQ (z : Fin 7 → ℚ) :
    (aDataQ z : ℝ) = aData (fun k => (z k : ℝ)) := by
  unfold aDataQ aData
  rw [← Fin.sum_univ_def]
  push_cast
  rfl

private theorem cast_tailSumQ (z : Fin 7 → ℚ) (j : Fin 8) :
    (tailSumQ z j : ℝ) = tailSum (fun k => (z k : ℝ)) j := by
  unfold tailSumQ tailSum
  rw [← Fin.sum_univ_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem cast_v0DataQ (z : Fin 7 → ℚ) :
    (v0DataQ z : ℝ) = v0Data (fun k => (z k : ℝ)) := by
  unfold v0DataQ v0Data
  rw [← Fin.sum_univ_def]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cast_tailSumQ, cast_aDataQ]

private theorem cast_singletonVertexQ (bQ : Fin 7 → ℚ) (i : Fin 7) :
    (fun k => ((singletonVertexQ bQ i k : ℚ) : ℝ)) =
      singletonVertex (fun u => (bQ u : ℝ)) i := by
  funext k
  unfold singletonVertexQ singletonVertex pt1
  rw [minQ_eq_min]
  split_ifs
  · rw [Rat.cast_min]; push_cast; norm_num
  · simp

private theorem cast_pairVertexQ (bQ : Fin 7 → ℚ) (i j : Fin 7) :
    (fun k => ((pairVertexQ bQ i j k : ℚ) : ℝ)) =
      pairVertex (fun u => (bQ u : ℝ)) i j := by
  funext k
  unfold pairVertexQ pairVertex pt2
  split_ifs <;> (push_cast; norm_num)

private theorem straddles_to_Q (bQ : Fin 7 → ℚ) {i j : Fin 7}
    (h : straddles (fun u => (bQ u : ℝ)) i j) : straddlesQ bQ i j = true := by
  obtain ⟨hij, hmin, hmax⟩ := h
  have h10554 : (1.0554 : ℝ) = ((10554 / 10000 : ℚ) : ℝ) := by norm_num
  rw [h10554, ← Rat.cast_min, Rat.cast_lt] at hmin
  rw [h10554, ← Rat.cast_max, Rat.cast_lt] at hmax
  simp [straddlesQ, minQ_eq_min, maxQ_eq_max, Fin.lt_def.mp hij, hmin, hmax]

private theorem singleton_mem_allVerticesQ (bQ : Fin 7 → ℚ) (i : Fin 7) :
    singletonVertexQ bQ i ∈ allVerticesQ bQ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem pair_mem_allVerticesQ (bQ : Fin 7 → ℚ) {i j : Fin 7}
    (h : straddlesQ bQ i j = true) : pairVertexQ bQ i j ∈ allVerticesQ bQ := by
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_finRange j, h⟩

private theorem checkFixedVertexQ_sound {yQ : Fin 7 → ℚ}
    (hok : checkFixedVertexQ yQ = true)
    (hy0 : ∀ k, 0 ≤ (yQ k : ℝ)) :
    let y : Fin 7 → ℝ := fun k => (yQ k : ℝ)
    let z := zScale y 2
    (1.202 : ℝ) * Real.sqrt (v0Data z) ≤ 2 + aData z ∧
    (2.220 : ℝ) * Real.sqrt (v0Data z) ≤
      4 + aData z + 2 * y 6 - y 2 / 2 - (0.20711 : ℝ) * y 3 := by
  simp only [checkFixedVertexQ, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, hx0⟩, h2⟩ := hok
  have h1R : (((1202 / 1000 : ℚ) ^ 2 * v0DataQ (zScaleQ yQ 2) : ℚ) : ℝ) ≤
      (((2 + aDataQ (zScaleQ yQ 2)) ^ 2 : ℚ) : ℝ) := by exact_mod_cast h1
  have hx0R : (0 : ℝ) ≤
      ((4 + aDataQ (zScaleQ yQ 2) + zScaleQ yQ 2 6 - zScaleQ yQ 2 2 / 2 -
        (20711 / 100000) * zScaleQ yQ 2 3 : ℚ) : ℝ) := by exact_mod_cast hx0
  have h2R : (((222 / 100 : ℚ) ^ 2 * v0DataQ (zScaleQ yQ 2) : ℚ) : ℝ) ≤
      (((4 + aDataQ (zScaleQ yQ 2) + zScaleQ yQ 2 6 - zScaleQ yQ 2 2 / 2 -
        (20711 / 100000) * zScaleQ yQ 2 3) ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1R hx0R h2R
  rw [cast_v0DataQ, cast_aDataQ, cast_zScaleQ] at h1R h2R
  rw [cast_aDataQ, cast_zScaleQ] at hx0R
  norm_num at h1R h2R hx0R
  dsimp only
  have hz6 : ((zScaleQ yQ 2 6 : ℚ) : ℝ) = 2 * (yQ 6 : ℝ) := by simp [zScaleQ]
  have hz2 : ((zScaleQ yQ 2 2 : ℚ) : ℝ) = (yQ 2 : ℝ) := by simp [zScaleQ]
  have hz3 : ((zScaleQ yQ 2 3 : ℚ) : ℝ) = (yQ 3 : ℝ) := by simp [zScaleQ]
  rw [hz6, hz2, hz3] at hx0R h2R
  have hv0_nn : 0 ≤ v0Data (zScale (fun k => (yQ k : ℝ)) 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha_nn : 0 ≤ aData (zScale (fun k => (yQ k : ℝ)) 2) := by
    unfold aData
    apply div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (by unfold zScale; split_ifs <;> linarith [hy0 k, hy0 6])) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.202), ← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.220), ← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by linarith [hx0R])]
    linarith

private theorem checkRelaxedVertexQ_sound {yQ : Fin 7 → ℚ}
    (hok : checkRelaxedVertexQ yQ = true) :
    let y : Fin 7 → ℝ := fun k => (yQ k : ℝ)
    v0Data (zScale y 1) ≤ 6 ∧
    v0Data (zScale y 2) ≤ 6 * (1 + (1 / 2 : ℝ) * aData (zScale y 2)) := by
  simp only [checkRelaxedVertexQ, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have h1R : (v0DataQ (zScaleQ yQ 1) : ℝ) ≤ (6 : ℝ) := by exact_mod_cast h1
  have h2R : (v0DataQ (zScaleQ yQ 2) : ℝ) ≤
      ((6 * (1 + (1 / 2 : ℚ) * aDataQ (zScaleQ yQ 2)) : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1R h2R
  rw [cast_v0DataQ, cast_zScaleQ] at h1R
  rw [cast_v0DataQ, cast_aDataQ, cast_zScaleQ] at h2R
  norm_num at h1R h2R
  exact ⟨h1R, h2R⟩

/-! ### 5. Full continuous polytope inequalities (`eq:variance` polytope half) -/

private theorem bFixed_pos (i : Fin 7) : 0 < bFixed i := by
  fin_cases i <;> norm_num [bFixed, bFixedQ]

private theorem bRelaxed_pos (i : Fin 7) : 0 < bRelaxed i := by
  fin_cases i <;> norm_num [bRelaxed, bRelaxedQ]

/-- Polytope inequality for `bFixed = b(1/2)`: every `y ∈ InPolytope bFixed` satisfies both
`√v₀` comparisons of `main.tex:1780`. -/
theorem polytope_fixed_bounds {y : Fin 7 → ℝ} (hy : InPolytope bFixed y) :
    let z := zScale y 2
    (1.202 : ℝ) * Real.sqrt (v0Data z) ≤ 2 + aData z ∧
    (2.220 : ℝ) * Real.sqrt (v0Data z) ≤
      4 + aData z + 2 * y 6 - y 2 / 2 - (0.20711 : ℝ) * y 3 := by
  refine polytope_extreme_induction bFixed_pos
    (Φ := fun y =>
      (1.202 : ℝ) * Real.sqrt (v0Data (zScale y 2)) ≤ 2 + aData (zScale y 2) ∧
      (2.220 : ℝ) * Real.sqrt (v0Data (zScale y 2)) ≤
        4 + aData (zScale y 2) + 2 * y 6 - y 2 / 2 - (0.20711 : ℝ) * y 3)
    ?_ ?_ ?_ ?_ hy
  · intro u w t ht0 ht1 ⟨hu1, hu2⟩ ⟨hw1, hw2⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcv := sqrt_v0Data_convex u w 2 t ht0 ht1
    have ha_aff : aData (zScale (fun k => (1 - t) * u k + t * w k) 2) =
        (1 - t) * aData (zScale u 2) + t * aData (zScale w 2) := by
      rw [zScale_linear_y, aData_linear]
    constructor
    · calc (1.202 : ℝ) * Real.sqrt (v0Data (zScale (fun k => (1 - t) * u k + t * w k) 2))
          ≤ (1.202 : ℝ) * ((1 - t) * Real.sqrt (v0Data (zScale u 2)) +
              t * Real.sqrt (v0Data (zScale w 2))) :=
            mul_le_mul_of_nonneg_left hcv (by norm_num)
        _ ≤ (1 - t) * (2 + aData (zScale u 2)) + t * (2 + aData (zScale w 2)) := by
            nlinarith
        _ = 2 + aData (zScale (fun k => (1 - t) * u k + t * w k) 2) := by
            rw [ha_aff]; ring
    · calc (2.220 : ℝ) * Real.sqrt (v0Data (zScale (fun k => (1 - t) * u k + t * w k) 2))
          ≤ (2.220 : ℝ) * ((1 - t) * Real.sqrt (v0Data (zScale u 2)) +
              t * Real.sqrt (v0Data (zScale w 2))) :=
            mul_le_mul_of_nonneg_left hcv (by norm_num)
        _ ≤ (1 - t) * (4 + aData (zScale u 2) + 2 * u 6 - u 2 / 2 - (0.20711 : ℝ) * u 3) +
              t * (4 + aData (zScale w 2) + 2 * w 6 - w 2 / 2 - (0.20711 : ℝ) * w 3) := by
            nlinarith
        _ = 4 + aData (zScale (fun k => (1 - t) * u k + t * w k) 2) +
              2 * ((1 - t) * u 6 + t * w 6) - ((1 - t) * u 2 + t * w 2) / 2 -
              (0.20711 : ℝ) * ((1 - t) * u 3 + t * w 3) := by
            rw [ha_aff]; ring
  · have hz0 : zScale (0 : Fin 7 → ℝ) 2 = 0 := by
      funext k; simp [zScale]
    have ha0 : aData 0 = 0 := by simp [aData]
    have hv0 : v0Data 0 = 0 := by simp [v0Data, tailSum, ha0]
    simp [hz0, ha0, hv0]
  · intro i
    have hmem := singleton_mem_allVerticesQ bFixedQ i
    have hok := List.all_eq_true.mp fixed_vertices_check _ hmem
    have hy0 : ∀ k, 0 ≤ (singletonVertexQ bFixedQ i k : ℝ) := by
      intro k
      rw [congrFun (cast_singletonVertexQ bFixedQ i) k]
      unfold singletonVertex pt1
      split_ifs
      · exact le_min (by norm_num) (div_nonneg (by norm_num) (bFixed_pos i).le)
      · norm_num
    have hres := checkFixedVertexQ_sound hok hy0
    dsimp only at hres
    have hc := cast_singletonVertexQ bFixedQ i
    rw [hc, congrFun hc 6, congrFun hc 2, congrFun hc 3] at hres
    exact hres
  · intro i j hstr
    have hstrQ := straddles_to_Q bFixedQ hstr
    have hmem := pair_mem_allVerticesQ bFixedQ hstrQ
    have hok := List.all_eq_true.mp fixed_vertices_check _ hmem
    have hy0 : ∀ k, 0 ≤ (pairVertexQ bFixedQ i j k : ℝ) := by
      intro k
      rw [congrFun (cast_pairVertexQ bFixedQ i j) k]
      unfold pairVertex pt2
      obtain ⟨_, hmin, hmax⟩ := hstr
      have hu_bounds : 0 ≤ ((2.1108 : ℝ) - 2 * bFixed j) / (bFixed i - bFixed j) ∧
          ((2.1108 : ℝ) - 2 * bFixed j) / (bFixed i - bFixed j) ≤ 2 := by
        rcases lt_or_ge (bFixed i) (bFixed j) with hlt | hge
        · rw [min_eq_left hlt.le] at hmin
          rw [max_eq_right hlt.le] at hmax
          have hden : bFixed i - bFixed j < 0 := by linarith
          exact ⟨div_nonneg_of_nonpos (by linarith) hden.le,
            (div_le_iff_of_neg hden).mpr (by linarith)⟩
        · have hgt : bFixed j < bFixed i := by
            apply lt_of_le_of_ne hge
            intro heq; rw [heq, min_self] at hmin; rw [heq, max_self] at hmax; linarith
          rw [min_eq_right hgt.le] at hmin
          rw [max_eq_left hgt.le] at hmax
          have hden : 0 < bFixed i - bFixed j := by linarith
          exact ⟨div_nonneg (by linarith) hden.le,
            (div_le_iff₀ hden).mpr (by linarith)⟩
      dsimp only
      change 0 ≤ if k = i then (2.1108 - 2 * bFixed j) / (bFixed i - bFixed j)
        else if k = j then 2 - (2.1108 - 2 * bFixed j) / (bFixed i - bFixed j) else 0
      split_ifs <;> linarith
    have hres := checkFixedVertexQ_sound hok hy0
    dsimp only at hres
    have hc := cast_pairVertexQ bFixedQ i j
    rw [hc, congrFun hc 6, congrFun hc 2, congrFun hc 3] at hres
    exact hres

/-- Polytope + `t₀ ∈ [1, 2]` concavity inequality for `bRelaxed`:
every `y ∈ InPolytope bRelaxed` and `t₀ ∈ [1, 2]` satisfies
`v0Data (zScale y t₀) ≤ 6 * (1 + (1 - 1 / t₀) * aData (zScale y t₀))`. -/
theorem polytope_relaxed_concavity {y : Fin 7 → ℝ} (hy : InPolytope bRelaxed y)
    {t₀ : ℝ} (ht1 : 1 ≤ t₀) (ht2 : t₀ ≤ 2) :
    v0Data (zScale y t₀) ≤ 6 * (1 + (1 - 1 / t₀) * aData (zScale y t₀)) := by
  -- First prove the endpoints `t₀ = 1` and `t₀ = 2` on `InPolytope bRelaxed` by extreme-point induction:
  have hend : v0Data (zScale y 1) ≤ 6 ∧
      v0Data (zScale y 2) ≤ 6 * (1 + (1 / 2 : ℝ) * aData (zScale y 2)) := by
    refine polytope_extreme_induction bRelaxed_pos
      (Φ := fun y =>
        v0Data (zScale y 1) ≤ 6 ∧
        v0Data (zScale y 2) ≤ 6 * (1 + (1 / 2 : ℝ) * aData (zScale y 2)))
      ?_ ?_ ?_ ?_ hy
    · intro u w t ht0 ht1 ⟨hu1, hu2⟩ ⟨hw1, hw2⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      refine ⟨?_, ?_⟩
      · calc v0Data (zScale (fun k => (1 - t) * u k + t * w k) 1)
            ≤ (1 - t) * v0Data (zScale u 1) + t * v0Data (zScale w 1) :=
              v0Data_convex u w 1 t ht0 ht1
          _ ≤ (1 - t) * 6 + t * 6 := by nlinarith
          _ = 6 := by ring
      · have ha_aff : aData (zScale (fun k => (1 - t) * u k + t * w k) 2) =
            (1 - t) * aData (zScale u 2) + t * aData (zScale w 2) := by
          rw [zScale_linear_y, aData_linear]
        calc v0Data (zScale (fun k => (1 - t) * u k + t * w k) 2)
            ≤ (1 - t) * v0Data (zScale u 2) + t * v0Data (zScale w 2) :=
              v0Data_convex u w 2 t ht0 ht1
          _ ≤ (1 - t) * (6 * (1 + (1 / 2 : ℝ) * aData (zScale u 2))) +
                t * (6 * (1 + (1 / 2 : ℝ) * aData (zScale w 2))) := by nlinarith
          _ = 6 * (1 + (1 / 2 : ℝ) *
                aData (zScale (fun k => (1 - t) * u k + t * w k) 2)) := by
              rw [ha_aff]; ring
    · have hz1 : zScale (0 : Fin 7 → ℝ) 1 = 0 := by funext k; simp [zScale]
      have hz2 : zScale (0 : Fin 7 → ℝ) 2 = 0 := by funext k; simp [zScale]
      have ha0 : aData 0 = 0 := by simp [aData]
      have hv0 : v0Data 0 = 0 := by simp [v0Data, tailSum, ha0]
      simp [hz1, hz2, ha0, hv0]
    · intro i
      have hok := List.all_eq_true.mp relaxed_vertices_check _
        (singleton_mem_allVerticesQ bRelaxedQ i)
      have hres := checkRelaxedVertexQ_sound hok
      dsimp only at hres
      rwa [cast_singletonVertexQ] at hres
    · intro i j hstr
      have hok := List.all_eq_true.mp relaxed_vertices_check _
        (pair_mem_allVerticesQ bRelaxedQ (straddles_to_Q bRelaxedQ hstr))
      have hres := checkRelaxedVertexQ_sound hok
      dsimp only at hres
      rwa [cast_pairVertexQ] at hres
  -- Now interpolate in `t₀ ∈ [1, 2]` with `λ = t₀ - 1 ∈ [0, 1]`, `1 - λ = 2 - t₀ ∈ [0, 1]`:
  obtain ⟨hend1, hend2⟩ := hend
  let lam := t₀ - 1
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam1 : 0 ≤ 1 - lam := by dsimp only [lam]; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hz_interp : zScale y t₀ = fun k => (1 - lam) * zScale y 1 k + lam * zScale y 2 k := by
    funext k; unfold zScale; dsimp only [lam]; split_ifs <;> ring
  -- Convexity of `v0Data` along the segment `[zScale y 1, zScale y 2]`:
  have hv0_le : v0Data (zScale y t₀) ≤
      (1 - lam) * v0Data (zScale y 1) + lam * v0Data (zScale y 2) := by
    let d1 : Fin 8 → ℝ := fun j => tailSum (zScale y 1) j - aData (zScale y 1)
    let d2 : Fin 8 → ℝ := fun j => tailSum (zScale y 2) j - aData (zScale y 2)
    have hdev (j : Fin 8) :
        tailSum (zScale y t₀) j - aData (zScale y t₀) =
        (1 - lam) * d1 j + lam * d2 j := by
      rw [hz_interp, tailSum_linear, aData_linear]
      dsimp only [d1, d2]
      ring
    unfold v0Data
    simp_rw [hdev]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have : 0 ≤ lam * (1 - lam) * (d1 j - d2 j) ^ 2 :=
      mul_nonneg (mul_nonneg hlam0 hlam1) (sq_nonneg _)
    linarith
  -- Concavity of `(1 - 1 / t₀) * aData (zScale y t₀)` in `t₀ ∈ [1, 2]`:
  let aStar : ℝ := (∑ k ∈ Finset.univ.erase (6 : Fin 7), ((k.val + 1 : ℕ) : ℝ) * y k) / 8
  have haStar_nn : 0 ≤ aStar :=
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hy.1 k)) (by norm_num)
  have ha_split (s : ℝ) : aData (zScale y s) = aStar + 7 * s * y 6 / 8 := by
    unfold aData aStar
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (6 : Fin 7))]
    have h6 : (((6 : Fin 7).val + 1 : ℕ) : ℝ) * zScale y s 6 = 7 * s * y 6 := by
      simp [zScale]; ring
    have her : ∑ x ∈ Finset.univ.erase (6 : Fin 7), ((x.val + 1 : ℕ) : ℝ) * zScale y s x =
        ∑ x ∈ Finset.univ.erase (6 : Fin 7), ((x.val + 1 : ℕ) : ℝ) * y x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk6 : k ≠ 6 := (Finset.mem_erase.mp hk).1
      simp [zScale, hk6]
    rw [h6, her]; ring
  have hconc_a :
      (1 - lam) * (0 : ℝ) + lam * ((1 / 2 : ℝ) * aData (zScale y 2)) ≤
      (1 - 1 / t₀) * aData (zScale y t₀) := by
    rw [ha_split 2, ha_split t₀]
    dsimp only [lam]
    suffices hdiff : 0 ≤ (1 - 1 / t₀) * (aStar + 7 * t₀ * y 6 / 8) -
        (t₀ - 1) * ((1 / 2 : ℝ) * (aStar + 7 * 2 * y 6 / 8)) by linarith
    have hid : (1 - 1 / t₀) * (aStar + 7 * t₀ * y 6 / 8) -
        (t₀ - 1) * ((1 / 2 : ℝ) * (aStar + 7 * 2 * y 6 / 8)) =
        aStar * (t₀ - 1) * (2 - t₀) / (2 * t₀) := by
      field_simp [ht₀_pos.ne']
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (mul_nonneg haStar_nn (by linarith)) (by linarith))
      (by positivity)
  nlinarith

/-! ### 6. Connecting `Feasible x` (`x 7 = 1, x 8 = d^2, 0 < d ≤ 1/2`) to `eq:variance` -/

private theorem sum_fin7 {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

private theorem tailSum_eq (z : Fin 7 → ℝ) :
    tailSum z 0 = z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ∧
    tailSum z 1 = z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ∧
    tailSum z 2 = z 2 + z 3 + z 4 + z 5 + z 6 ∧
    tailSum z 3 = z 3 + z 4 + z 5 + z 6 ∧
    tailSum z 4 = z 4 + z 5 + z 6 ∧
    tailSum z 5 = z 5 + z 6 ∧
    tailSum z 6 = z 6 ∧
    tailSum z 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold tailSum; rw [sum_fin7]; simp; try ring)

private theorem z_representation {x : Spec} {d : ℝ} (hd : d ≠ 0) (hx7 : x 7 = 1) :
    let z : Fin 7 → ℝ := fun k => (x k.castSucc.castSucc - x k.succ.castSucc) / d
    (∀ j : Fin 8, x j.castSucc = 1 + d * tailSum z j) ∧
    mean8 x = 1 + d * aData z ∧
    var8 x = d ^ 2 * v0Data z := by
  intro z
  have hts := tailSum_eq z
  have hz0 : d * z 0 = x 0 - x 1 := by change d * ((x 0 - x 1) / d) = x 0 - x 1; field_simp [hd]
  have hz1 : d * z 1 = x 1 - x 2 := by change d * ((x 1 - x 2) / d) = x 1 - x 2; field_simp [hd]
  have hz2 : d * z 2 = x 2 - x 3 := by change d * ((x 2 - x 3) / d) = x 2 - x 3; field_simp [hd]
  have hz3 : d * z 3 = x 3 - x 4 := by change d * ((x 3 - x 4) / d) = x 3 - x 4; field_simp [hd]
  have hz4 : d * z 4 = x 4 - x 5 := by change d * ((x 4 - x 5) / d) = x 4 - x 5; field_simp [hd]
  have hz5 : d * z 5 = x 5 - x 6 := by change d * ((x 5 - x 6) / d) = x 5 - x 6; field_simp [hd]
  have hz6 : d * z 6 = x 6 - x 7 := by change d * ((x 6 - x 7) / d) = x 6 - x 7; field_simp [hd]
  have hxj : ∀ j : Fin 8, x j.castSucc = 1 + d * tailSum z j := by
    intro j
    fin_cases j
    · change x 0 = 1 + d * tailSum z 0; rw [hts.1]; linarith
    · change x 1 = 1 + d * tailSum z 1; rw [hts.2.1]; linarith
    · change x 2 = 1 + d * tailSum z 2; rw [hts.2.2.1]; linarith
    · change x 3 = 1 + d * tailSum z 3; rw [hts.2.2.2.1]; linarith
    · change x 4 = 1 + d * tailSum z 4; rw [hts.2.2.2.2.1]; linarith
    · change x 5 = 1 + d * tailSum z 5; rw [hts.2.2.2.2.2.1]; linarith
    · change x 6 = 1 + d * tailSum z 6; rw [hts.2.2.2.2.2.2.1]; linarith
    · change x 7 = 1 + d * tailSum z 7; rw [hts.2.2.2.2.2.2.2]; linarith
  have hm : mean8 x = 1 + d * aData z := by
    unfold mean8 aData
    simp_rw [hxj]
    simp only [tailSum, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    norm_num
    ring
  have hv : var8 x = d ^ 2 * v0Data z := by
    unfold var8 v0Data
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxj j]
    ring
  exact ⟨hxj, hm, hv⟩

/-- Evaluating `M_7 = H x 5 6` at `(1, d, 0)` and `M_6 = H x 6 5` at `(1, 0.88 d, 0.58 d)`
places `y` (`y_k = z_k` for `k < 6`, `y_6 = (1 - d) z_6`) inside the `b(d)` polytope;
at `d = 1/2` this is `InPolytope bFixed`, and for all `0 < d ≤ 1/2` it is inside
`InPolytope bRelaxed`. -/
private theorem feasible_to_polytopes {x : Spec} {d : ℝ}
    (hx : Feasible x) (hx7 : x 7 = 1) (hx8 : x 8 = d ^ 2) (hd0 : 0 < d) (hd_half : d ≤ 1 / 2) :
    let z : Fin 7 → ℝ := fun k => (x k.castSucc.castSucc - x k.succ.castSucc) / d
    let y : Fin 7 → ℝ := fun k => if k = 6 then (1 - d) * z 6 else z k
    InPolytope bRelaxed y ∧ (d = 1 / 2 → InPolytope bFixed y) := by
  intro z y
  obtain ⟨hxj, _, _⟩ := z_representation hd0.ne' hx7
  have hz_nn (k : Fin 7) : 0 ≤ z k := by
    dsimp only [z]
    apply div_nonneg _ hd0.le
    have hk : k.castSucc.castSucc ≤ k.succ.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_succ k)
    linarith [hx.1 hk]
  have hy_nn (k : Fin 7) : 0 ≤ y k := by
    dsimp only [y]
    split_ifs
    · exact mul_nonneg (by linarith) (hz_nn 6)
    · exact hz_nn k
  -- Test 1: `![1, d, 0]` on `H x 5 6` gives `∑ y_i ≤ 2`:
  have hM7 : 0 ≤ (![1, d, 0] : V) ⬝ᵥ (H x 5 6 *ᵥ (![1, d, 0] : V)) :=
    (psd_iff (H_symm x 5 6)).mp hx.2.2.1 ![1, d, 0]
  have hsum_y : ∑ k : Fin 7, y k ≤ 2 := by
    have hts := tailSum_eq z
    have hx0 : x 0 = 1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6) := by
      have h := hxj 0; change x 0 = 1 + d * tailSum z 0 at h; rwa [hts.1] at h
    have hx6 : x 6 = 1 + d * z 6 := by
      have h := hxj 6; change x 6 = 1 + d * tailSum z 6 at h; rwa [hts.2.2.2.2.2.2.1] at h
    simp only [H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hM7
    rw [hx8, hx7, hx0, hx6] at hM7
    have hsum_expand : ∑ k : Fin 7, y k =
        z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + (1 - d) * z 6 := by
      rw [sum_fin7]; simp [y]
    rw [hsum_expand]
    have hprod_nn : 0 ≤ 2 * d ^ 2 * (2 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + (1 - d) * z 6)) := by
      linarith [hM7, show 2 * d ^ 2 * (2 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + (1 - d) * z 6)) =
        1 * (2 * d ^ 2 * 1 + (1 - (1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * d +
          (x 5 - x 1) * 0) +
        d * ((1 - (1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * 1 +
          2 * (1 + d * z 6) * d + (x 4 - x 2) * 0) +
        0 * ((x 5 - x 1) * 1 + (x 4 - x 2) * d + 2 * x 3 * 0) by ring]
    have hd2_pos : 0 < 2 * d ^ 2 := by positivity
    have := nonneg_of_mul_nonneg_right hprod_nn hd2_pos
    linarith
  -- Test 2: `![1, 0.88 * d, 0.58 * d]` on `H x 6 5` gives `b(d) · y ≤ 2.1108`:
  have hM6 : 0 ≤ (![1, (0.88 : ℝ) * d, (0.58 : ℝ) * d] : V) ⬝ᵥ
      (H x 6 5 *ᵥ (![1, (0.88 : ℝ) * d, (0.58 : ℝ) * d] : V)) :=
    (psd_iff (H_symm x 6 5)).mp hx.2.2.2 ![1, (0.88 : ℝ) * d, (0.58 : ℝ) * d]
  have hbd :
      (0.88 : ℝ) * z 0 + (1.46 : ℝ) * z 1 + ((1.46 : ℝ) + (0.5104 : ℝ) * d) * z 2 +
      ((1.46 : ℝ) + (0.174 : ℝ) * d) * z 3 + ((1.46 : ℝ) - (0.3364 : ℝ) * d) * z 4 +
      ((1.46 : ℝ) - (1.1108 : ℝ) * d) * z 5 + ((0.88 : ℝ) - (1.1108 : ℝ) * d) * z 6 ≤
      (2.1108 : ℝ) := by
    have hts := tailSum_eq z
    have hx0 : x 0 = 1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6) := by
      have h := hxj 0; change x 0 = 1 + d * tailSum z 0 at h; rwa [hts.1] at h
    have hx1 : x 1 = 1 + d * (z 1 + z 2 + z 3 + z 4 + z 5 + z 6) := by
      have h := hxj 1; change x 1 = 1 + d * tailSum z 1 at h; rwa [hts.2.1] at h
    have hx2 : x 2 = 1 + d * (z 2 + z 3 + z 4 + z 5 + z 6) := by
      have h := hxj 2; change x 2 = 1 + d * tailSum z 2 at h; rwa [hts.2.2.1] at h
    have hx3 : x 3 = 1 + d * (z 3 + z 4 + z 5 + z 6) := by
      have h := hxj 3; change x 3 = 1 + d * tailSum z 3 at h; rwa [hts.2.2.2.1] at h
    have hx4 : x 4 = 1 + d * (z 4 + z 5 + z 6) := by
      have h := hxj 4; change x 4 = 1 + d * tailSum z 4 at h; rwa [hts.2.2.2.2.1] at h
    have hx5 : x 5 = 1 + d * (z 5 + z 6) := by
      have h := hxj 5; change x 5 = 1 + d * tailSum z 5 at h; rwa [hts.2.2.2.2.2.1] at h
    have hx6 : x 6 = 1 + d * z 6 := by
      have h := hxj 6; change x 6 = 1 + d * tailSum z 6 at h; rwa [hts.2.2.2.2.2.2.1] at h
    simp only [H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hM6
    rw [hx8, hx7, hx0, hx1, hx2, hx3, hx4, hx5, hx6] at hM6
    have hd2_pos : 0 < 2 * d ^ 2 := by positivity
    suffices hmul : 0 ≤ 2 * d ^ 2 * ((2.1108 : ℝ) -
        ((0.88 : ℝ) * z 0 + (1.46 : ℝ) * z 1 + ((1.46 : ℝ) + (0.5104 : ℝ) * d) * z 2 +
          ((1.46 : ℝ) + (0.174 : ℝ) * d) * z 3 + ((1.46 : ℝ) - (0.3364 : ℝ) * d) * z 4 +
          ((1.46 : ℝ) - (1.1108 : ℝ) * d) * z 5 + ((0.88 : ℝ) - (1.1108 : ℝ) * d) * z 6)) by
      have := nonneg_of_mul_nonneg_right hmul hd2_pos
      linarith
    have hM6_eq :
        1 * (2 * d ^ 2 * 1 + (1 - (1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * (0.88 * d) +
          (1 + d * z 6 - (1 + d * (z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * (0.58 * d)) +
        0.88 * d * ((1 - (1 + d * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * 1 +
          2 * (1 + d * (z 5 + z 6)) * (0.88 * d) +
          (1 + d * (z 4 + z 5 + z 6) - (1 + d * (z 2 + z 3 + z 4 + z 5 + z 6))) * (0.58 * d)) +
        0.58 * d * ((1 + d * z 6 - (1 + d * (z 1 + z 2 + z 3 + z 4 + z 5 + z 6))) * 1 +
          (1 + d * (z 4 + z 5 + z 6) - (1 + d * (z 2 + z 3 + z 4 + z 5 + z 6))) * (0.88 * d) +
          2 * (1 + d * (z 3 + z 4 + z 5 + z 6)) * (0.58 * d)) =
        2 * d ^ 2 * ((2.1108 : ℝ) -
          ((0.88 : ℝ) * z 0 + (1.46 : ℝ) * z 1 + ((1.46 : ℝ) + (0.5104 : ℝ) * d) * z 2 +
            ((1.46 : ℝ) + (0.174 : ℝ) * d) * z 3 + ((1.46 : ℝ) - (0.3364 : ℝ) * d) * z 4 +
            ((1.46 : ℝ) - (1.1108 : ℝ) * d) * z 5 + ((0.88 : ℝ) - (1.1108 : ℝ) * d) * z 6)) := by
      ring
    linarith [hM6, hM6_eq]
  have hdot_relaxed : ∑ k : Fin 7, bRelaxed k * y k ≤ (2.1108 : ℝ) := by
    rw [sum_fin7]
    simp only [bRelaxed, bRelaxedQ, y, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
    have h6 : (1623 / 2500 : ℝ) * ((1 - d) * z 6) ≤ ((0.88 : ℝ) - (1.1108 : ℝ) * d) * z 6 := by
      have : ((0.88 : ℝ) - (1.1108 : ℝ) * d) - (1623 / 2500 : ℝ) * (1 - d) =
          (0.4616 : ℝ) * (1 / 2 - d) := by norm_num; ring
      nlinarith [hz_nn 6]
    have h2 : 0 ≤ (0.5104 : ℝ) * d * z 2 := mul_nonneg (by positivity) (hz_nn 2)
    have h3 : 0 ≤ (0.174 : ℝ) * d * z 3 := mul_nonneg (by positivity) (hz_nn 3)
    have h4 : (12918 / 10000 : ℝ) * z 4 ≤ ((1.46 : ℝ) - (0.3364 : ℝ) * d) * z 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (hz_nn 4)
    have h5 : (9046 / 10000 : ℝ) * z 5 ≤ ((1.46 : ℝ) - (1.1108 : ℝ) * d) * z 5 :=
      mul_le_mul_of_nonneg_right (by linarith) (hz_nn 5)
    linarith [hbd, h2, h3, h4, h5, h6]
  refine ⟨⟨hy_nn, hsum_y, hdot_relaxed⟩, fun hd_eq => ⟨hy_nn, hsum_y, ?_⟩⟩
  subst hd_eq
  rw [sum_fin7]
  simp only [bFixed, bFixedQ, y, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num at hbd ⊢
  linarith

/-- All three estimates of `eq:variance` (`main.tex:1749-1754`) for any `Feasible x` with
`x 7 = 1`, `x 8 = d^2`, `0 < d ≤ 1/2`. -/
theorem eq_variance_of_scaled {x : Spec} {d : ℝ}
    (hx : Feasible x) (hx7 : x 7 = 1) (hx8 : x 8 = d ^ 2) (hd0 : 0 < d) (hd_half : d ≤ 1 / 2) :
    (1.202 : ℝ) * Real.sqrt (var8 x) ≤ mean8 x ∧
    var8 x ≤ 6 * d ^ 2 * mean8 x ∧
    (2.220 : ℝ) * Real.sqrt (var8 x) ≤
      mean8 x + x 6 - (x 2 - x 3) / 2 - (0.20711 : ℝ) * (x 3 - x 4) := by
  -- 1. First prove `var8 x ≤ 6 * d^2 * mean8 x` at `d` via `polytope_relaxed_concavity`:
  have hvar_bound : var8 x ≤ 6 * d ^ 2 * mean8 x := by
    let z : Fin 7 → ℝ := fun k => (x k.castSucc.castSucc - x k.succ.castSucc) / d
    let y : Fin 7 → ℝ := fun k => if k = 6 then (1 - d) * z 6 else z k
    obtain ⟨_, hm, hv⟩ := z_representation hd0.ne' hx7
    have hpolyR : InPolytope bRelaxed y :=
      (feasible_to_polytopes hx hx7 hx8 hd0 hd_half).1
    let t₀ := 1 / (1 - d)
    have h1d_pos : 0 < 1 - d := by linarith
    have ht1 : 1 ≤ t₀ := by dsimp only [t₀]; rw [le_div_iff₀ h1d_pos]; linarith
    have ht2 : t₀ ≤ 2 := by dsimp only [t₀]; rw [div_le_iff₀ h1d_pos]; linarith
    have hz_eq : zScale y t₀ = z := by
      funext k; unfold zScale; dsimp only [y, t₀]
      by_cases hk : k = 6
      · subst hk; simp only [↓reduceIte]; field_simp [h1d_pos.ne']
      · simp [hk]
    have hconc := polytope_relaxed_concavity hpolyR ht1 ht2
    rw [hz_eq] at hconc
    have h1t₀ : 1 - 1 / t₀ = d := by dsimp only [t₀]; field_simp [h1d_pos.ne']; ring
    rw [h1t₀] at hconc
    rw [hv, hm]
    nlinarith [sq_nonneg d]
  -- 2. For the two `√(var8 x)` bounds, increase `x 8` to `(1/2)^2 = 1/4` keeping `x 0..x 7` fixed:
  let x' : Spec := fun k => if k = 8 then (1 / 2 : ℝ) ^ 2 else x k
  have hx'_first8 (j : Fin 8) : x' j.castSucc = x j.castSucc := by
    dsimp only [x']
    have hj : j.castSucc ≠ 8 := by intro h; have := congrArg Fin.val h; simp at this; omega
    exact if_neg hj
  have hx'_7 : x' 7 = 1 := by simpa using (hx'_first8 7).trans hx7
  have hx'_8 : x' 8 = (1 / 2 : ℝ) ^ 2 := by simp [x']
  have hd_sq_le : x 8 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hx8]; nlinarith
  have hx'_feas : Feasible x' := by
    refine ⟨Fin.antitone_iff_succ_le.mpr fun j => ?_, fun k => ?_, ?_, ?_⟩
    · fin_cases j
      · simpa [x'] using hx.1 (by decide : (0 : Fin 9) ≤ 1)
      · simpa [x'] using hx.1 (by decide : (1 : Fin 9) ≤ 2)
      · simpa [x'] using hx.1 (by decide : (2 : Fin 9) ≤ 3)
      · simpa [x'] using hx.1 (by decide : (3 : Fin 9) ≤ 4)
      · simpa [x'] using hx.1 (by decide : (4 : Fin 9) ≤ 5)
      · simpa [x'] using hx.1 (by decide : (5 : Fin 9) ≤ 6)
      · simpa [x'] using hx.1 (by decide : (6 : Fin 9) ≤ 7)
      · change x' 8 ≤ x' 7; rw [hx'_8, hx'_7]; norm_num
    · dsimp only [x']
      split_ifs
      · norm_num
      · exact hx.2.1 k
    · apply (psd_iff (H_symm x' 5 6)).mpr; intro u
      have hdiff : u ⬝ᵥ (H x' 5 6 *ᵥ u) =
          u ⬝ᵥ (H x 5 6 *ᵥ u) + 2 * ((1 / 2 : ℝ) ^ 2 - x 8) * u 0 ^ 2 := by
        simp only [H, mulVec, dotProduct, Fin.sum_univ_three, x',
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        ring
      rw [hdiff]
      have h0 := (psd_iff (H_symm x 5 6)).mp hx.2.2.1 u
      nlinarith [sq_nonneg (u 0)]
    · apply (psd_iff (H_symm x' 6 5)).mpr; intro u
      have hdiff : u ⬝ᵥ (H x' 6 5 *ᵥ u) =
          u ⬝ᵥ (H x 6 5 *ᵥ u) + 2 * ((1 / 2 : ℝ) ^ 2 - x 8) * u 0 ^ 2 := by
        simp only [H, mulVec, dotProduct, Fin.sum_univ_three, x',
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        ring
      rw [hdiff]
      have h0 := (psd_iff (H_symm x 6 5)).mp hx.2.2.2 u
      nlinarith [sq_nonneg (u 0)]
  let z' : Fin 7 → ℝ := fun k => (x' k.castSucc.castSucc - x' k.succ.castSucc) / (1 / 2 : ℝ)
  let y' : Fin 7 → ℝ := fun k => if k = 6 then (1 - (1 / 2 : ℝ)) * z' 6 else z' k
  have hpolyF : InPolytope bFixed y' :=
    (feasible_to_polytopes hx'_feas hx'_7 hx'_8 (by norm_num) le_rfl).2 rfl
  obtain ⟨hfix1, hfix2⟩ := polytope_fixed_bounds hpolyF
  have hz'_eq : zScale y' 2 = z' := by
    funext k; unfold zScale; dsimp only [y']
    by_cases hk : k = 6
    · subst hk; simp only [↓reduceIte]; ring
    · simp [hk]
  rw [hz'_eq] at hfix1 hfix2
  obtain ⟨hx'j, hm', hv'⟩ := z_representation (by norm_num : (1 / 2 : ℝ) ≠ 0) hx'_7
  change mean8 x' = 1 + (1 / 2 : ℝ) * aData z' at hm'
  change var8 x' = (1 / 2 : ℝ) ^ 2 * v0Data z' at hv'
  have hm_eq : mean8 x' = mean8 x := by
    unfold mean8; simp_rw [hx'_first8]
  have hv_eq : var8 x' = var8 x := by
    unfold var8; simp_rw [hx'_first8, hm_eq]
  have hsqrt_v : Real.sqrt (var8 x) = (1 / 2 : ℝ) * Real.sqrt (v0Data z') := by
    rw [← hv_eq, hv', Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hx6_eq : x 6 = 1 + y' 6 := by
    have := hx'j 6; change x' 6 = 1 + (1 / 2 : ℝ) * tailSum z' 6 at this
    have hx'6 : x' 6 = x 6 := hx'_first8 6
    rw [hx'6] at this
    have ht6 : tailSum z' 6 = z' 6 := by
      simp [tailSum, Fin.sum_univ_succ]
    rw [ht6] at this
    dsimp only [y']; simp only [↓reduceIte]; linarith
  have hg3_eq : x 2 - x 3 = (1 / 2 : ℝ) * y' 2 := by
    have : z' 2 = (x' 2 - x' 3) / (1 / 2 : ℝ) := rfl
    have h2 : x' 2 = x 2 := hx'_first8 2
    have h3 : x' 3 = x 3 := hx'_first8 3
    dsimp only [y']; simp [this, h2, h3]; ring
  have hg4_eq : x 3 - x 4 = (1 / 2 : ℝ) * y' 3 := by
    have : z' 3 = (x' 3 - x' 4) / (1 / 2 : ℝ) := rfl
    have h3 : x' 3 = x 3 := hx'_first8 3
    have h4 : x' 4 = x 4 := hx'_first8 4
    dsimp only [y']; simp [this, h3, h4]; ring
  refine ⟨?_, hvar_bound, ?_⟩
  · rw [← hm_eq, hm', hsqrt_v]; linarith
  · rw [← hm_eq, hm', hsqrt_v, hx6_eq, hg3_eq, hg4_eq]; linarith

/-! ### 7. Active kernel estimates and full `lem:variance` -/

/-- A normalized active kernel `(1, v, w)` of either `M_7 = H x 5 6` or `M_6 = H x 6 5`. -/
def ActiveKernel (x : Spec) (v w : ℝ) : Prop :=
  H x 5 6 *ᵥ (![1, v, w] : V) = 0 ∨ H x 6 5 *ᵥ (![1, v, w] : V) = 0

set_option maxHeartbeats 600000 in
/-- Complete active-kernel estimate from the first paragraph of `lem:variance`
(`main.tex:1733-1748`): for any `Feasible x` with `x 7 = 1`, `x 8 = d^2`, `0 < d ≤ 1/2`, and
any active kernel `(1, v, w)` of `H x 5 6` or `H x 6 5`:
- `x 7 < x 0` (so `0 < var8 x`),
- `0 < v`, `0 ≤ w ≤ v ≤ d`,
- `0 < v^2 + w^2 ≤ d^2 * (1 + d) ≤ 0.375`,
- `(x 6 - (x 2 - x 3) / 2 - 0.20711 * (x 3 - x 4)) * (v^2 + w^2) ≤ d^2`. -/
theorem active_kernel_estimates {x : Spec} {d v w : ℝ}
    (hx : Feasible x) (hx7 : x 7 = 1) (hx8 : x 8 = d ^ 2) (hd0 : 0 < d) (hd_half : d ≤ 1 / 2)
    (hker : ActiveKernel x v w) :
    x 7 < x 0 ∧
    0 < v ∧ 0 ≤ w ∧ w ≤ v ∧ v ≤ d ∧
    0 < v ^ 2 + w ^ 2 ∧ v ^ 2 + w ^ 2 ≤ d ^ 2 * (1 + d) ∧ d ^ 2 * (1 + d) ≤ (0.375 : ℝ) ∧
    (x 6 - (x 2 - x 3) / 2 - (0.20711 : ℝ) * (x 3 - x 4)) * (v ^ 2 + w ^ 2) ≤ d ^ 2 := by
  -- Unify `H x 5 6` and `H x 6 5` via `(σ, τ) ∈ {(5, 6), (6, 5)}`:
  have ⟨σ, τ, hστ, hH, hpsd⟩ :
      ∃ σ τ : Fin 9, ((σ = 5 ∧ τ = 6) ∨ (σ = 6 ∧ τ = 5)) ∧
        H x σ τ *ᵥ (![1, v, w] : V) = 0 ∧ (H x σ τ).PosSemidef := by
    rcases hker with h56 | h65
    · exact ⟨5, 6, Or.inl ⟨rfl, rfl⟩, h56, hx.2.2.1⟩
    · exact ⟨6, 5, Or.inr ⟨rfl, rfl⟩, h65, hx.2.2.2⟩
  have h1_le_4 : x 4 ≤ x 1 := hx.1 (by decide : (1 : Fin 9) ≤ 4)
  have h1_le_2 : x 2 ≤ x 1 := hx.1 (by decide : (1 : Fin 9) ≤ 2)
  have h0_le_1 : x 1 ≤ x 0 := hx.1 (by decide : (0 : Fin 9) ≤ 1)
  have h2_le_3 : x 3 ≤ x 2 := hx.1 (by decide : (2 : Fin 9) ≤ 3)
  have h3_le_4 : x 4 ≤ x 3 := hx.1 (by decide : (3 : Fin 9) ≤ 4)
  have h4_le_5 : x 5 ≤ x 4 := hx.1 (by decide : (4 : Fin 9) ≤ 5)
  have h5_le_6 : x 6 ≤ x 5 := hx.1 (by decide : (5 : Fin 9) ≤ 6)
  have h6_le_7 : x 7 ≤ x 6 := hx.1 (by decide : (6 : Fin 9) ≤ 7)
  have hσ_bounds : x 7 ≤ x σ ∧ x σ ≤ x 4 := by
    rcases hστ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have hτ_bounds : x 6 ≤ x τ ∧ x τ ≤ x 3 := by
    rcases hστ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have hrow0 := congrFun hH 0
  have hrow1 := congrFun hH 1
  have hrow2 := congrFun hH 2
  simp only [H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at hrow0 hrow1 hrow2
  let A := x 0 - x 7
  let B := x 1 - x σ
  let C := x 2 - x 4
  have hC_nn : 0 ≤ C := by dsimp only [C]; linarith
  have hBC : C ≤ B := by dsimp only [B, C]; linarith [hσ_bounds.2]
  have hAB : B ≤ A := by dsimp only [A, B]; linarith [hσ_bounds.1]
  have eq0 : 2 * d ^ 2 = A * v + B * w := by dsimp only [A, B]; linarith [hx8, hrow0]
  have eq1 : 2 * x τ * v - C * w = A := by dsimp only [A, C]; linarith [hrow1]
  have eq2 : 2 * x 3 * w = B + C * v := by dsimp only [B, C]; linarith [hrow2]
  -- `A > 0` (`x 7 < x 0`):
  have hA_pos : 0 < A := by
    have hA_nn : 0 ≤ A := by linarith
    refine hA_nn.lt_of_ne' fun hA0 => ?_
    have hB0 : B = 0 := by linarith
    have : 2 * d ^ 2 = 0 := by rw [eq0, hA0, hB0]; ring
    nlinarith [hd0]
  have hx7_lt_x0 : x 7 < x 0 := by dsimp only [A] at hA_pos; linarith
  -- Bottom-right 2×2 minor `4 * x τ * x 3 - C^2 ≥ 0` from PSD of `H x σ τ` at `![0, C, 2 * x τ]`:
  have hminor : 0 ≤ 4 * x τ * x 3 - C ^ 2 := by
    have hq := (psd_iff (H_symm x σ τ)).mp hpsd ![0, C, 2 * x τ]
    simp only [H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hq
    have hq' : 0 ≤ 2 * x τ * (4 * x τ * x 3 - C ^ 2) := by
      dsimp only [C] at *; linarith
    have hxτ_pos : 0 < 2 * x τ := by linarith [hx7, h6_le_7, hτ_bounds.1]
    exact nonneg_of_mul_nonneg_right hq' hxτ_pos
  -- `(4 * x τ * x 3 - C^2) * v = 2 * x 3 * A + C * B > 0`, giving `v > 0` and `w ≥ 0`:
  have hv_sys : (4 * x τ * x 3 - C ^ 2) * v = 2 * x 3 * A + C * B := by
    linear_combination 2 * x 3 * eq1 + C * eq2
  have hx3_ge1 : 1 ≤ x 3 := by linarith [hx7, h6_le_7, hτ_bounds.1, hτ_bounds.2]
  have hxτ_ge1 : 1 ≤ x τ := by linarith [hx7, h6_le_7, hτ_bounds.1]
  have hrhs_pos : 0 < 2 * x 3 * A + C * B := by nlinarith
  have hv_pos : 0 < v := by
    by_contra hnp; push Not at hnp
    have hle : (4 * x τ * x 3 - C ^ 2) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hminor hnp
    linarith
  have hw_nn : 0 ≤ w := by
    have : 0 ≤ 2 * x 3 * w := by rw [eq2]; nlinarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  -- `w ≤ v` and `v < 1`:
  have hw_le_v : w ≤ v := by
    have hdiff : (2 * x τ + C) * (v - w) = (A - B) + 2 * (x 3 - x τ) * w := by
      linear_combination eq1 - eq2
    have hnn : 0 ≤ (2 * x τ + C) * (v - w) := by
      rw [hdiff]
      exact add_nonneg (sub_nonneg.mpr hAB) (mul_nonneg (by linarith [hτ_bounds.2]) hw_nn)
    have hpos : 0 < 2 * x τ + C := by linarith
    have := nonneg_of_mul_nonneg_right hnn hpos
    linarith
  have hv_lt1 : v < 1 := by
    have hdiff : (2 * x τ + A) * (1 - v) = 2 * (x τ - d ^ 2) + (B - C) * w := by
      linear_combination -eq1 + eq0
    have hd2_lt1 : d ^ 2 < 1 := by
      have : d ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hd0, hd_half]
      linarith only [this]
    have hpos_prod : 0 < (2 * x τ + A) * (1 - v) := by
      rw [hdiff]
      have h1 : 0 < 2 * (x τ - d ^ 2) := by linarith only [hxτ_ge1, hd2_lt1]
      have h2 : 0 ≤ (B - C) * w := mul_nonneg (sub_nonneg.mpr hBC) hw_nn
      linarith only [h1, h2]
    have : 0 < 1 - v := pos_of_mul_pos_right hpos_prod (by linarith only [hxτ_ge1, hA_pos])
    linarith only [this]
  -- Quadratic kernel equation `d^2 = x τ * v^2 + x 3 * w^2 - C * v * w`:
  have hd_quad : d ^ 2 = x τ * v ^ 2 + x 3 * w ^ 2 - C * v * w := by
    linear_combination (1 / 2 : ℝ) * eq0 - (1 / 2 : ℝ) * v * eq1 - (1 / 2 : ℝ) * w * eq2
  -- `2 * x 3 * w ≥ C * (1 + v)`, hence `C * v * w ≤ 2 * v / (1 + v) * x 3 * w^2`:
  have h2x3w : C * (1 + v) ≤ 2 * x 3 * w := by linarith only [eq2, hBC]
  have h1v_pos : 0 < 1 + v := by linarith only [hv_pos]
  have hx3w_sub : ((1 - v) / (1 + v)) * w ^ 2 ≤ x 3 * w ^ 2 - C * v * w := by
    have hvw_nn : 0 ≤ v * w := mul_nonneg hv_pos.le hw_nn
    have hCvw : C * (1 + v) * (v * w) ≤ (2 * x 3 * w) * (v * w) :=
      mul_le_mul_of_nonneg_right h2x3w hvw_nn
    rw [div_mul_eq_mul_div, div_le_iff₀ h1v_pos]
    have h1_minus_v : 0 ≤ 1 - v := by linarith only [hv_lt1]
    have hx3w : (1 - v) * w ^ 2 ≤ x 3 * ((1 - v) * w ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right hx3_ge1 (mul_nonneg h1_minus_v (sq_nonneg w))
    nlinarith only [hCvw, hx3w]
  have hd2_lower : v ^ 2 + ((1 - v) / (1 + v)) * w ^ 2 ≤ d ^ 2 := by
    rw [hd_quad]
    have hv2_le : v ^ 2 ≤ x τ * v ^ 2 := by simpa using mul_le_mul_of_nonneg_right hxτ_ge1 (sq_nonneg v)
    linarith only [hv2_le, hx3w_sub]
  have hv_le_d : v ≤ d := by
    have hterm_nn : 0 ≤ ((1 - v) / (1 + v)) * w ^ 2 :=
      mul_nonneg (div_nonneg (by linarith only [hv_lt1]) h1v_pos.le) (sq_nonneg w)
    have hv2 : v ^ 2 ≤ d ^ 2 := by linarith only [hd2_lower, hterm_nn]
    nlinarith only [hv2, hv_pos, hd0]
  have hvw_div : (v ^ 2 + w ^ 2) / (1 + v) ≤ v ^ 2 + ((1 - v) / (1 + v)) * w ^ 2 := by
    rw [← sub_nonneg]
    have hid : v ^ 2 + (1 - v) / (1 + v) * w ^ 2 - (v ^ 2 + w ^ 2) / (1 + v) =
        v * (v - w) * (v + w) / (1 + v) := by
      field_simp [h1v_pos.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg (mul_nonneg hv_pos.le (by linarith only [hw_le_v])) (by linarith only [hv_pos, hw_nn])) h1v_pos.le
  have hvw_le_d2 : v ^ 2 + w ^ 2 ≤ d ^ 2 * (1 + d) := by
    have h1 : (v ^ 2 + w ^ 2) / (1 + v) ≤ d ^ 2 := hvw_div.trans hd2_lower
    have h2 : v ^ 2 + w ^ 2 ≤ d ^ 2 * (1 + v) := (div_le_iff₀ h1v_pos).mp h1
    nlinarith only [h2, hv_le_d, sq_nonneg d]
  have hd3_375 : d ^ 2 * (1 + d) ≤ (0.375 : ℝ) := by
    have hident : (0.375 : ℝ) - d ^ 2 * (1 + d) =
        (1 / 2 - d) * ((3 / 4 : ℝ) + (3 / 2 : ℝ) * d + d ^ 2) := by norm_num; ring
    have hfac1 : 0 ≤ 1 / 2 - d := by linarith only [hd_half]
    have hfac2 : 0 ≤ (3 / 4 : ℝ) + (3 / 2 : ℝ) * d + d ^ 2 := by nlinarith only [hd0, sq_nonneg d]
    linarith only [hident, mul_nonneg hfac1 hfac2]
  -- Lower bound on `d^2` in terms of `x 6 - g_3 / 2 - 0.20711 g_4`:
  have hd2_tail :
      (x 6 - (x 2 - x 3) / 2 - (0.20711 : ℝ) * (x 3 - x 4)) * (v ^ 2 + w ^ 2) ≤ d ^ 2 := by
    let g3 := x 2 - x 3
    let g4 := x 3 - x 4
    have hg3_nn : 0 ≤ g3 := by dsimp only [g3]; linarith only [h2_le_3]
    have hg4_nn : 0 ≤ g4 := by dsimp only [g4]; linarith only [h3_le_4]
    have hx3_g4 : x 6 + g4 ≤ x 3 := by dsimp only [g4]; linarith only [h4_le_5, h5_le_6]
    have hC_split : C = g3 + g4 := by dsimp only [C, g3, g4]; ring
    have hvw_nn : 0 ≤ v * w := mul_nonneg hv_pos.le hw_nn
    have hd_step1 : x 6 * (v ^ 2 + w ^ 2) - g3 * (v * w) + g4 * (w ^ 2 - v * w) ≤ d ^ 2 := by
      rw [hd_quad, hC_split]
      have h1 : x 6 * v ^ 2 ≤ x τ * v ^ 2 := mul_le_mul_of_nonneg_right hτ_bounds.1 (sq_nonneg v)
      have h2 : (x 6 + g4) * w ^ 2 ≤ x 3 * w ^ 2 := mul_le_mul_of_nonneg_right hx3_g4 (sq_nonneg w)
      linarith only [h1, h2]
    have h2vw : v * w ≤ (v ^ 2 + w ^ 2) / 2 := by nlinarith only [sq_nonneg (v - w)]
    have hquad_20711 : -(0.20711 : ℝ) * (v ^ 2 + w ^ 2) ≤ w ^ 2 - v * w := by
      have hid : (w ^ 2 - v * w) - (-(0.20711 : ℝ) * (v ^ 2 + w ^ 2)) =
          (20711 / 100000 : ℝ) * (v - (50000 / 20711 : ℝ) * w) ^ 2 +
          (45521 / 2071100000 : ℝ) * w ^ 2 := by ring
      have hsq : 0 ≤ (20711 / 100000 : ℝ) * (v - (50000 / 20711 : ℝ) * w) ^ 2 +
          (45521 / 2071100000 : ℝ) * w ^ 2 := by positivity
      linarith only [hid, hsq]
    have h3 := mul_le_mul_of_nonneg_left h2vw hg3_nn
    have h4 := mul_le_mul_of_nonneg_left hquad_20711 hg4_nn
    have halg : (x 6 - (x 2 - x 3) / 2 - (0.20711 : ℝ) * (x 3 - x 4)) * (v ^ 2 + w ^ 2) =
        x 6 * (v ^ 2 + w ^ 2) - g3 * ((v ^ 2 + w ^ 2) / 2) +
        g4 * (-(0.20711 : ℝ) * (v ^ 2 + w ^ 2)) := by dsimp only [g3, g4]; ring
    linarith only [hd_step1, h3, h4, halg]
  exact ⟨hx7_lt_x0, hv_pos, hw_nn, hw_le_v, hv_le_d,
    by nlinarith only [hv_pos, sq_nonneg w], hvw_le_d2, hd3_375, hd2_tail⟩

private theorem var8_pos_of_lt {x : Spec} (hlt : x 7 < x 0) : 0 < var8 x := by
  by_contra hnp; push Not at hnp
  have hterm (j : Fin 8) : (x j.castSucc - mean8 x) ^ 2 ≤ var8 x := by
    unfold var8
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i.castSucc - mean8 x)) (Finset.mem_univ j)
  have h0 : (x 0 - mean8 x) ^ 2 ≤ 0 := (hterm 0).trans hnp
  have h7 : (x 7 - mean8 x) ^ 2 ≤ 0 := (hterm 7).trans hnp
  have hx0 : x 0 = mean8 x := by nlinarith [sq_nonneg (x 0 - mean8 x)]
  have hx7 : x 7 = mean8 x := by nlinarith [sq_nonneg (x 7 - mean8 x)]
  linarith

/-- Full scaled `lem:variance` (`main.tex:1726-1815`) for any finite convex combination
`M = ∑_{r : Fin k} α_r / (1 + v_r^2 + w_r^2)` at active kernels `(1, v_r, w_r)` of `H x 5 6`
or `H x 6 5`, where `Feasible x`, `x 7 = 1`, `x 8 = d^2`, `0 < d ≤ 1/2`. -/
theorem lem_variance_scaled {x : Spec} {d M : ℝ}
    (hx : Feasible x) (hx7 : x 7 = 1) (hx8 : x 8 = d ^ 2) (hd0 : 0 < d) (hd_half : d ≤ 1 / 2)
    {k : ℕ} {α v w : Fin k → ℝ}
    (hα_nn : ∀ r, 0 ≤ α r) (hα_sum : ∑ r, α r = 1)
    (hker : ∀ r, ActiveKernel x (v r) (w r))
    (hM : M = ∑ r, α r * (1 / (1 + v r ^ 2 + w r ^ 2))) :
    let ε := (1 - M) / M
    let m := mean8 x
    let V₀ := var8 x
    0 < M ∧ M < 1 ∧ 0 < V₀ ∧
    (0 < ε ∧ ε ≤ (0.375 : ℝ)) ∧
    (1.202 : ℝ) * Real.sqrt V₀ ≤ m ∧
    max (2.220 : ℝ) (Real.sqrt (2 / (3 * ε))) * Real.sqrt V₀ ≤ m + x 8 / ε := by
  intro ε m V₀
  have hne : Finset.univ.Nonempty (α := Fin k) := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ r : Fin k, α r = 0 := by rw [hemp]; simp
    linarith
  obtain ⟨r_max, _, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun r : Fin k => v r ^ 2 + w r ^ 2) hne
  obtain ⟨r_min, _, hr_min⟩ :=
    Finset.exists_min_image Finset.univ (fun r : Fin k => v r ^ 2 + w r ^ 2) hne
  obtain ⟨hx7_lt, _, _, _, _, hSmax_pos, hSmax_d, hd3_375, hSmax_tail⟩ :=
    active_kernel_estimates hx hx7 hx8 hd0 hd_half (hker r_max)
  obtain ⟨_, _, _, _, _, hSmin_pos, _, _, _⟩ :=
    active_kernel_estimates hx hx7 hx8 hd0 hd_half (hker r_min)
  let Smax := v r_max ^ 2 + w r_max ^ 2
  let Smin := v r_min ^ 2 + w r_min ^ 2
  have hM_lo : 1 / (1 + Smax) ≤ M := by
    rw [hM]
    calc 1 / (1 + Smax)
        = (∑ r, α r) * (1 / (1 + Smax)) := by rw [hα_sum, one_mul]
      _ = ∑ r, α r * (1 / (1 + Smax)) := Finset.sum_mul _ _ _
      _ ≤ ∑ r, α r * (1 / (1 + v r ^ 2 + w r ^ 2)) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hα_nn r)
          have hr_le : v r ^ 2 + w r ^ 2 ≤ Smax := hr_max r (Finset.mem_univ r)
          have hr_pos : 0 < 1 + v r ^ 2 + w r ^ 2 := by
            nlinarith [sq_nonneg (v r), sq_nonneg (w r)]
          have : 1 + v r ^ 2 + w r ^ 2 ≤ 1 + Smax := by linarith
          simpa [add_assoc] using one_div_le_one_div_of_le hr_pos this
  have hM_hi : M ≤ 1 / (1 + Smin) := by
    rw [hM]
    calc ∑ r, α r * (1 / (1 + v r ^ 2 + w r ^ 2))
        ≤ ∑ r, α r * (1 / (1 + Smin)) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hα_nn r)
          have hr_ge : Smin ≤ v r ^ 2 + w r ^ 2 := hr_min r (Finset.mem_univ r)
          have hmin_pos : 0 < 1 + Smin := by linarith
          have : 1 + Smin ≤ 1 + (v r ^ 2 + w r ^ 2) := by linarith
          simpa [add_assoc] using one_div_le_one_div_of_le hmin_pos this
      _ = (∑ r, α r) * (1 / (1 + Smin)) := (Finset.sum_mul _ _ _).symm
      _ = 1 / (1 + Smin) := by rw [hα_sum, one_mul]
  have h1Smax_pos : 0 < 1 + Smax := by linarith
  have h1Smin_pos : 0 < 1 + Smin := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
  have hM_lt1 : M < 1 := lt_of_le_of_lt hM_hi ((div_lt_one h1Smin_pos).mpr (by linarith))
  have hε_pos : 0 < ε := div_pos (by linarith) hM_pos
  have hε_le_Smax : ε ≤ Smax := by
    dsimp only [ε]
    rw [div_le_iff₀ hM_pos]
    have : 1 ≤ M * (1 + Smax) := (div_le_iff₀ h1Smax_pos).mp hM_lo
    linarith
  have hε_375 : ε ≤ (0.375 : ℝ) := hε_le_Smax.trans (hSmax_d.trans hd3_375)
  obtain ⟨hm_bound, hvar_bound, h222_bound⟩ := eq_variance_of_scaled hx hx7 hx8 hd0 hd_half
  have hV₀_pos : 0 < V₀ := var8_pos_of_lt hx7_lt
  -- Bound 1 of `max`: `2.220 * √V₀ ≤ m + x 8 / ε`:
  have hmax1 : (2.220 : ℝ) * Real.sqrt V₀ ≤ m + x 8 / ε := by
    have hd2_Smax : x 6 - (x 2 - x 3) / 2 - (0.20711 : ℝ) * (x 3 - x 4) ≤ d ^ 2 / Smax :=
      (le_div_iff₀ hSmax_pos).mpr hSmax_tail
    have hd2_ε : d ^ 2 / Smax ≤ x 8 / ε := by
      rw [hx8]
      exact div_le_div_of_nonneg_left (by positivity) hε_pos hε_le_Smax
    dsimp only [m, V₀]
    linarith
  -- Bound 2 of `max`: `√(2 / (3 * ε)) * √V₀ ≤ m + x 8 / ε` via `V₀ ≤ 6 d^2 m` and AM-GM:
  have hmax2 : Real.sqrt (2 / (3 * ε)) * Real.sqrt V₀ ≤ m + x 8 / ε := by
    have hm_nn : 0 ≤ m :=
      div_nonneg (Finset.sum_nonneg fun j _ => hx.2.1 j.castSucc) (by norm_num)
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / (3 * ε))]
    rw [Real.sqrt_le_left (add_nonneg hm_nn (div_nonneg (hx.2.1 8) hε_pos.le))]
    have hprod : 2 / (3 * ε) * V₀ ≤ 4 * d ^ 2 * m / ε := by
      calc 2 / (3 * ε) * V₀
          ≤ 2 / (3 * ε) * (6 * d ^ 2 * m) :=
            mul_le_mul_of_nonneg_left hvar_bound (by positivity)
        _ = 4 * d ^ 2 * m / ε := by field_simp [hε_pos.ne']; ring
    have hamgm : 4 * d ^ 2 * m / ε ≤ (m + x 8 / ε) ^ 2 := by
      rw [hx8]
      have : (m + d ^ 2 / ε) ^ 2 - 4 * d ^ 2 * m / ε = (m - d ^ 2 / ε) ^ 2 := by
        field_simp [hε_pos.ne']; ring
      linarith [sq_nonneg (m - d ^ 2 / ε)]
    exact hprod.trans hamgm
  refine ⟨hM_pos, hM_lt1, hV₀_pos, ⟨hε_pos, hε_375⟩, hm_bound, ?_⟩
  rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg V₀)]
  exact max_le hmax1 hmax2

/-! ### 8. Unscaled `NormalCertificate` and `Joint.ContactPair` theorems -/

private theorem normal_headVec7 {σ τ : Fin 9}
    (hστ : (σ = 5 ∧ τ = 6) ∨ (σ = 6 ∧ τ = 5)) {p : V} (hp0 : p 0 = 1) :
    normal σ τ p (headVec 7) = 1 - 1 / (1 + p 1 ^ 2 + p 2 ^ 2) := by
  have hden : 0 < 1 + p 1 ^ 2 + p 2 ^ 2 := by positivity
  change quad (H (headVec 7) σ τ) p / (2 * (p ⬝ᵥ p)) = 1 - 1 / (1 + p 1 ^ 2 + p 2 ^ 2)
  have hquad : quad (H (headVec 7) σ τ) p = 2 * (p 1 ^ 2 + p 2 ^ 2) := by
    rcases hστ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [quad, H, headVec, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, hp0]; norm_num; ring)
  have hpp : 2 * (p ⬝ᵥ p) = 2 * (1 + p 1 ^ 2 + p 2 ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_three, hp0]
    ring
  rw [hquad, hpp]
  field_simp [hden.ne']
  ring

/-- Prefix sum `N_8 = -∑_{i=0}^7 u_i` satisfies `u 8 = 1 + N_8` when `total u = 1`. -/
def prefixNeg8 (u : Spec) : ℝ :=
  -∑ j : Fin 8, u j.castSucc

theorem top_eq_one_add_prefixNeg8 {u : Spec} (hu1 : total u = 1) :
    u 8 = 1 + prefixNeg8 u := by
  unfold total at hu1
  unfold prefixNeg8
  rw [Fin.sum_univ_castSucc] at hu1
  change (∑ i : Fin 8, u i.castSucc) + u 8 = 1 at hu1
  linarith

/-- Full homogeneous `lem:variance` for any `Feasible x` and `u : Spec` satisfying
`0 < x 8`, `4 * x 8 ≤ x 7`, `total u = 1`, and `NormalCertificate x u`:
proves `M = u 8 = 1 + N_8` and Row 0 of `thm:comparison`. -/
theorem lem_variance_certificate {x u : Spec}
    (hx : Feasible x) (hx8_pos : 0 < x 8) (hquarter : 4 * x 8 ≤ x 7)
    (hu1 : total u = 1) (hcert : NormalCertificate x u) :
    let M := u 8
    let ε := (1 - M) / M
    let m := mean8 x
    let V₀ := var8 x
    M = 1 + prefixNeg8 u ∧
    0 < M ∧ M < 1 ∧ 0 < V₀ ∧
    (0 < ε ∧ ε ≤ (0.375 : ℝ)) ∧
    (1.202 : ℝ) * Real.sqrt V₀ ≤ m ∧
    max (2.220 : ℝ) (Real.sqrt (2 / (3 * ε))) * Real.sqrt V₀ ≤ m + x 8 / ε := by
  intro M ε m V₀
  have hx7_pos : 0 < x 7 := by linarith
  have hgap7_ne : gap x 7 ≠ 0 := by
    unfold gap
    change x 7 - x 8 ≠ 0
    linarith
  -- Extract the two active normals `a, b` and mixing weight `t ∈ [0, 1]` from `NormalCertificate`:
  obtain ⟨a, b, ha, hb, t, ⟨ht0, ht1⟩, hpref⟩ := hcert
  have hm7_zero : margin u a b t (headVec 7) = 0 :=
    (mul_eq_zero.mp (hpref.2 7).2).resolve_left hgap7_ne
  rw [margin_value] at hm7_zero
  have hprice7 : price (headVec 7) u = 1 - u 8 := by
    unfold price
    rw [Fin.sum_univ_castSucc]
    have hsum7 : ∑ j : Fin 8, headVec 7 j.castSucc * u j.castSucc = ∑ j : Fin 8, u j.castSucc := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.castSucc.val ≤ (7 : Fin 8).val := Nat.le_of_lt_succ j.isLt
      simp only [headVec, if_pos hj, one_mul]
    have hlast : headVec 7 (Fin.last 8) * u (Fin.last 8) = 0 := by simp [headVec]
    rw [hsum7, hlast, add_zero]
    unfold total at hu1
    rw [Fin.sum_univ_castSucc] at hu1
    change (∑ j : Fin 8, u j.castSucc) + u 8 = 1 at hu1
    linarith
  -- Unpack `NormalAt x a` and `NormalAt x b` into active kernels `p_a, p_b`:
  have unpack_normal : ∀ r : Row, NormalAt x r →
      ∃ v w : ℝ, ActiveKernel x v w ∧ r (headVec 7) = 1 - 1 / (1 + v ^ 2 + w ^ 2) := by
    intro r hr
    rcases hr with ⟨p, hp, hp0, rfl⟩ | ⟨p, hp, hp0, rfl⟩
    · refine ⟨p 1, p 2, Or.inl ?_, normal_headVec7 (Or.inl ⟨rfl, rfl⟩) hp0⟩
      have hp_eq : (![1, p 1, p 2] : V) = p := by
        funext i; fin_cases i <;> simp [hp0]
      rwa [hp_eq]
    · refine ⟨p 1, p 2, Or.inr ?_, normal_headVec7 (Or.inr ⟨rfl, rfl⟩) hp0⟩
      have hp_eq : (![1, p 1, p 2] : V) = p := by
        funext i; fin_cases i <;> simp [hp0]
      rwa [hp_eq]
  obtain ⟨va, wa, hka, ha_val⟩ := unpack_normal a ha
  obtain ⟨vb, wb, hkb, hb_val⟩ := unpack_normal b hb
  have hM_conv : u 8 =
      (1 - t) * (1 / (1 + va ^ 2 + wa ^ 2)) + t * (1 / (1 + vb ^ 2 + wb ^ 2)) := by
    rw [hprice7, ha_val, hb_val] at hm7_zero
    linarith
  -- Rescale `x` to `x̃ = (x 7)⁻¹ • x` with `x̃ 7 = 1` and `x̃ 8 = d^2`:
  let c := (x 7)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hx7_pos
  let xTilde : Spec := c • x
  have hxTilde_feas : Feasible xTilde := hx.scale hc_pos.le
  have hxTilde7 : xTilde 7 = 1 := by
    change c * x 7 = 1; exact inv_mul_cancel₀ hx7_pos.ne'
  let d := Real.sqrt (xTilde 8)
  have hxTilde8_pos : 0 < xTilde 8 := mul_pos hc_pos hx8_pos
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hxTilde8_pos
  have hxTilde8_eq : xTilde 8 = d ^ 2 := (Real.sq_sqrt hxTilde8_pos.le).symm
  have hd_half : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [Real.sqrt_le_left (by norm_num)]
    change c * x 8 ≤ (1 / 2 : ℝ) ^ 2
    dsimp only [c]
    rw [inv_mul_eq_div, div_le_iff₀ hx7_pos]
    linarith
  have hscale_ker {v₀ w₀ : ℝ} (hk : ActiveKernel x v₀ w₀) : ActiveKernel xTilde v₀ w₀ := by
    rcases hk with h56 | h65
    · left; rw [show H xTilde 5 6 = c • H x 5 6 from H_scale x c 5 6, smul_mulVec, h56, smul_zero]
    · right; rw [show H xTilde 6 5 = c • H x 6 5 from H_scale x c 6 5, smul_mulVec, h65, smul_zero]
  let α : Fin 2 → ℝ := ![1 - t, t]
  let vk : Fin 2 → ℝ := ![va, vb]
  let wk : Fin 2 → ℝ := ![wa, wb]
  have hscaled := lem_variance_scaled hxTilde_feas hxTilde7 hxTilde8_eq hd_pos hd_half
    (α := α) (v := vk) (w := wk)
    (fun r => by fin_cases r <;> simp [α] <;> linarith)
    (by simp [α, Fin.sum_univ_two])
    (fun r => by fin_cases r; exact hscale_ker hka; exact hscale_ker hkb)
    (by simp [α, vk, wk, Fin.sum_univ_two, one_div]; simpa [one_div] using hM_conv)
  dsimp only at hscaled
  obtain ⟨hM_pos, hM_lt1, hVT_pos, ⟨hε_pos, hε_375⟩, hmT, hmaxT⟩ := hscaled
  -- Homogeneous back-scaling from `xTilde = (x 7)⁻¹ • x` to `x`:
  have hm_rel : mean8 x = x 7 * mean8 xTilde := by
    unfold mean8
    have : ∑ j : Fin 8, x j.castSucc = x 7 * ∑ j : Fin 8, xTilde j.castSucc := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change x j.castSucc = x 7 * (c * x j.castSucc)
      dsimp only [c]; field_simp [hx7_pos.ne']
    rw [this]; ring
  have hv_rel : var8 x = x 7 ^ 2 * var8 xTilde := by
    unfold var8
    rw [hm_rel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : x j.castSucc = x 7 * xTilde j.castSucc := by
      change x j.castSucc = x 7 * (c * x j.castSucc)
      dsimp only [c]; field_simp [hx7_pos.ne']
    rw [hj]; ring
  have hsqrt_rel : Real.sqrt V₀ = x 7 * Real.sqrt (var8 xTilde) := by
    dsimp only [V₀]
    rw [hv_rel, Real.sqrt_mul (sq_nonneg (x 7)), Real.sqrt_sq hx7_pos.le]
  have hx8_rel : x 8 = x 7 * xTilde 8 := by
    change x 8 = x 7 * (c * x 8); dsimp only [c]; field_simp [hx7_pos.ne']
  refine ⟨top_eq_one_add_prefixNeg8 hu1, hM_pos, hM_lt1, ?_, ⟨hε_pos, hε_375⟩, ?_, ?_⟩
  · dsimp only [V₀]; rw [hv_rel]; positivity
  · dsimp only [m]; rw [hm_rel, hsqrt_rel]; nlinarith
  · dsimp only [m, ε] at *
    rw [hm_rel, hx8_rel, hsqrt_rel]
    have hmul := mul_le_mul_of_nonneg_left hmaxT hx7_pos.le
    linarith [show x 7 * (mean8 xTilde + xTilde 8 / ((1 - M) / M)) =
        x 7 * mean8 xTilde + x 7 * xTilde 8 / ((1 - M) / M) by ring,
      show x 7 * (max (2.220 : ℝ) (Real.sqrt (2 / (3 * ((1 - M) / M)))) *
          Real.sqrt (var8 xTilde)) =
        max (2.220 : ℝ) (Real.sqrt (2 / (3 * ((1 - M) / M)))) *
          (x 7 * Real.sqrt (var8 xTilde)) by ring]

/-- Direct instantiation of `lem:variance` on `Qutrit.Joint.ContactPair V u x`
whenever `4 * x 8 ≤ x 7`. -/
theorem lem_variance_contactPair {V : Frame} {u x : Spec}
    (hc : Qutrit.Joint.ContactPair V u x) (hquarter : 4 * x 8 ≤ x 7) :
    let M := u 8
    let ε := (1 - M) / M
    let m := mean8 x
    let V₀ := var8 x
    M = 1 + prefixNeg8 u ∧
    0 < M ∧ M < 1 ∧ 0 < V₀ ∧
    (0 < ε ∧ ε ≤ (0.375 : ℝ)) ∧
    (1.202 : ℝ) * Real.sqrt V₀ ≤ m ∧
    max (2.220 : ℝ) (Real.sqrt (2 / (3 * ε))) * Real.sqrt V₀ ≤ m + x 8 / ε := by
  obtain ⟨hw, _, _, _, hx_sec, hres, _, hcert, _, _⟩ := hc
  exact lem_variance_certificate hx_sec.1 hres.2.2.2.1 hquarter hw.2.2.1 hcert

#print axioms polytope_extreme_induction
#print axioms fixed_vertices_check
#print axioms relaxed_vertices_check
#print axioms polytope_fixed_bounds
#print axioms polytope_relaxed_concavity
#print axioms eq_variance_of_scaled
#print axioms active_kernel_estimates
#print axioms lem_variance_scaled
#print axioms lem_variance_certificate
#print axioms lem_variance_contactPair

end
end Qutrit.Variance
