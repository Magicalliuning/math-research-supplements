import LogBoundAll

/-!
# Discrete-convex integer capacity, exact Legendre duality, and `O(1)` Cesàro discrepancy for A402155

Define the pure discrete-geometry integer capacity of the vertex `(0, 1)` in the upper half-plane:

    Phi (k : ℤ) : ℕ := sInf { d : ℕ | ∃ u compact, u (0, 1) = k ∧ dirichlet u = d }

This definition involves no walkers, arrows, rotor rules, currents, or divergence constraints.
We prove:
1. `capacity_attained`: `Phi k` is attained by a compact integer potential for every `k : ℤ`.
2. `capacity_midpoint_convex` & `capacity_convex`: `Phi` is discrete convex (`2 * Phi k ≤ Phi (k-1) + Phi (k+1)`),
   via an elementary pointwise integer parallelogram inequality.
3. `legendre_exact`: `E n - n = max_{k : ℤ} (2 * n * k - Phi k)`, and every `RotorDual.best n u`
   attains `Phi (u (0, 1))` with slope bracket `Phi k - Phi (k-1) ≤ 2n ≤ Phi (k+1) - Phi k`.
4. `capacity_slope_iff`: bounded discrepancy at zero (`|c(n,0) - n*q(0)| = O(1)`) is **exact equivalent**
   to the 1D integer capacity slope bound `|Phi(k+1) - Phi(k) - (2k+1)/q(0)| = O(1)`.
5. `capacity_slope_log`: unconditionally, `|Phi(k+1) - Phi(k) - (2k+1)/q(0)| ≤ C * log(k + 2)`.
6. `cesaro_discrepancy_bounded`: unconditionally, the Cesàro mean
   `(1 / N) * ∑_{j < N} (c(j, 0) - j * q(0))` is uniformly `O(1)` for all `N ≥ 1`.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Set of Dirichlet energies achieved by compact integer potentials with value `k` at `(0, 1)`. -/
def capSet (k : ℤ) : Set ℕ :=
  {d : ℕ | ∃ u : Pt → ℤ, RotorDual.Compact u ∧ u (0, 1) = k ∧ RotorDual.dirichlet u = (d : ℤ)}

/-- Discrete integer Dirichlet capacity of `(0, 1)` at potential `k` in the upper half-plane. -/
def Phi (k : ℤ) : ℕ := sInf (capSet k)

lemma dirichlet_nonneg {u : Pt → ℤ} (hu : RotorDual.Compact u) : 0 ≤ RotorDual.dirichlet u := by
  obtain ⟨R, hR⟩ := hu
  rw [RotorDual.dirichlet_eq hR]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma capSet_nonempty (k : ℤ) : (capSet k).Nonempty := by
  let u : Pt → ℤ := fun p => if p = (0, 1) then k else 0
  have hu : RotorDual.InBox 2 u := by
    intro p hp
    have hne : p ≠ (0, 1) := by
      intro h; subst h; apply hp; simp [RotorDual.verts]
    simp [u, hne]
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg ⟨2, hu⟩
  refine ⟨(RotorDual.dirichlet u).toNat, u, ⟨2, hu⟩, by simp [u], ?_⟩
  omega

theorem capacity_attained (k : ℤ) :
    ∃ u : Pt → ℤ, RotorDual.Compact u ∧ u (0, 1) = k ∧ RotorDual.dirichlet u = (Phi k : ℤ) :=
  Nat.sInf_mem (capSet_nonempty k)

theorem capacity_le {u : Pt → ℤ} (hu : RotorDual.Compact u) :
    (Phi (u (0, 1)) : ℤ) ≤ RotorDual.dirichlet u := by
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg hu
  have hmem : (RotorDual.dirichlet u).toNat ∈ capSet (u (0, 1)) :=
    ⟨u, hu, rfl, by omega⟩
  have hle : Phi (u (0, 1)) ≤ (RotorDual.dirichlet u).toNat := Nat.sInf_le hmem
  omega

lemma Phi_zero : Phi 0 = 0 := by
  have h0 : 0 ∈ capSet 0 := by
    refine ⟨fun _ => 0, ⟨1, fun _ _ => rfl⟩, rfl, ?_⟩
    rw [RotorDual.dirichlet_eq (R := 1) (fun _ _ => rfl)]
    refine Finset.sum_eq_zero fun ⟨b, x, y⟩ _ => by cases b <;> simp [RotorDual.grad]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

lemma Phi_one_ge_one : 1 ≤ Phi 1 := by
  obtain ⟨u, ⟨R, hR⟩, hu1, hdir⟩ := capacity_attained 1
  have hR' : RotorDual.InBox (max R 2) u := RotorDual.in_larger hR (le_max_left _ _)
  have h00 : u (0, 0) = 0 := hR' (0, 0) (by simp [RotorDual.verts])
  have he : ((true, (-1 : ℤ), (0 : ℤ)) : Edge) ∈ RotorDual.edges (max R 2) := by
    simp only [RotorDual.edges, RotorDual.hedges, mem_union, mem_product, mem_singleton, mem_Icc, true_and]
    left; omega
  have hle : (RotorDual.grad u (true, -1, 0)) ^ 2 ≤ RotorDual.dirichlet u := by
    rw [RotorDual.dirichlet_eq hR']
    exact Finset.single_le_sum (f := fun e => (RotorDual.grad u e) ^ 2) (fun _ _ => sq_nonneg _) he
  have hgrad : RotorDual.grad u (true, -1, 0) = 1 := by
    simp [RotorDual.grad, hu1, h00]
  rw [hgrad, one_pow, hdir] at hle
  omega

/-- Pointwise integer parallelogram inequality for floor/ceiling midpoint rounding. -/
private lemma int_parallelogram (x₁ x₂ y₁ y₂ : ℤ) :
    ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) ^ 2 +
    ((x₁ + x₂ + 1) / 2 - (y₁ + y₂ + 1) / 2) ^ 2 ≤
    (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by
  have hx : x₁ + x₂ = 2 * ((x₁ + x₂) / 2) + (x₁ + x₂) % 2 := by omega
  have hy : y₁ + y₂ = 2 * ((y₁ + y₂) / 2) + (y₁ + y₂) % 2 := by omega
  have hrx : (x₁ + x₂) % 2 = 0 ∨ (x₁ + x₂) % 2 = 1 := by omega
  have hry : (y₁ + y₂) % 2 = 0 ∨ (y₁ + y₂) % 2 = 1 := by omega
  rcases hrx with hrx | hrx <;> rcases hry with hry | hry
  · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 := by omega
    have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 := by omega
    have hdiff : 2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) = (x₁ - y₁) + (x₂ - y₂) := by omega
    have hid : (2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2)) ^ 2 + ((x₁ - y₁) - (x₂ - y₂)) ^ 2 =
        2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by rw [hdiff]; ring
    rw [e1, e2]; nlinarith only [hid, sq_nonneg ((x₁ - y₁) - (x₂ - y₂))]
  · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 := by omega
    have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 + 1 := by omega
    have hodd : (x₁ - y₁) - (x₂ - y₂) ≠ 0 := by omega
    have hsq1 : 1 ≤ ((x₁ - y₁) - (x₂ - y₂)) ^ 2 := by
      rcases lt_or_gt_of_ne hodd with h | h <;> nlinarith only [h]
    rw [e1, e2]; nlinarith only [hx, hy, hrx, hry, hsq1]
  · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 + 1 := by omega
    have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 := by omega
    have hodd : (x₁ - y₁) - (x₂ - y₂) ≠ 0 := by omega
    have hsq1 : 1 ≤ ((x₁ - y₁) - (x₂ - y₂)) ^ 2 := by
      rcases lt_or_gt_of_ne hodd with h | h <;> nlinarith only [h]
    rw [e1, e2]; nlinarith only [hx, hy, hrx, hry, hsq1]
  · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 + 1 := by omega
    have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 + 1 := by omega
    have hdiff : 2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) = (x₁ - y₁) + (x₂ - y₂) := by omega
    have hid : (2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2)) ^ 2 + ((x₁ - y₁) - (x₂ - y₂)) ^ 2 =
        2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by rw [hdiff]; ring
    rw [e1, e2]; nlinarith only [hid, sq_nonneg ((x₁ - y₁) - (x₂ - y₂))]

/-- Discrete midpoint convexity of integer Dirichlet capacity. -/
theorem capacity_midpoint_convex (a b : ℤ) :
    Phi ((a + b) / 2) + Phi ((a + b + 1) / 2) ≤ Phi a + Phi b := by
  obtain ⟨u₁, ⟨R₁, hR₁⟩, hu₁, hd₁⟩ := capacity_attained a
  obtain ⟨u₂, ⟨R₂, hR₂⟩, hu₂, hd₂⟩ := capacity_attained b
  let R : ℤ := max R₁ R₂
  have h1 : RotorDual.InBox R u₁ := RotorDual.in_larger hR₁ (le_max_left _ _)
  have h2 : RotorDual.InBox R u₂ := RotorDual.in_larger hR₂ (le_max_right _ _)
  let wm : Pt → ℤ := fun p => (u₁ p + u₂ p) / 2
  let wp : Pt → ℤ := fun p => (u₁ p + u₂ p + 1) / 2
  have hwm : RotorDual.InBox R wm := fun p hp => by simp [wm, h1 p hp, h2 p hp]
  have hwp : RotorDual.InBox R wp := fun p hp => by simp [wp, h1 p hp, h2 p hp]
  have hsum : RotorDual.dirichlet wm + RotorDual.dirichlet wp ≤
      RotorDual.dirichlet u₁ + RotorDual.dirichlet u₂ := by
    rw [RotorDual.dirichlet_eq hwm, RotorDual.dirichlet_eq hwp,
        RotorDual.dirichlet_eq h1, RotorDual.dirichlet_eq h2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨flag, x, y⟩ _ => ?_
    cases flag <;> simp only [RotorDual.grad, wm, wp]
    · exact int_parallelogram _ _ _ _
    · exact int_parallelogram _ _ _ _
  have hm := capacity_le ⟨R, hwm⟩
  have hp := capacity_le ⟨R, hwp⟩
  have hvm : wm (0, 1) = (a + b) / 2 := by simp [wm, hu₁, hu₂]
  have hvp : wp (0, 1) = (a + b + 1) / 2 := by simp [wp, hu₁, hu₂]
  rw [hvm] at hm; rw [hvp] at hp
  omega

/-- Discrete convexity of `Phi`: `2 * Phi k ≤ Phi (k - 1) + Phi (k + 1)` for all `k : ℤ`. -/
theorem capacity_convex (k : ℤ) : 2 * Phi k ≤ Phi (k - 1) + Phi (k + 1) := by
  have h := capacity_midpoint_convex (k - 1) (k + 1)
  have e1 : (k - 1 + (k + 1)) / 2 = k := by omega
  have e2 : (k - 1 + (k + 1) + 1) / 2 = k := by omega
  rw [e1, e2] at h; omega

/-- Monotonicity of first differences `Phi (k + 1) - Phi k`. -/
theorem capacity_slope_mono : Monotone (fun k : ℤ => (Phi (k + 1) : ℤ) - (Phi k : ℤ)) := by
  intro a b hab
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
  have hb : b = a + (d : ℤ) := by omega
  subst hb
  induction d with
  | zero => simp
  | succ m ih =>
    have hstep := capacity_convex (a + (m : ℤ) + 1)
    have h1 : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by push_cast; ring
    have h2 : a + (m : ℤ) + 1 - 1 = a + (m : ℤ) := by omega
    rw [h2] at hstep
    rw [h1]
    dsimp only at ih ⊢
    omega

lemma capacity_slope_pos (k : ℕ) : 1 ≤ (Phi ((k : ℤ) + 1) : ℤ) - (Phi (k : ℤ) : ℤ) := by
  have hmono := capacity_slope_mono (show (0 : ℤ) ≤ (k : ℤ) by omega)
  have h0 : (1 : ℤ) ≤ (Phi 1 : ℤ) - (Phi 0 : ℤ) := by
    have := Phi_one_ge_one; rw [Phi_zero]; omega
  simpa using h0.trans hmono

/-- Exact discrete Legendre duality: `E n - n ≥ 2nk - Phi k` for all `k`, with equality
and `dirichlet u = Phi (u (0, 1))` at every `RotorDual.best n u`. -/
theorem legendre_le (n : ℕ) (k : ℤ) : 2 * (n : ℤ) * k - (Phi k : ℤ) ≤ RotorDual.E n - n := by
  obtain ⟨u, hu, hu0, hdir⟩ := capacity_attained k
  have hw := RotorDual.weak n hu
  unfold RotorDual.objective at hw
  rw [hu0, hdir] at hw
  exact hw

theorem legendre_attained {n : ℕ} {u : Pt → ℤ} (hb : RotorDual.best n u) :
    RotorDual.dirichlet u = (Phi (u (0, 1)) : ℤ) ∧
    RotorDual.E n - n = 2 * (n : ℤ) * u (0, 1) - (Phi (u (0, 1)) : ℤ) ∧
    (Phi (u (0, 1)) : ℤ) - (Phi (u (0, 1) - 1) : ℤ) ≤ 2 * (n : ℤ) ∧
    2 * (n : ℤ) ≤ (Phi (u (0, 1) + 1) : ℤ) - (Phi (u (0, 1)) : ℤ) := by
  have hatt := RotorDual.attained hb
  unfold RotorDual.objective at hatt
  have hle := capacity_le hb.1
  have hleg := legendre_le n (u (0, 1))
  have hdir : RotorDual.dirichlet u = (Phi (u (0, 1)) : ℤ) := by omega
  have heq : RotorDual.E n - n = 2 * (n : ℤ) * u (0, 1) - (Phi (u (0, 1)) : ℤ) := by omega
  have hm := legendre_le n (u (0, 1) - 1)
  have hp := legendre_le n (u (0, 1) + 1)
  exact ⟨hdir, heq, by linarith, by linarith⟩

/-- Strict slope bracket forces `u(0,1) ≤ k` when `2n < Phi(k+1) - Phi(k)`. -/
lemma opt_le_of_lt_slope {n : ℕ} {k : ℤ} {u : Pt → ℤ} (hb : RotorDual.best n u)
    (hlt : 2 * (n : ℤ) < (Phi (k + 1) : ℤ) - (Phi k : ℤ)) : u (0, 1) ≤ k := by
  by_contra hgt
  push Not at hgt
  have h1 := (legendre_attained hb).2.2.1
  have hmono := capacity_slope_mono (show k ≤ u (0, 1) - 1 by omega)
  dsimp only at hmono
  have heq : u (0, 1) - 1 + 1 = u (0, 1) := by omega
  rw [heq] at hmono
  omega

/-- Strict slope bracket forces `k + 1 ≤ u(0,1)` when `Phi(k+1) - Phi(k) < 2n`. -/
lemma opt_ge_of_gt_slope {n : ℕ} {k : ℤ} {u : Pt → ℤ} (hb : RotorDual.best n u)
    (hgt : (Phi (k + 1) : ℤ) - (Phi k : ℤ) < 2 * (n : ℤ)) : k + 1 ≤ u (0, 1) := by
  by_contra hlt
  push Not at hlt
  have h2 := (legendre_attained hb).2.2.2
  have hmono := capacity_slope_mono (show u (0, 1) ≤ k by omega)
  dsimp only at hmono
  omega

lemma q0_pos : 0 < q 0 := by
  have hq : q 0 = Ginf (0, 1) := by rw [Ginf_row1]; simp [q, lam]
  rw [hq]; unfold Ginf; dsimp only; rw [if_neg (by omega)]
  apply mul_pos (by positivity)
  have hcont : Continuous (fun t => (lam t) ^ (1 : ℤ).toNat * Real.cos (((0 : ℤ) : ℝ) * t)) := by
    unfold lam; fun_prop
  have hpos_pt : 0 < (lam 0) ^ (1 : ℤ).toNat * Real.cos (((0 : ℤ) : ℝ) * 0) := by
    simp only [show (1 : ℤ).toNat = 1 by rfl, pow_one, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact (lam_bounds 0).1
  have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ (lam t) ^ (1 : ℤ).toNat * Real.cos (((0 : ℤ) : ℝ) * t) := by
    intro t _
    simp only [show (1 : ℤ).toNat = 1 by rfl, pow_one, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact (lam_bounds t).1.le
  exact intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn hnn ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le, hpos_pt⟩

lemma q0_le_one : q 0 ≤ 1 := by
  have hq : q 0 = Ginf (0, 1) := by rw [Ginf_row1]; simp [q, lam]
  rw [hq]; unfold Ginf; rw [if_neg (by omega)]
  have hle : ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (1 : ℤ).toNat * Real.cos ((0 : ℤ) * t) ≤ Real.pi := by
    calc _ ≤ ∫ _t in (0 : ℝ)..Real.pi, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on Real.pi_pos.le
            ((by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _)
            intervalIntegrable_const
          intro t _
          simp only [show (1 : ℤ).toNat = 1 by rfl, pow_one, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
          exact (lam_bounds t).2
      _ = Real.pi := by simp
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- **Exact equivalence**: bounded discrepancy at zero holds iff the 1D discrete integer
capacity slope `Phi(k+1) - Phi(k)` stays within `O(1)` of `(2k + 1) / q(0)`. -/
theorem capacity_slope_iff :
    (∃ B : ℝ, ∀ n : ℕ, |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ B) ↔
    (∃ B : ℝ, ∀ k : ℕ, |((Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ)) - (2 * (k : ℝ) + 1) / q 0| ≤ B) := by
  have hq0 : 0 < q 0 := q0_pos
  have hq1 : q 0 ≤ 1 := q0_le_one
  constructor
  · rintro ⟨B, hB⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    refine ⟨(2 * B + 3) / q 0 + 3, fun k => ?_⟩
    set D : ℤ := (Phi ((k : ℤ) + 1) : ℤ) - (Phi (k : ℤ) : ℤ)
    have hD1 : 1 ≤ D := capacity_slope_pos k
    let n1 : ℕ := ((D - 1) / 2).toNat
    let n2 : ℕ := (D / 2 + 1).toNat
    have hn1_lt : 2 * (n1 : ℤ) < D := by dsimp [n1]; omega
    have hn1_ge : D - 2 ≤ 2 * (n1 : ℤ) := by dsimp [n1]; omega
    have hn2_gt : D < 2 * (n2 : ℤ) := by dsimp [n2]; omega
    have hn2_le : 2 * (n2 : ℤ) ≤ D + 2 := by dsimp [n2]; omega
    obtain ⟨u1, hu1⟩ := RotorDual.exists_best n1
    obtain ⟨u2, hu2⟩ := RotorDual.exists_best n2
    have h1 := opt_le_of_lt_slope hu1 hn1_lt
    have h2 := opt_ge_of_gt_slope hu2 hn2_gt
    have hc1 : (c n1 0 : ℤ) ≤ (k : ℤ) + 1 := by
      rcases RotorDual.read_all hu1 0 with h | h <;> omega
    have hc2 : (k : ℤ) + 1 ≤ (c n2 0 : ℤ) := by
      rcases RotorDual.read_all hu2 0 with h | h <;> omega
    have hb1 := (abs_le.mp (hB n1)).1
    have hb2 := (abs_le.mp (hB n2)).2
    have hc1R : (c n1 0 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hc1
    have hc2R : (k : ℝ) + 1 ≤ (c n2 0 : ℝ) := by exact_mod_cast hc2
    have hn1R : (D : ℝ) - 2 ≤ 2 * (n1 : ℝ) := by exact_mod_cast hn1_ge
    have hn2R : 2 * (n2 : ℝ) ≤ (D : ℝ) + 2 := by exact_mod_cast hn2_le
    have hDR : (D : ℝ) = (Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ) := by dsimp [D]; push_cast; rfl
    rw [← hDR, abs_le]
    constructor
    · -- Lower bound on `D` from `n2`
      have hlo : (k : ℝ) + 1 - B ≤ ((D : ℝ) / 2 + 1) * q 0 := by nlinarith
      have hmul : ((2 * (k : ℝ) + 1) - (2 * B + 3)) ≤ ((D : ℝ) + 3) * q 0 := by nlinarith
      have hdiv : ((2 * (k : ℝ) + 1) - (2 * B + 3)) / q 0 ≤ (D : ℝ) + 3 :=
        (div_le_iff₀ hq0).mpr hmul
      have hsplit : ((2 * (k : ℝ) + 1) - (2 * B + 3)) / q 0 =
          (2 * (k : ℝ) + 1) / q 0 - (2 * B + 3) / q 0 := sub_div _ _ _
      linarith
    · -- Upper bound on `D` from `n1`
      have hhi : ((D : ℝ) / 2 - 1) * q 0 ≤ (k : ℝ) + 1 + B := by nlinarith
      have hmul : ((D : ℝ) - 3) * q 0 ≤ (2 * (k : ℝ) + 1) + (2 * B + 3) := by nlinarith
      have hdiv : (D : ℝ) - 3 ≤ ((2 * (k : ℝ) + 1) + (2 * B + 3)) / q 0 :=
        (le_div_iff₀ hq0).mpr hmul
      have hsplit : ((2 * (k : ℝ) + 1) + (2 * B + 3)) / q 0 =
          (2 * (k : ℝ) + 1) / q 0 + (2 * B + 3) / q 0 := add_div _ _ _
      linarith
  · rintro ⟨B, hB⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    refine ⟨B + 3, fun n => ?_⟩
    obtain ⟨u, hu⟩ := RotorDual.exists_best n
    obtain ⟨_, _, hlo, hhi⟩ := legendre_attained hu
    have hread := RotorDual.read_all hu 0
    have hu_nn : 0 ≤ u (0, 1) := by
      have h1 : (Phi (u (0, 1)) : ℤ) - (Phi (u (0, 1) - 1) : ℤ) ≤ 2 * (n : ℤ) := hlo
      by_cases hneg : u (0, 1) < 0
      · exfalso
        -- `c n 0 ≥ 0`, so `u (0, 1) ≥ -1`; if `u (0, 1) = -1`, then `c n 0 = 0`, contradicting `Phi(-1) > 0`
        have hc0 : (0 : ℤ) ≤ (c n 0 : ℤ) := Int.natCast_nonneg _
        have hu_m1 : u (0, 1) = -1 := by rcases hread with h | h <;> omega
        have hzero := legendre_le n 0
        have heq := (legendre_attained hu).2.1
        rw [Phi_zero] at hzero
        have hPhi_neg : 0 ≤ (Phi (-1) : ℤ) := Int.natCast_nonneg _
        have hPhi_pos : 1 ≤ (Phi (-1) : ℤ) := by
          obtain ⟨v, ⟨R, hR⟩, hv1, hdir⟩ := capacity_attained (-1)
          have hR' : RotorDual.InBox (max R 2) v := RotorDual.in_larger hR (le_max_left _ _)
          have h00 : v (0, 0) = 0 := hR' (0, 0) (by simp [RotorDual.verts])
          have he : ((true, (-1 : ℤ), (0 : ℤ)) : Edge) ∈ RotorDual.edges (max R 2) := by
            simp only [RotorDual.edges, RotorDual.hedges, mem_union, mem_product, mem_singleton, mem_Icc, true_and]; left; omega
          have hle : (RotorDual.grad v (true, -1, 0)) ^ 2 ≤ RotorDual.dirichlet v := by
            rw [RotorDual.dirichlet_eq hR']
            exact Finset.single_le_sum (f := fun e => (RotorDual.grad v e) ^ 2) (fun _ _ => sq_nonneg _) he
          have hgrad : RotorDual.grad v (true, -1, 0) = -1 := by simp [RotorDual.grad, hv1, h00]
          rw [hgrad] at hle; omega
        rw [hu_m1] at heq
        omega
      · omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hu_nn
    have hk_eq : u (0, 1) = (k : ℤ) := hk
    rw [hk_eq] at hlo hhi
    have hreadR : |(c n 0 : ℝ) - (k : ℝ)| ≤ 1 := by
      rw [abs_le]; rcases hread with h | h <;> (rw [hk_eq] at h; have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; constructor <;> linarith)
    have hhiR : 2 * (n : ℝ) ≤ (Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ) := by exact_mod_cast hhi
    have hBk := abs_le.mp (hB k)
    have hupper : (n : ℝ) * q 0 - (k : ℝ) ≤ (1 + B * q 0) / 2 := by
      have h1 : 2 * (n : ℝ) ≤ (2 * (k : ℝ) + 1) / q 0 + B := by linarith
      have h2 : 2 * (n : ℝ) * q 0 ≤ ((2 * (k : ℝ) + 1) / q 0 + B) * q 0 :=
        mul_le_mul_of_nonneg_right h1 hq0.le
      have h3 : ((2 * (k : ℝ) + 1) / q 0 + B) * q 0 = 2 * (k : ℝ) + 1 + B * q 0 := by
        field_simp [hq0.ne']
      linarith
    have hlower : (k : ℝ) - (n : ℝ) * q 0 ≤ (1 + B * q 0) / 2 := by
      by_cases hk0 : k = 0
      · subst hk0; simp; nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        let j : ℕ := k - 1
        have hj1 : ((j : ℤ) + 1) = (k : ℤ) := by dsimp [j]; omega
        have hj0 : (j : ℤ) = (k : ℤ) - 1 := by dsimp [j]; omega
        have hloR : (Phi ((j : ℤ) + 1) : ℝ) - (Phi (j : ℤ) : ℝ) ≤ 2 * (n : ℝ) := by
          rw [hj1, hj0]; exact_mod_cast hlo
        have hBj := abs_le.mp (hB j)
        have h1 : (2 * (j : ℝ) + 1) / q 0 - B ≤ 2 * (n : ℝ) := by linarith
        have h2 : ((2 * (j : ℝ) + 1) / q 0 - B) * q 0 ≤ 2 * (n : ℝ) * q 0 :=
          mul_le_mul_of_nonneg_right h1 hq0.le
        have h3 : ((2 * (j : ℝ) + 1) / q 0 - B) * q 0 = 2 * (j : ℝ) + 1 - B * q 0 := by
          field_simp [hq0.ne']
        have hjR : (j : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by dsimp [j]; omega : j + 1 = k)
        linarith
    have htri : |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ |(c n 0 : ℝ) - (k : ℝ)| + |(k : ℝ) - (n : ℝ) * q 0| := by
      have hid : (c n 0 : ℝ) - (n : ℝ) * q 0 = ((c n 0 : ℝ) - (k : ℝ)) + ((k : ℝ) - (n : ℝ) * q 0) := by ring
      rw [hid]; exact abs_add_le _ _
    have hkn : |(k : ℝ) - (n : ℝ) * q 0| ≤ (1 + B * q 0) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith

/-- Unconditional `O(log k)` bound on the discrete integer capacity slope `Phi(k+1) - Phi(k)`. -/
theorem capacity_slope_log :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      |((Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ)) - (2 * (k : ℝ) + 1) / q 0| ≤
      C * Real.log ((k : ℝ) + 2) := by
  obtain ⟨C0, hC0, hlog⟩ := log_bound_zero
  have hq0 : 0 < q 0 := q0_pos
  have hq1 : q 0 ≤ 1 := q0_le_one
  -- Coarse linear bound `n2 ≤ C_lin * (k + 2)` from `log_bound_zero` + `log x ≤ x / 4 + ...`
  -- Even simpler: pick `n1, n2` as above; note `c n1 0 ≤ k + 1` and `n1 * q 0 - C0 * log(n1 + 2) ≤ k + 1`.
  -- From `Real.log x ≤ 2 * sqrt x` we get `n1 ≤ (k + 2) * M` for an explicit constant `M`.
  have hlog_sublin : ∀ x : ℝ, 0 < x → Real.log x ≤ (q 0 / (4 * C0)) * x + (4 * C0 / q 0) := by
    intro x hx
    set α : ℝ := q 0 / (4 * C0)
    have hα : 0 < α := by positivity
    have h1 : Real.log (α * x) ≤ α * x := (Real.log_le_sub_one_of_pos (mul_pos hα hx)).trans (by linarith)
    have h2 : Real.log (α * x) = Real.log α + Real.log x := Real.log_mul hα.ne' hx.ne'
    have h3 : -Real.log α = Real.log (1 / α) := by rw [one_div, Real.log_inv]
    have h4 : Real.log (1 / α) ≤ 1 / α := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h5 : 1 / α = 4 * C0 / q 0 := by dsimp [α]; field_simp [hq0.ne', hC0.ne']
    linarith
  set A : ℝ := 4 / q 0 + 16 * C0 ^ 2 / q 0 ^ 2 + 10
  have hA_pos : 0 < A := by positivity
  have hlogA_nn : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  refine ⟨(6 * C0 + 12) / q 0 + (4 * C0 / q 0) * Real.log (A + 1) + 10, by positivity, fun k => ?_⟩
  set D : ℤ := (Phi ((k : ℤ) + 1) : ℤ) - (Phi (k : ℤ) : ℤ)
  have hD1 : 1 ≤ D := capacity_slope_pos k
  let n1 : ℕ := ((D - 1) / 2).toNat
  let n2 : ℕ := (D / 2 + 1).toNat
  have hn1_lt : 2 * (n1 : ℤ) < D := by dsimp [n1]; omega
  have hn1_ge : D - 2 ≤ 2 * (n1 : ℤ) := by dsimp [n1]; omega
  have hn2_gt : D < 2 * (n2 : ℤ) := by dsimp [n2]; omega
  have hn2_le : 2 * (n2 : ℤ) ≤ D + 2 := by dsimp [n2]; omega
  obtain ⟨u1, hu1⟩ := RotorDual.exists_best n1
  obtain ⟨u2, hu2⟩ := RotorDual.exists_best n2
  have hc1 : (c n1 0 : ℤ) ≤ (k : ℤ) + 1 := by
    have h1 := opt_le_of_lt_slope hu1 hn1_lt
    rcases RotorDual.read_all hu1 0 with h | h <;> omega
  have hc2 : (k : ℤ) + 1 ≤ (c n2 0 : ℤ) := by
    have h2 := opt_ge_of_gt_slope hu2 hn2_gt
    rcases RotorDual.read_all hu2 0 with h | h <;> omega
  have hb1 := (abs_le.mp (hlog n1)).1
  have hb2 := (abs_le.mp (hlog n2)).2
  have hc1R : (c n1 0 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hc1
  have hc2R : (k : ℝ) + 1 ≤ (c n2 0 : ℝ) := by exact_mod_cast hc2
  have hn1R : (D : ℝ) - 2 ≤ 2 * (n1 : ℝ) := by exact_mod_cast hn1_ge
  have hn2R : 2 * (n2 : ℝ) ≤ (D : ℝ) + 2 := by exact_mod_cast hn2_le
  have hn2_le_n1 : (n2 : ℝ) ≤ (n1 : ℝ) + 2 := by exact_mod_cast (by dsimp [n1, n2]; omega : n2 ≤ n1 + 2)
  -- Linear upper bound on `n1 + 2` and `n2 + 2` in terms of `k + 2`:
  have hn1_lin : (n1 : ℝ) + 2 ≤ A * ((k : ℝ) + 2) := by
    have hl := hlog_sublin ((n1 : ℝ) + 2) (by positivity)
    have hmul : C0 * Real.log ((n1 : ℝ) + 2) ≤ (q 0 / 4) * ((n1 : ℝ) + 2) + 4 * C0 ^ 2 / q 0 := by
      have h1 := mul_le_mul_of_nonneg_left hl hC0.le
      have h2 : C0 * (q 0 / (4 * C0) * ((n1 : ℝ) + 2) + 4 * C0 / q 0) =
          (q 0 / 4) * ((n1 : ℝ) + 2) + 4 * C0 ^ 2 / q 0 := by field_simp [hC0.ne', hq0.ne']
      linarith
    have h3 : (3 * q 0 / 4) * ((n1 : ℝ) + 2) ≤ (k : ℝ) + 1 + 2 * q 0 + 4 * C0 ^ 2 / q 0 := by linarith
    have h4 : (n1 : ℝ) + 2 ≤ ((k : ℝ) + 1 + 2 * q 0 + 4 * C0 ^ 2 / q 0) / (3 * q 0 / 4) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h5 : ((k : ℝ) + 1 + 2 * q 0 + 4 * C0 ^ 2 / q 0) / (3 * q 0 / 4) ≤ A * ((k : ℝ) + 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hA_mul : A * (3 * q 0 / 4) = 3 + 12 * C0 ^ 2 / q 0 + 15 * q 0 / 2 := by
        dsimp [A]; field_simp [hq0.ne']; ring
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hC_pos : 0 < 4 * C0 ^ 2 / q 0 := by positivity
      have h3C : 12 * C0 ^ 2 / q 0 = 3 * (4 * C0 ^ 2 / q 0) := by ring
      calc (k : ℝ) + 1 + 2 * q 0 + 4 * C0 ^ 2 / q 0
          ≤ (3 + 12 * C0 ^ 2 / q 0 + 15 * q 0 / 2) * ((k : ℝ) + 2) := by
            rw [h3C]; nlinarith only [hk0, hq0, hC_pos]
        _ = A * ((k : ℝ) + 2) * (3 * q 0 / 4) := by rw [← hA_mul]; ring
    exact h4.trans h5
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hn2_lin : (n2 : ℝ) + 2 ≤ (A + 1) * ((k : ℝ) + 2) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    nlinarith only [hn1_lin, hn2_le_n1, hk2]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_n2 : Real.log ((n2 : ℝ) + 2) ≤ Real.log (A + 1) + Real.log ((k : ℝ) + 2) := by
    calc Real.log ((n2 : ℝ) + 2)
        ≤ Real.log ((A + 1) * ((k : ℝ) + 2)) := Real.log_le_log (by positivity) hn2_lin
      _ = Real.log (A + 1) + Real.log ((k : ℝ) + 2) := Real.log_mul (by positivity) (by positivity)
  have hlog_n1 : Real.log ((n1 : ℝ) + 2) ≤ Real.log (A + 1) + Real.log ((k : ℝ) + 2) := by
    calc Real.log ((n1 : ℝ) + 2)
        ≤ Real.log ((A + 1) * ((k : ℝ) + 2)) :=
          Real.log_le_log (by positivity) (hn1_lin.trans (by nlinarith only [hk0]))
      _ = Real.log (A + 1) + Real.log ((k : ℝ) + 2) := Real.log_mul (by positivity) (by positivity)
  have hDR : (D : ℝ) = (Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ) := by dsimp [D]; push_cast; rfl
  set B_eff : ℝ := C0 * (Real.log (A + 1) + Real.log ((k : ℝ) + 2))
  have hb1' : (n1 : ℝ) * q 0 - B_eff ≤ (c n1 0 : ℝ) := by dsimp [B_eff]; nlinarith only [hb1, hlog_n1, hC0]
  have hb2' : (c n2 0 : ℝ) ≤ (n2 : ℝ) * q 0 + B_eff := by dsimp [B_eff]; nlinarith only [hb2, hlog_n2, hC0]
  have hB_bound : (2 * B_eff + 3) / q 0 + 3 ≤
      ((6 * C0 + 12) / q 0 + (4 * C0 / q 0) * Real.log (A + 1) + 10) * Real.log ((k : ℝ) + 2) := by
    have hsplit : (2 * B_eff + 3) / q 0 =
        (2 * C0 / q 0) * Real.log (A + 1) + (2 * C0 / q 0) * Real.log ((k : ℝ) + 2) + 3 / q 0 := by
      dsimp [B_eff]; ring
    rw [hsplit]
    have h1 : (2 * C0 / q 0) * Real.log (A + 1) ≤ (4 * C0 / q 0) * Real.log (A + 1) * Real.log ((k : ℝ) + 2) := by
      have hnn : 0 ≤ (2 * C0 / q 0) * Real.log (A + 1) := by positivity
      have heq : (4 * C0 / q 0) * Real.log (A + 1) * Real.log ((k : ℝ) + 2) =
          ((2 * C0 / q 0) * Real.log (A + 1)) * (2 * Real.log ((k : ℝ) + 2)) := by ring
      rw [heq]; nlinarith only [hlog_ge, hnn]
    have h2 : 3 / q 0 ≤ (6 / q 0) * Real.log ((k : ℝ) + 2) := by
      have hnn : 0 ≤ 3 / q 0 := by positivity
      have heq : (6 / q 0) * Real.log ((k : ℝ) + 2) = (3 / q 0) * (2 * Real.log ((k : ℝ) + 2)) := by ring
      rw [heq]; nlinarith only [hlog_ge, hnn]
    have h3 : (3 : ℝ) ≤ 10 * Real.log ((k : ℝ) + 2) := by linarith only [hlog_ge]
    have h4 : (2 * C0 / q 0) * Real.log ((k : ℝ) + 2) ≤ (6 * C0 / q 0) * Real.log ((k : ℝ) + 2) := by
      have hnn : 0 ≤ (C0 / q 0) * Real.log ((k : ℝ) + 2) := by positivity
      have heq : (6 * C0 / q 0) * Real.log ((k : ℝ) + 2) - (2 * C0 / q 0) * Real.log ((k : ℝ) + 2) =
          4 * ((C0 / q 0) * Real.log ((k : ℝ) + 2)) := by ring
      linarith only [heq, hnn]
    have h6 : 0 ≤ (6 / q 0) * Real.log ((k : ℝ) + 2) := by positivity
    have hbig : ((6 * C0 + 12) / q 0 + (4 * C0 / q 0) * Real.log (A + 1) + 10) * Real.log ((k : ℝ) + 2) =
        (6 * C0 / q 0) * Real.log ((k : ℝ) + 2) + (6 / q 0) * Real.log ((k : ℝ) + 2) +
        (6 / q 0) * Real.log ((k : ℝ) + 2) + (4 * C0 / q 0) * Real.log (A + 1) * Real.log ((k : ℝ) + 2) +
        10 * Real.log ((k : ℝ) + 2) := by ring
    linarith only [h1, h2, h3, h4, h6, hbig]
  rw [← hDR, abs_le]
  constructor
  · have hlo : (k : ℝ) + 1 - B_eff ≤ ((D : ℝ) / 2 + 1) * q 0 := by nlinarith only [hc2R, hb2', hn2R, hq0]
    have hmul : (2 * (k : ℝ) + 1) - (2 * B_eff + 3) ≤ ((D : ℝ) + 3) * q 0 := by nlinarith only [hlo, hq0, hq1]
    have hdiv : ((2 * (k : ℝ) + 1) - (2 * B_eff + 3)) / q 0 ≤ (D : ℝ) + 3 := (div_le_iff₀ hq0).mpr hmul
    rw [sub_div] at hdiv; linarith only [hdiv, hB_bound]
  · have hhi : ((D : ℝ) / 2 - 1) * q 0 ≤ (k : ℝ) + 1 + B_eff := by nlinarith only [hc1R, hb1', hn1R, hq0]
    have hmul : ((D : ℝ) - 3) * q 0 ≤ (2 * (k : ℝ) + 1) + (2 * B_eff + 3) := by nlinarith only [hhi, hq0, hq1]
    have hdiv : (D : ℝ) - 3 ≤ ((2 * (k : ℝ) + 1) + (2 * B_eff + 3)) / q 0 := (le_div_iff₀ hq0).mpr hmul
    rw [add_div] at hdiv; linarith only [hdiv, hB_bound]

/-- **Unconditional `O(1)` Cesàro discrepancy bound**: the time-averaged discrepancy
`(1 / N) * ∑_{j < N} (c(j, 0) - j * q(0))` is uniformly bounded for all `N ≥ 1`,
showing that `c(n, 0) - n * q(0)` can never drift monotonically to `+∞` or `-∞`. -/
theorem cesaro_discrepancy_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0)) / (N : ℝ)| ≤ B := by
  obtain ⟨C, hC, hlog⟩ := log_bound_zero
  refine ⟨10310 + C, by positivity, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdef := energyDeficit_two_sided hN
  have hint := RotorDual.integral N
  -- `E N = ∑ j < N, (2 * c j 0 + 1 - 2 * posMark (a (j + 1)))`
  -- Since `0 ≤ posMark ≤ 1`, `∑ (2 * c j 0 - 1) ≤ E N ≤ ∑ (2 * c j 0 + 1)`, so
  -- `2 * ∑ c j 0 - N ≤ E N ≤ 2 * ∑ c j 0 + N`.
  have hE_lo : 2 * (∑ j ∈ range N, (c j 0 : ℝ)) - (N : ℝ) ≤ (RotorDual.E N : ℝ) := by
    have hpm_le : ∑ j ∈ range N, RotorDual.posMark (a (j + 1)) ≤ (N : ℤ) := by
      calc ∑ j ∈ range N, RotorDual.posMark (a (j + 1))
          ≤ ∑ _j ∈ range N, (1 : ℤ) := Finset.sum_le_sum fun j _ => by unfold RotorDual.posMark; split_ifs <;> omega
        _ = (N : ℤ) := by simp
    have hZ : 2 * (∑ j ∈ range N, (c j 0 : ℤ)) - (N : ℤ) ≤ RotorDual.E N := by rw [hint]; omega
    have hR : ((2 * (∑ j ∈ range N, (c j 0 : ℤ)) - (N : ℤ) : ℤ) : ℝ) ≤ (RotorDual.E N : ℝ) := by exact_mod_cast hZ
    simpa [Int.cast_sum] using hR
  have hE_hi : (RotorDual.E N : ℝ) ≤ 2 * (∑ j ∈ range N, (c j 0 : ℝ)) + (N : ℝ) := by
    have hpm_nn : (0 : ℤ) ≤ ∑ j ∈ range N, RotorDual.posMark (a (j + 1)) :=
      Finset.sum_nonneg fun j _ => by unfold RotorDual.posMark; split_ifs <;> omega
    have hZ : RotorDual.E N ≤ 2 * (∑ j ∈ range N, (c j 0 : ℤ)) + (N : ℤ) := by rw [hint]; omega
    have hR : (RotorDual.E N : ℝ) ≤ ((2 * (∑ j ∈ range N, (c j 0 : ℤ)) + (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
    simpa [Int.cast_sum] using hR
  have hsum_j : 2 * ∑ j ∈ range N, (j : ℝ) = (N : ℝ) ^ 2 - (N : ℝ) := by
    have hnat : 2 * ∑ j ∈ range N, j = N * (N - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two N
    have hR : 2 * ∑ j ∈ range N, (j : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
      have hcast : ((2 * ∑ j ∈ range N, j : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_sum] using hcast
    rw [hR, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]; ring
  have hq0 : 0 ≤ q 0 := q0_pos.le
  have hq1 : q 0 ≤ 1 := q0_le_one
  have hsum_diff : 2 * ∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0) =
      2 * (∑ j ∈ range N, (c j 0 : ℝ)) - ((N : ℝ) ^ 2 - (N : ℝ)) * q 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, ← mul_assoc, hsum_j]
  -- Combine `hdef` (`0 ≤ N^2*q0 - (E N - N) ≤ 20608 * N`) with `hE_lo` and `hE_hi`:
  have hhi_sum : 2 * ∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0) ≤ 3 * (N : ℝ) := by
    have h1 : (RotorDual.E N : ℝ) - (N : ℝ) ≤ (N : ℝ) ^ 2 * q 0 := by
      have := hdef.1; push_cast at this; linarith
    nlinarith
  have hlo_sum : -(20610 : ℝ) * (N : ℝ) ≤ 2 * ∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0) := by
    have h1 : (N : ℝ) ^ 2 * q 0 - ((RotorDual.E N : ℝ) - (N : ℝ)) ≤ 20608 * (N : ℝ) := by
      have := hdef.2; push_cast at this; linarith
    nlinarith
  rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos, abs_le]
  constructor <;> nlinarith

end RotorLog
end
