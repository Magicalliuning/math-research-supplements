import Capacity

/-!
# Exact parity and discrete curvature bounds `2 ≤ Δ²Φ(k) ≤ 8` for A402155 integer capacity

Building on `Capacity.lean`, we prove four exact pure-geometry theorems for the discrete
upper-half-plane integer capacity `Phi (k : ℤ) = min { ||∇u||₂² : u compact, u(0,1) = k }`:

1. `dirichlet_even` & `Phi_even`: `2 ∣ RotorDual.dirichlet u` for every compact integer
   potential `u`, hence `2 ∣ Phi k` for all `k : ℤ`.
2. `capacity_strict_convex`: `2 * Phi k + 2 ≤ Phi (k - 1) + Phi (k + 1)` for all `k : ℤ`
   (strict discrete convexity, driven by the exact deficit `2` on the boundary edge `((0,0),(0,1))`).
3. `capacity_curvature_le_eight`: `Phi (k - 1) + Phi (k + 1) ≤ 2 * Phi k + 8` for all `k : ℤ`
   (by ±1 single-site perturbation at `(0, 1)`).
4. `jumpTime_step_bounds` & `capacity_jumpTime_iff`: defining the exact integer jump times
   `jumpTime k := (Phi (k + 1) - Phi k) / 2`, we have `Phi (k + 1) - Phi k = 2 * jumpTime k`,
   `1 ≤ jumpTime k - jumpTime (k - 1) ≤ 4` for all `k : ℤ`, and `R1.H4` at zero is equivalent
   to `|jumpTime k - (k + 1/2) / q 0| = O(1)`.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Every product of consecutive integers is even, hence `2 ∣ t ^ 2 - t`. -/
private lemma two_dvd_sq_sub_self (t : ℤ) : (2 : ℤ) ∣ t ^ 2 - t := by
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 - k, by ring⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩

/-- Telescoping sum of differences on `Icc a b`: `∑ i ∈ Icc a b, (f (i + 1) - f i) = f (b + 1) - f a`. -/
private lemma sum_Icc_sub (f : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Icc a b, (f (i + 1) - f i) = f (b + 1) - f a := by
  have hgo : ∀ n : ℕ, ∑ i ∈ Icc a (a + (n : ℤ)), (f (i + 1) - f i) = f (a + (n : ℤ) + 1) - f a := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : Icc a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + ((m + 1 : ℕ) : ℤ)) (Icc a (a + (m : ℤ))) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have hnotmem : a + ((m + 1 : ℕ) : ℤ) ∉ Icc a (a + (m : ℤ)) := by
        simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      have heq : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by push_cast; ring
      rw [heq]; ring
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
  have hb : b = a + (n : ℤ) := by omega
  rw [hb]; exact hgo n

/-- If `f a = 0` and `f (b + 1) = 0`, then `∑ i ∈ Icc a b, (f (i + 1) - f i) ^ 2` is even. -/
private lemma two_dvd_sum_Icc_sq_diff (f : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b)
    (ha : f a = 0) (hb : f (b + 1) = 0) :
    (2 : ℤ) ∣ ∑ i ∈ Icc a b, (f (i + 1) - f i) ^ 2 := by
  have htel : ∑ i ∈ Icc a b, (f (i + 1) - f i) = 0 := by
    rw [sum_Icc_sub f hab, ha, hb, sub_self]
  have hdiff : (2 : ℤ) ∣ ∑ i ∈ Icc a b, ((f (i + 1) - f i) ^ 2 - (f (i + 1) - f i)) :=
    Finset.dvd_sum fun i _ => two_dvd_sq_sub_self _
  rw [Finset.sum_sub_distrib, htel, sub_zero] at hdiff
  exact hdiff

/-- Every compact integer potential on the upper half-plane has even Dirichlet energy. -/
theorem dirichlet_even {u : Pt → ℤ} (hu : RotorDual.Compact u) :
    (2 : ℤ) ∣ RotorDual.dirichlet u := by
  obtain ⟨R₀, hR₀⟩ := hu
  let R : ℤ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : RotorDual.InBox R u := RotorDual.in_larger hR₀ (le_max_left _ _)
  rw [RotorDual.dirichlet_eq hR, RotorDual.edges,
      Finset.sum_union (by rw [Finset.disjoint_left]; simp [RotorDual.hedges, RotorDual.vedges])]
  refine dvd_add ?_ ?_
  · -- Horizontal-dual (vertical-difference) edges: `(true, x, y)`, `x ∈ [-R, R-1]`, `y ∈ [0, R]`.
    have hrewrite : ∑ e ∈ RotorDual.hedges R, (RotorDual.grad u e) ^ 2 =
        ∑ x ∈ Icc (-R) (R - 1), ∑ y ∈ Icc (0 : ℤ) R, (u (x + 1, y + 1) - u (x + 1, y)) ^ 2 := by
      simp only [RotorDual.hedges, Finset.sum_product, Finset.sum_singleton, RotorDual.grad, if_true]
    rw [hrewrite]
    refine Finset.dvd_sum fun x _ => ?_
    have h0 : u (x + 1, 0) = 0 := hR (x + 1, 0) (by simp [RotorDual.verts])
    have htop : u (x + 1, R + 1) = 0 := hR (x + 1, R + 1) (by simp [RotorDual.verts])
    exact two_dvd_sum_Icc_sq_diff (fun y => u (x + 1, y)) (by omega) h0 htop
  · -- Vertical-dual (horizontal-difference) edges: `(false, x, y)`, `x ∈ [-R, R]`, `y ∈ [0, R-1]`.
    have hrewrite : ∑ e ∈ RotorDual.vedges R, (RotorDual.grad u e) ^ 2 =
        ∑ y ∈ Icc (0 : ℤ) (R - 1), ∑ x ∈ Icc (-R) R, (u (x + 1, y + 1) - u (x, y + 1)) ^ 2 := by
      simp only [RotorDual.vedges, Finset.sum_product, Finset.sum_singleton, RotorDual.grad,
        Bool.false_eq_true, if_false]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hrewrite]
    refine Finset.dvd_sum fun y _ => ?_
    have hleft : u (-R, y + 1) = 0 := hR (-R, y + 1) (by simp [RotorDual.verts])
    have hright : u (R + 1, y + 1) = 0 := hR (R + 1, y + 1) (by simp [RotorDual.verts])
    exact two_dvd_sum_Icc_sq_diff (fun x => u (x, y + 1)) (by omega) hleft hright

/-- The discrete integer capacity `Phi k` is even for every `k : ℤ`. -/
theorem Phi_even (k : ℤ) : 2 ∣ Phi k := by
  obtain ⟨u, hu, _, hdir⟩ := capacity_attained k
  have h2 : (2 : ℤ) ∣ (Phi k : ℤ) := hdir ▸ dirichlet_even hu
  exact Int.natCast_dvd_natCast.mp h2

/-- Strict discrete convexity of `Phi`: `2 * Phi k + 2 ≤ Phi (k - 1) + Phi (k + 1)` for all `k : ℤ`. -/
theorem capacity_strict_convex (k : ℤ) :
    2 * Phi k + 2 ≤ Phi (k - 1) + Phi (k + 1) := by
  obtain ⟨u₁, ⟨R₁, hR₁⟩, hu₁, hd₁⟩ := capacity_attained (k - 1)
  obtain ⟨u₂, ⟨R₂, hR₂⟩, hu₂, hd₂⟩ := capacity_attained (k + 1)
  let R : ℤ := max (max R₁ R₂) 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have h1 : RotorDual.InBox R u₁ := RotorDual.in_larger hR₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 : RotorDual.InBox R u₂ := RotorDual.in_larger hR₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  let wm : Pt → ℤ := fun p => (u₁ p + u₂ p) / 2
  let wp : Pt → ℤ := fun p => (u₁ p + u₂ p + 1) / 2
  have hwm : RotorDual.InBox R wm := fun p hp => by simp [wm, h1 p hp, h2 p hp]
  have hwp : RotorDual.InBox R wp := fun p hp => by simp [wp, h1 p hp, h2 p hp]
  let e₀ : Edge := (true, -1, 0)
  have he₀ : e₀ ∈ RotorDual.edges R := by
    simp only [e₀, RotorDual.edges, RotorDual.hedges, mem_union, mem_product, mem_singleton,
      mem_Icc, true_and]
    left; omega
  have h00_1 : u₁ (0, 0) = 0 := h1 (0, 0) (by simp [RotorDual.verts])
  have h00_2 : u₂ (0, 0) = 0 := h2 (0, 0) (by simp [RotorDual.verts])
  have hvm : wm (0, 1) = k := by simp [wm, hu₁, hu₂]; omega
  have hvp : wp (0, 1) = k := by simp [wp, hu₁, hu₂]; omega
  have h00_m : wm (0, 0) = 0 := hwm (0, 0) (by simp [RotorDual.verts])
  have h00_p : wp (0, 0) = 0 := hwp (0, 0) (by simp [RotorDual.verts])
  have hpar : ∀ x₁ x₂ y₁ y₂ : ℤ,
      ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) ^ 2 + ((x₁ + x₂ + 1) / 2 - (y₁ + y₂ + 1) / 2) ^ 2 ≤
      (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by
    intro x₁ x₂ y₁ y₂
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
  have hsum : RotorDual.dirichlet wm + RotorDual.dirichlet wp + 2 ≤
      RotorDual.dirichlet u₁ + RotorDual.dirichlet u₂ := by
    rw [RotorDual.dirichlet_eq hwm, RotorDual.dirichlet_eq hwp,
        RotorDual.dirichlet_eq h1, RotorDual.dirichlet_eq h2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsplitL := Finset.add_sum_erase (RotorDual.edges R)
      (fun e => (RotorDual.grad wm e) ^ 2 + (RotorDual.grad wp e) ^ 2) he₀
    have hsplitR := Finset.add_sum_erase (RotorDual.edges R)
      (fun e => (RotorDual.grad u₁ e) ^ 2 + (RotorDual.grad u₂ e) ^ 2) he₀
    have hrest : ∑ e ∈ (RotorDual.edges R).erase e₀,
          ((RotorDual.grad wm e) ^ 2 + (RotorDual.grad wp e) ^ 2) ≤
        ∑ e ∈ (RotorDual.edges R).erase e₀,
          ((RotorDual.grad u₁ e) ^ 2 + (RotorDual.grad u₂ e) ^ 2) := by
      refine Finset.sum_le_sum fun ⟨flag, x, y⟩ _ => ?_
      cases flag <;> simp only [RotorDual.grad, wm, wp]
      · exact hpar _ _ _ _
      · exact hpar _ _ _ _
    have hat0 : (RotorDual.grad wm e₀) ^ 2 + (RotorDual.grad wp e₀) ^ 2 + 2 =
        (RotorDual.grad u₁ e₀) ^ 2 + (RotorDual.grad u₂ e₀) ^ 2 := by
      simp only [e₀, RotorDual.grad, if_true]
      have hz : (-1 : ℤ) + 1 = 0 := by omega
      rw [hz, show (0 : ℤ) + 1 = 1 by rfl, hvm, hvp, hu₁, hu₂, h00_m, h00_p, h00_1, h00_2]
      ring
    linarith
  have hm := capacity_le ⟨R, hwm⟩
  have hp := capacity_le ⟨R, hwp⟩
  rw [hvm] at hm; rw [hvp] at hp
  omega

/-- Curvature upper bound: `Phi (k - 1) + Phi (k + 1) ≤ 2 * Phi k + 8` for all `k : ℤ`. -/
theorem capacity_curvature_le_eight (k : ℤ) :
    Phi (k - 1) + Phi (k + 1) ≤ 2 * Phi k + 8 := by
  obtain ⟨u, ⟨R₀, hR₀⟩, hu1, hdir⟩ := capacity_attained k
  let R : ℤ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR : RotorDual.InBox R u := RotorDual.in_larger hR₀ (le_max_left _ _)
  let up : Pt → ℤ := fun p => if p = (0, 1) then u p + 1 else u p
  let um : Pt → ℤ := fun p => if p = (0, 1) then u p - 1 else u p
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ RotorDual.verts R := by simp [RotorDual.verts]; omega
  have hup : RotorDual.InBox R up := fun p hp => by
    have hne : p ≠ (0, 1) := fun h => hp (h ▸ h01)
    simp [up, hne, hR p hp]
  have hum : RotorDual.InBox R um := fun p hp => by
    have hne : p ≠ (0, 1) := fun h => hp (h ▸ h01)
    simp [um, hne, hR p hp]
  let inc : Finset Edge := {(true, -1, 0), (true, -1, 1), (false, 0, 0), (false, -1, 0)}
  have hpt : ∀ e ∈ RotorDual.edges R,
      (RotorDual.grad up e) ^ 2 + (RotorDual.grad um e) ^ 2 ≤
      2 * (RotorDual.grad u e) ^ 2 + if e ∈ inc then 2 else 0 := by
    rintro ⟨flag, x, y⟩ _
    cases flag
    · simp only [RotorDual.grad, Bool.false_eq_true, if_false, up, um, inc, mem_insert,
        mem_singleton, Prod.mk.injEq, false_and, true_and, false_or]
      split_ifs <;> first | (exfalso; omega) | (ring_nf; omega)
    · simp only [RotorDual.grad, if_true, up, um, inc, mem_insert,
        mem_singleton, Prod.mk.injEq, true_and]
      split_ifs <;> first | (exfalso; omega) | (ring_nf; omega)
  have hinc_card : inc.card ≤ 4 := by
    have : inc.card = 4 := by decide
    omega
  have hsum : RotorDual.dirichlet up + RotorDual.dirichlet um ≤ 2 * RotorDual.dirichlet u + 8 := by
    rw [RotorDual.dirichlet_eq hup, RotorDual.dirichlet_eq hum, RotorDual.dirichlet_eq hR,
        ← Finset.sum_add_distrib]
    calc ∑ e ∈ RotorDual.edges R, ((RotorDual.grad up e) ^ 2 + (RotorDual.grad um e) ^ 2)
        ≤ ∑ e ∈ RotorDual.edges R, (2 * (RotorDual.grad u e) ^ 2 + if e ∈ inc then (2 : ℤ) else 0) :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ e ∈ RotorDual.edges R, (RotorDual.grad u e) ^ 2 +
          ∑ e ∈ RotorDual.edges R, (if e ∈ inc then (2 : ℤ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * ∑ e ∈ RotorDual.edges R, (RotorDual.grad u e) ^ 2 + 8 := by
          have hfilter : ∑ e ∈ RotorDual.edges R, (if e ∈ inc then (2 : ℤ) else 0) =
              ((RotorDual.edges R).filter (· ∈ inc)).card * 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hsub : ((RotorDual.edges R).filter (· ∈ inc)).card ≤ inc.card :=
            Finset.card_le_card fun e he => (Finset.mem_filter.mp he).2
          rw [hfilter]; omega
  have hp := capacity_le ⟨R, hup⟩
  have hm := capacity_le ⟨R, hum⟩
  have hvp : up (0, 1) = k + 1 := by simp [up, hu1]
  have hvm : um (0, 1) = k - 1 := by simp [um, hu1]
  rw [hvp] at hp; rw [hvm] at hm
  omega

/-- Exact integer jump time `n_k = (Phi (k + 1) - Phi k) / 2`. -/
def jumpTime (k : ℤ) : ℤ := ((Phi (k + 1) : ℤ) - (Phi k : ℤ)) / 2

/-- Because `Phi` is always even, `Phi (k + 1) - Phi k = 2 * jumpTime k` exactly. -/
theorem two_mul_jumpTime (k : ℤ) :
    2 * jumpTime k = (Phi (k + 1) : ℤ) - (Phi k : ℤ) := by
  obtain ⟨a, ha⟩ := Phi_even (k + 1)
  obtain ⟨b, hb⟩ := Phi_even k
  dsimp [jumpTime]; omega

/-- Exact jump-time gap bounds: consecutive jump times always advance by `1, 2, 3,` or `4`. -/
theorem jumpTime_step_bounds (k : ℤ) :
    1 ≤ jumpTime k - jumpTime (k - 1) ∧ jumpTime k - jumpTime (k - 1) ≤ 4 := by
  have h1 := two_mul_jumpTime k
  have h2 := two_mul_jumpTime (k - 1)
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub] at h2
  have hlo := capacity_strict_convex k
  have hhi := capacity_curvature_le_eight k
  omega

/-- Pure discrete-geometry equivalence in terms of integer jump times `jumpTime k`:
`R1.H4` at zero holds iff `|jumpTime k - (k + 1/2) / q 0|` is uniformly bounded. -/
theorem capacity_jumpTime_iff :
    (∃ B : ℝ, ∀ n : ℕ, |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ B) ↔
    (∃ B : ℝ, ∀ k : ℕ, |(jumpTime (k : ℤ) : ℝ) - ((k : ℝ) + 1 / 2) / q 0| ≤ B) := by
  rw [capacity_slope_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B / 2, fun k => ?_⟩
    have h2 : (Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ) = 2 * (jumpTime (k : ℤ) : ℝ) := by
      exact_mod_cast (two_mul_jumpTime (k : ℤ)).symm
    have hBk := hB k
    rw [h2] at hBk
    have heq : 2 * (jumpTime (k : ℤ) : ℝ) - (2 * (k : ℝ) + 1) / q 0 =
        2 * ((jumpTime (k : ℤ) : ℝ) - ((k : ℝ) + 1 / 2) / q 0) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hBk
    linarith
  · rintro ⟨B, hB⟩
    refine ⟨2 * B, fun k => ?_⟩
    have h2 : (Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ) = 2 * (jumpTime (k : ℤ) : ℝ) := by
      exact_mod_cast (two_mul_jumpTime (k : ℤ)).symm
    have hBk := hB k
    rw [h2]
    have heq : 2 * (jumpTime (k : ℤ) : ℝ) - (2 * (k : ℝ) + 1) / q 0 =
        2 * ((jumpTime (k : ℤ) : ℝ) - ((k : ℝ) + 1 / 2) / q 0) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

end RotorLog
end
