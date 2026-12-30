import Tauberian

/-!
# Exact m-fold bilinear lattice refinement, multi-scale capacity submultiplicativity,
# and local harmonic-replacement energy gap for A402155

We build on the zero-gap continuous convex relaxation `RelaxedCap.phi` to prove:
1. `refine m u`: exact `m`-fold bilinear lattice refinement operator on `ℤ × ℤ` mapping a coarse
   integer potential `u` to a real potential `B_m(u)` with `B_m(u)(m x, m y) = m * u(x, y)`
   (preserving all linear slopes `∇(B_m u) = ∇u` and fixing linear vertical profiles `c * y`).
2. `refine_vgrad` & `refine_hgrad`: exact convex-combination formulas for every fine vertical and
   horizontal edge gradient of `B_m(u)`.
3. `refine_phi_energy_le`: **zero-gap exact energy scaling inequality** via `phi_convex`:
       `∑ e ∈ edges (m * (R + 1)), phi (rgrad (refine m u) e) ≤ m^2 * dirichlet u`
   for every `m ≥ 1` and every `u` with `InBox R u` (`1 ≤ R`).
4. `relaxed_capacity_pt_exact` & `capacity_at_height_submult`: defining the pure discrete-geometry
   integer capacity `PhiPt p₀ k` of any upper half-plane point `p₀`, we prove exact multi-scale
   submultiplicativity
       `PhiPt (0, m) (m * k) ≤ m^2 * Phi k`  for all `m ≥ 1, k : ℤ`.
5. `local_harmonic_energy_gap`: for every `n : ℕ`, every optimal potential `u` (`RotorDual.best n u`),
   every box `R ≥ 1`, and any real potential `h` agreeing with `u` outside `box R` and satisfying
   `lap h v = if v = (0, 1) then n else 0` inside `box R`, the local Dirichlet energy deviation
   satisfies
       `∑ e ∈ edges (R + 1), (rgrad (fun p => (u p : ℝ) - h p) e)^2 ≤ ((R : ℝ) + 2)^2`.
-/

noncomputable section
namespace RotorLog
open Finset Real MeasureTheory OMA.S_oeis_a402155

/-- Exact `m`-fold bilinear lattice refinement `B_m(u)` satisfying `B_m(u)(m x, m y) = m * u(x, y)`. -/
def refine (m : ℕ) (u : Pt → ℤ) (p : Pt) : ℝ :=
  let x : ℤ := p.1 / (m : ℤ)
  let i : ℤ := p.1 % (m : ℤ)
  let y : ℤ := p.2 / (m : ℤ)
  let j : ℤ := p.2 % (m : ℤ)
  ((((m : ℤ) - i) * ((m : ℤ) - j) * u (x, y) +
    i * ((m : ℤ) - j) * u (x + 1, y) +
    ((m : ℤ) - i) * j * u (x, y + 1) +
    i * j * u (x + 1, y + 1) : ℤ) : ℝ) / (m : ℝ)

lemma refine_grid {m : ℕ} (hm : 1 ≤ m) (u : Pt → ℤ) (x y : ℤ) :
    refine m u ((m : ℤ) * x, (m : ℤ) * y) = (m : ℝ) * (u (x, y) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refine
  have hx1 : (m : ℤ) * x / (m : ℤ) = x := Int.mul_ediv_cancel_left x hmZ.ne'
  have hx2 : (m : ℤ) * x % (m : ℤ) = 0 := Int.mul_emod_right (m : ℤ) x
  have hy1 : (m : ℤ) * y / (m : ℤ) = y := Int.mul_ediv_cancel_left y hmZ.ne'
  have hy2 : (m : ℤ) * y % (m : ℤ) = 0 := Int.mul_emod_right (m : ℤ) y
  simp only [hx1, hx2, hy1, hy2, sub_zero, zero_mul, mul_zero, add_zero]
  push_cast
  field_simp [hm_pos.ne']

lemma refine_linear_y {m : ℕ} (hm : 1 ≤ m) (c : ℤ) (p : Pt) :
    refine m (fun q => c * q.2) p = (c : ℝ) * (p.2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refine; dsimp only
  set i : ℤ := p.1 % (m : ℤ)
  set y : ℤ := p.2 / (m : ℤ)
  set j : ℤ := p.2 % (m : ℤ)
  have hp2 : (m : ℤ) * y + j = p.2 := Int.mul_ediv_add_emod p.2 (m : ℤ)
  have hnum : (((m : ℤ) - i) * ((m : ℤ) - j) * (c * y) +
      i * ((m : ℤ) - j) * (c * y) +
      ((m : ℤ) - i) * j * (c * (y + 1)) +
      i * j * (c * (y + 1)) : ℤ) = (m : ℤ) * (c * p.2) := by
    rw [← hp2]; ring
  rw [hnum]; push_cast; field_simp [hm_pos.ne']

/-- Exact vertical edge difference of `refine m u`: convex combination of adjacent coarse vertical edges. -/
lemma refine_vdiff {m : ℕ} (hm : 1 ≤ m) (u : Pt → ℤ) (X Y : ℤ) :
    refine m u (X, Y + 1) - refine m u (X, Y) =
      (((m : ℤ) - X % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        ((u (X / (m : ℤ), Y / (m : ℤ) + 1) - u (X / (m : ℤ), Y / (m : ℤ)) : ℤ) : ℝ) +
      ((X % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        ((u (X / (m : ℤ) + 1, Y / (m : ℤ) + 1) - u (X / (m : ℤ) + 1, Y / (m : ℤ)) : ℤ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refine; dsimp only
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hY : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  by_cases hjtop : j + 1 = (m : ℤ)
  · have hdiv1 : (Y + 1) / (m : ℤ) = y + 1 := by
      have : Y + 1 = (m : ℤ) * (y + 1) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ hmZ.ne']
    have hmod1 : (Y + 1) % (m : ℤ) = 0 := by
      have : Y + 1 = (m : ℤ) * (y + 1) := by linarith
      rw [this, Int.mul_emod_right]
    rw [hdiv1, hmod1]
    have hjm : (m : ℤ) - j = 1 := by omega
    have hj_eq : j = (m : ℤ) - 1 := by omega
    rw [hjm, hj_eq]
    push_cast
    field_simp [hm_pos.ne']
    ring
  · have hjlt2 : j + 1 < (m : ℤ) := by omega
    have hdiv1 : (Y + 1) / (m : ℤ) = y := by
      have h1 : Y + 1 = (m : ℤ) * y + (j + 1) := by linarith
      rw [h1, Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hjlt2, add_zero]
    have hmod1 : (Y + 1) % (m : ℤ) = j + 1 := by
      have h1 : Y + 1 = (m : ℤ) * y + (j + 1) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hjlt2]
    rw [hdiv1, hmod1]
    push_cast
    field_simp [hm_pos.ne']
    ring

/-- Exact horizontal edge difference of `refine m u`: convex combination of adjacent coarse horizontal edges. -/
lemma refine_hdiff {m : ℕ} (hm : 1 ≤ m) (u : Pt → ℤ) (X Y : ℤ) :
    refine m u (X, Y) - refine m u (X + 1, Y) =
      (((m : ℤ) - Y % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        ((u (X / (m : ℤ), Y / (m : ℤ)) - u (X / (m : ℤ) + 1, Y / (m : ℤ)) : ℤ) : ℝ) +
      ((Y % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        ((u (X / (m : ℤ), Y / (m : ℤ) + 1) - u (X / (m : ℤ) + 1, Y / (m : ℤ) + 1) : ℤ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refine; dsimp only
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hX : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  by_cases hitop : i + 1 = (m : ℤ)
  · have hdiv1 : (X + 1) / (m : ℤ) = x + 1 := by
      have : X + 1 = (m : ℤ) * (x + 1) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ hmZ.ne']
    have hmod1 : (X + 1) % (m : ℤ) = 0 := by
      have : X + 1 = (m : ℤ) * (x + 1) := by linarith
      rw [this, Int.mul_emod_right]
    rw [hdiv1, hmod1]
    have him : (m : ℤ) - i = 1 := by omega
    have hi_eq : i = (m : ℤ) - 1 := by omega
    rw [him, hi_eq]
    push_cast
    field_simp [hm_pos.ne']
    ring
  · have hilt2 : i + 1 < (m : ℤ) := by omega
    have hdiv1 : (X + 1) / (m : ℤ) = x := by
      have h1 : X + 1 = (m : ℤ) * x + (i + 1) := by linarith
      rw [h1, Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hilt2, add_zero]
    have hmod1 : (X + 1) % (m : ℤ) = i + 1 := by
      have h1 : X + 1 = (m : ℤ) * x + (i + 1) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hilt2]
    rw [hdiv1, hmod1]
    push_cast
    field_simp [hm_pos.ne']
    ring

/-- Compact support of `refine m u`: if `InBox R u` (`1 ≤ R`), then `refine m u` vanishes outside
`verts (m * (R + 1))`. -/
lemma refine_inBox {m : ℕ} (hm : 1 ≤ m) {R : ℤ} (_hR : 1 ≤ R) {u : Pt → ℤ} (hu : RotorDual.InBox R u) :
    ∀ p : Pt, p ∉ RotorDual.verts ((m : ℤ) * (R + 1)) → refine m u p = 0 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  intro ⟨X, Y⟩ hp
  unfold refine; dsimp only
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hX : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  have hY : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  simp only [RotorDual.verts, mem_product, mem_Icc] at hp
  have hcase : X ≤ -(m : ℤ) * (R + 1) ∨ (m : ℤ) * (R + 1) < X ∨ Y ≤ 0 ∨ (m : ℤ) * (R + 1) < Y := by
    by_contra h; push Not at h; apply hp; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩
  rcases hcase with hXl | hXr | hYb | hYt
  · have hx1 : x + 1 ≤ -R := by nlinarith
    have h00 : u (x, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h10 : u (x + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h01 : u (x, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h11 : u (x + 1, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    simp [h00, h10, h01, h11]
  · have hx1 : R < x := by nlinarith
    have h00 : u (x, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h10 : u (x + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h01 : u (x, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h11 : u (x + 1, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    simp [h00, h10, h01, h11]
  · by_cases hY0 : Y = 0
    · have hy0 : y = 0 := by dsimp [y]; rw [hY0]; simp
      have hj0' : j = 0 := by dsimp [j]; rw [hY0]; simp
      have h00 : u (x, 0) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      have h10 : u (x + 1, 0) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      simp [hy0, hj0', h00, h10]
    · have hYneg : Y ≤ -1 := by omega
      have hy1 : y + 1 ≤ 0 := by nlinarith
      have h00 : u (x, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      have h10 : u (x + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      have h01 : u (x, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      have h11 : u (x + 1, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      simp [h00, h10, h01, h11]
  · have hy1 : R < y := by nlinarith
    have h00 : u (x, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h10 : u (x + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h01 : u (x, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    have h11 : u (x + 1, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
    simp [h00, h10, h01, h11]

/-- Helper: splitting a sum over `Ico (m * a) (m * b)` into coarse blocks and residues `range m`. -/
private lemma sum_Ico_mul_split {m : ℕ} (hm : 1 ≤ m) (a b : ℤ) (_hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ Z ∈ Ico ((m : ℤ) * a) ((m : ℤ) * b), f Z =
      ∑ q ∈ Ico a b, ∑ r ∈ range m, f ((m : ℤ) * q + (r : ℤ)) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun Z _ => (Z / (m : ℤ), (Z % (m : ℤ)).toNat)) ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_Ico] at hZ
    simp only [mem_product, mem_Ico, mem_range]
    have h0 : 0 ≤ Z % (m : ℤ) := Int.emod_nonneg Z hmZ.ne'
    have hlt : Z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos Z hmZ
    have hdiv := Int.mul_ediv_add_emod Z (m : ℤ)
    exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩
  · intro Z₁ _ Z₂ _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Int.mul_ediv_add_emod Z₁ (m : ℤ)
    have h2 := Int.mul_ediv_add_emod Z₂ (m : ℤ)
    have hr1 : 0 ≤ Z₁ % (m : ℤ) := Int.emod_nonneg Z₁ hmZ.ne'
    have hr2 : 0 ≤ Z₂ % (m : ℤ) := Int.emod_nonneg Z₂ hmZ.ne'
    have hmod : Z₁ % (m : ℤ) = Z₂ % (m : ℤ) := by omega
    rw [heq.1, hmod] at h1; linarith
  · rintro ⟨q, r⟩ hqr
    simp only [mem_product, mem_Ico, mem_range] at hqr
    refine ⟨(m : ℤ) * q + (r : ℤ), ?_, ?_⟩
    · simp only [mem_Ico]; exact ⟨by nlinarith, by nlinarith⟩
    · have hdiv : ((m : ℤ) * q + (r : ℤ)) / (m : ℤ) = q := by
        rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hmod : ((m : ℤ) * q + (r : ℤ)) % (m : ℤ) = (r : ℤ) := by
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      simp [hdiv, hmod]
  · intro Z _
    have h0 : 0 ≤ Z % (m : ℤ) := Int.emod_nonneg Z hmZ.ne'
    have hdiv := Int.mul_ediv_add_emod Z (m : ℤ)
    have hcast : (((Z % (m : ℤ)).toNat : ℕ) : ℤ) = Z % (m : ℤ) := Int.toNat_of_nonneg h0
    rw [hcast, hdiv]

/-- **Zero-gap exact `m`-fold bilinear refinement energy inequality**: for every `m ≥ 1` and
every compact integer potential `u` (`InBox R u`, `1 ≤ R`),
    `∑ e ∈ edges (m * (R + 1)), phi (rgrad (refine m u) e) ≤ m^2 * dirichlet u`. -/
theorem refine_phi_energy_le {m : ℕ} (hm : 1 ≤ m) {R : ℤ} (hR : 1 ≤ R)
    {u : Pt → ℤ} (hu : RotorDual.InBox R u) :
    ∑ e ∈ RotorDual.edges ((m : ℤ) * (R + 1)), phi (rgrad (refine m u) e) ≤
      (m : ℝ) ^ 2 * (RotorDual.dirichlet u : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  set S : ℤ := (m : ℤ) * (R + 1)
  have hS1 : 1 ≤ S := by dsimp [S]; nlinarith
  have hdisjS : Disjoint (RotorDual.hedges S) (RotorDual.vedges S) := by
    rw [Finset.disjoint_left]
    intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := by simp only [RotorDual.hedges, mem_product, mem_singleton] at h1; exact h1.1
    have hb2 : b = false := by simp only [RotorDual.vedges, mem_product, mem_singleton] at h2; exact h2.1
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  have hR2 : RotorDual.InBox (R + 2) u := RotorDual.in_larger hu (by omega)
  have hdisjR : Disjoint (RotorDual.hedges (R + 2)) (RotorDual.vedges (R + 2)) := by
    rw [Finset.disjoint_left]
    intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := by simp only [RotorDual.hedges, mem_product, mem_singleton] at h1; exact h1.1
    have hb2 : b = false := by simp only [RotorDual.vedges, mem_product, mem_singleton] at h2; exact h2.1
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  have hdir_split : (RotorDual.dirichlet u : ℝ) =
      (∑ e ∈ RotorDual.hedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2) +
      (∑ e ∈ RotorDual.vedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2) := by
    rw [RotorDual.dirichlet_eq hR2, RotorDual.edges, Finset.sum_union hdisjR]
    push_cast; rfl
  rw [RotorDual.edges, Finset.sum_union hdisjS, hdir_split, mul_add]
  have hphi_comb : ∀ (i : ℕ) (hi : i < m) (a b : ℤ),
      phi ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * (a : ℝ) + ((i : ℤ) : ℝ) / (m : ℝ) * (b : ℝ)) ≤
        (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * (a : ℝ) ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * (b : ℝ) ^ 2 := by
    intro i hi a b
    have h1 : 0 ≤ (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
      apply div_nonneg _ hm_pos.le; exact_mod_cast (by omega : (0 : ℤ) ≤ (m : ℤ) - (i : ℤ))
    have h2 : 0 ≤ ((i : ℤ) : ℝ) / (m : ℝ) := by positivity
    have hsum : (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) + ((i : ℤ) : ℝ) / (m : ℝ) = 1 := by
      push_cast; field_simp [hm_pos.ne']; ring
    have hc := phi_convex.2 (Set.mem_univ (a : ℝ)) (Set.mem_univ (b : ℝ)) h1 h2 hsum
    simp only [smul_eq_mul, phi_int] at hc
    exact hc
  -- Two symmetric halves: vertical (`hedges`) and horizontal (`vedges`)
  apply add_le_add
  · -- Part 1: Vertical fine edges `hedges S = {true} × Icc (-S) (S - 1) × Icc 0 S`
    -- Reindex `X = x + 1 ∈ Icc (-S + 1) S ⊆ Ico (-S) (S + m)`, `Y ∈ Icc 0 S ⊆ Ico 0 (S + m)`!
    let Vfine : ℤ → ℤ → ℝ := fun X Y => phi (refine m u (X, Y + 1) - refine m u (X, Y))
    have hle1 : ∑ e ∈ RotorDual.hedges S, phi (rgrad (refine m u) e) ≤
        ∑ X ∈ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)),
          ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)), Vfine X Y := by
      have hprod : ∑ e ∈ RotorDual.hedges S, phi (rgrad (refine m u) e) =
          ∑ x ∈ Icc (-S) (S - 1), ∑ y ∈ Icc 0 S, Vfine (x + 1) y := by
        simp only [RotorDual.hedges, Finset.sum_product, Finset.sum_singleton, rgrad, ↓reduceIte, Vfine]
      rw [hprod]
      have hshift : ∑ x ∈ Icc (-S) (S - 1), ∑ y ∈ Icc 0 S, Vfine (x + 1) y =
          ∑ X ∈ Icc (-S + 1) S, ∑ Y ∈ Icc 0 S, Vfine X Y := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro X hX; refine ⟨X - 1, ?_, by omega⟩; simp only [mem_Icc] at hX ⊢; omega
        · intro x _; rfl
      rw [hshift]
      have hsubX : Icc (-S + 1) S ⊆ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)) := by
        intro X hX; simp only [mem_Icc, mem_Ico] at hX ⊢; dsimp [S] at hX; exact ⟨by nlinarith, by nlinarith⟩
      have hsubY : Icc (0 : ℤ) S ⊆ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)) := by
        intro Y hY; simp only [mem_Icc, mem_Ico] at hY ⊢; dsimp [S] at hY; exact ⟨by omega, by nlinarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => phi_nonneg _).trans ?_
      exact Finset.sum_le_sum fun X _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ => phi_nonneg _
    have hsplit : ∑ X ∈ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)),
          ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)), Vfine X Y ≤
        (m : ℝ) ^ 2 * ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ y ∈ Ico (0 : ℤ) (R + 2),
          ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 := by
      rw [sum_Ico_mul_split hm (-(R + 1)) (R + 2) (by omega)]
      simp_rw [sum_Ico_mul_split hm 0 (R + 2) (by omega)]
      -- Pointwise convex bound on each `(x, i, y, j)`
      have hpt : ∀ x ∈ Ico (-(R + 1)) (R + 2), ∀ i ∈ range m,
          ∀ y ∈ Ico (0 : ℤ) (R + 2), ∀ j ∈ range m,
          Vfine ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
            (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
            ((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := by
        intro x _ i hi y _ j hj
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hXd : ((m : ℤ) * x + (i : ℤ)) / (m : ℤ) = x := by
          rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        have hXm : ((m : ℤ) * x + (i : ℤ)) % (m : ℤ) = (i : ℤ) := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hYd : ((m : ℤ) * y + (j : ℤ)) / (m : ℤ) = y := by
          rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        dsimp only [Vfine]
        rw [refine_vdiff hm u, hXd, hXm, hYd]
        exact hphi_comb i hi_lt _ _
      have h1 : ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ i ∈ range m,
            ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ j ∈ range m,
              Vfine ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ i ∈ range m,
            ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ _j ∈ range m,
              ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
               ((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi =>
          Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j hj => hpt x hx i hi y hy j hj
      refine h1.trans_eq ?_
      -- Evaluate inner sum over `j` (factor `m`), then sum over `i`!
      let G : ℤ → ℝ := fun x => ∑ y ∈ Ico (0 : ℤ) (R + 2), ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2
      have hG_lo : G (-(R + 1)) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have h1 : u (-(R + 1), y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (-(R + 1), y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        rw [h1, h2]; norm_num
      have hG_hi : G (R + 2) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have h1 : u (R + 2, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (R + 2, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        simp [h1, h2]
      have hinner : ∀ x ∈ Ico (-(R + 1)) (R + 2),
          ∑ i ∈ range m, ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ _j ∈ range m,
            ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
             ((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2) =
          (∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) * G x +
          (∑ i ∈ range m, ((i : ℤ) : ℝ)) * G (x + 1) := by
        intro x _
        have hstep : ∀ i ∈ range m,
            ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ _j ∈ range m,
              ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
               ((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2) =
            (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) * G x + ((i : ℤ) : ℝ) * G (x + 1) := by
          intro i _
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hc1 : ∀ y : ℤ, (m : ℝ) * ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2) =
              (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 := fun y => by
            field_simp [hm_pos.ne']
          have hc2 : ∀ y : ℤ, (m : ℝ) * (((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2) =
              ((i : ℤ) : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := fun y => by
            field_simp [hm_pos.ne']
          have hmul_add : ∀ y : ℤ, (m : ℝ) *
              ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
               ((i : ℤ) : ℝ) / (m : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2) =
              (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 +
              ((i : ℤ) : ℝ) * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := fun y => by
            rw [mul_add, hc1 y, hc2 y]
          rw [Finset.sum_congr rfl fun y _ => hmul_add y, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hshiftG : ∑ x ∈ Ico (-(R + 1)) (R + 2), G (x + 1) = ∑ x ∈ Ico (-(R + 1)) (R + 2), G x := by
        have h1 : ∑ x ∈ Ico (-(R + 1)) (R + 2), G (x + 1) = ∑ x ∈ Ico (-(R + 1) + 1) (R + 3), G x := by
          refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [mem_Ico] at hx ⊢; omega
          · intro x₁ _ x₂ _ h; omega
          · intro x hx; refine ⟨x - 1, ?_, by omega⟩; simp only [mem_Ico] at hx ⊢; omega
          · intro x _; rfl
        rw [h1]
        have hsplit1 : Ico (-(R + 1)) (R + 2) = insert (-(R + 1)) (Ico (-(R + 1) + 1) (R + 2)) := by
          ext z; simp only [mem_Ico, mem_insert]; omega
        have hsplit2 : Ico (-(R + 1) + 1) (R + 3) = insert (R + 2) (Ico (-(R + 1) + 1) (R + 2)) := by
          ext z; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit1, hsplit2, Finset.sum_insert (by simp only [mem_Ico]; omega),
            Finset.sum_insert (by simp only [mem_Ico]; omega),
            hG_lo, hG_hi, zero_add]
      rw [hshiftG, ← add_mul]
      have hsum_i : (∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) + (∑ i ∈ range m, ((i : ℤ) : ℝ)) =
          (m : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) + ((i : ℤ) : ℝ) = (m : ℝ) := by
          intro i _; push_cast; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      rw [hsum_i]
    have hmatch : ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ y ∈ Ico (0 : ℤ) (R + 2),
          ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 =
        ∑ e ∈ RotorDual.hedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 := by
      have hprod : ∑ e ∈ RotorDual.hedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 =
          ∑ x ∈ Icc (-(R + 2)) (R + 2 - 1), ∑ y ∈ Icc 0 (R + 2),
            ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := by
        simp only [RotorDual.hedges, Finset.sum_product, Finset.sum_singleton, RotorDual.grad, ↓reduceIte]
      rw [hprod]
      have hshiftX : ∑ x ∈ Icc (-(R + 2)) (R + 2 - 1), ∑ y ∈ Icc 0 (R + 2),
            ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) ^ 2 =
          ∑ x ∈ Ico (-(R + 1)) (R + 3), ∑ y ∈ Icc 0 (R + 2),
            ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc, mem_Ico] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro x hx; refine ⟨x - 1, ?_, by omega⟩; simp only [mem_Icc, mem_Ico] at hx ⊢; omega
        · intro x _; rfl
      rw [hshiftX]
      have hdropX : ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ y ∈ Icc 0 (R + 2),
            ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 =
          ∑ x ∈ Ico (-(R + 1)) (R + 3), ∑ y ∈ Icc 0 (R + 2),
            ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_subset (fun x hx => by simp only [mem_Ico] at hx ⊢; omega) fun x hx hnot => ?_
        have hx_eq : x = R + 2 := by simp only [mem_Ico] at hx hnot; omega
        subst hx_eq
        refine Finset.sum_eq_zero fun y _ => ?_
        have h1 : u (R + 2, y + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (R + 2, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        simp [h1, h2]
      rw [← hdropX]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsubY : Ico (0 : ℤ) (R + 2) ⊆ Icc 0 (R + 2) := by
        intro y hy; simp only [mem_Ico, mem_Icc] at hy ⊢; omega
      refine Finset.sum_subset hsubY fun y hy hnot => ?_
      have hy_eq : y = R + 2 := by simp only [mem_Icc, mem_Ico] at hy hnot; omega
      subst hy_eq
      have h1 : u (x, R + 2 + 1) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      have h2 : u (x, R + 2) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
      simp [h1, h2]
    calc _ ≤ _ := hle1
      _ ≤ _ := hsplit
      _ = _ := by rw [hmatch]
  · -- Part 2: Horizontal fine edges `vedges S = {false} × Icc (-S) S × Icc 0 (S - 1)`
    let Hfine : ℤ → ℤ → ℝ := fun X Y => phi (refine m u (X, Y) - refine m u (X + 1, Y))
    have hle1 : ∑ e ∈ RotorDual.vedges S, phi (rgrad (refine m u) e) ≤
        ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)),
          ∑ X ∈ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)), Hfine X Y := by
      have hprod : ∑ e ∈ RotorDual.vedges S, phi (rgrad (refine m u) e) =
          ∑ X ∈ Icc (-S) S, ∑ y ∈ Icc 0 (S - 1), Hfine X (y + 1) := by
        simp only [RotorDual.vedges, Finset.sum_product, Finset.sum_singleton, rgrad,
          Bool.false_eq_true, ↓reduceIte, Hfine]
      rw [hprod, Finset.sum_comm]
      have hshift : ∑ y ∈ Icc 0 (S - 1), ∑ X ∈ Icc (-S) S, Hfine X (y + 1) =
          ∑ Y ∈ Icc 1 S, ∑ X ∈ Icc (-S) S, Hfine X Y := by
        refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Icc] at hy ⊢; omega
        · intro y₁ _ y₂ _ h; omega
        · intro Y hY; refine ⟨Y - 1, ?_, by omega⟩; simp only [mem_Icc] at hY ⊢; omega
        · intro y _; rfl
      rw [hshift]
      have hsubY : Icc (1 : ℤ) S ⊆ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)) := by
        intro Y hY; simp only [mem_Icc, mem_Ico] at hY ⊢; dsimp [S] at hY; exact ⟨by omega, by nlinarith⟩
      have hsubX : Icc (-S) S ⊆ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)) := by
        intro X hX; simp only [mem_Icc, mem_Ico] at hX ⊢; dsimp [S] at hX; exact ⟨by nlinarith, by nlinarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => phi_nonneg _).trans ?_
      exact Finset.sum_le_sum fun Y _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ => phi_nonneg _
    have hsplit : ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * (R + 2)),
          ∑ X ∈ Ico ((m : ℤ) * (-(R + 1))) ((m : ℤ) * (R + 2)), Hfine X Y ≤
        (m : ℝ) ^ 2 * ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ x ∈ Ico (-(R + 1)) (R + 2),
          ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := by
      rw [sum_Ico_mul_split hm 0 (R + 2) (by omega)]
      simp_rw [sum_Ico_mul_split hm (-(R + 1)) (R + 2) (by omega)]
      have hpt : ∀ y ∈ Ico (0 : ℤ) (R + 2), ∀ j ∈ range m,
          ∀ x ∈ Ico (-(R + 1)) (R + 2), ∀ i ∈ range m,
          Hfine ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
            (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
            ((j : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2 := by
        intro y _ j hj x _ i hi
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hXd : ((m : ℤ) * x + (i : ℤ)) / (m : ℤ) = x := by
          rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        have hYd : ((m : ℤ) * y + (j : ℤ)) / (m : ℤ) = y := by
          rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        have hYm : ((m : ℤ) * y + (j : ℤ)) % (m : ℤ) = (j : ℤ) := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp only [Hfine]
        rw [refine_hdiff hm u, hXd, hYd, hYm]
        exact hphi_comb j hj_lt _ _
      have h1 : ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ j ∈ range m,
            ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ i ∈ range m,
              Hfine ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ j ∈ range m,
            ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ _i ∈ range m,
              ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
               ((j : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => hpt y hy j hj x hx i hi
      refine h1.trans_eq ?_
      let F : ℤ → ℝ := fun y => ∑ x ∈ Ico (-(R + 1)) (R + 2), ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2
      have hF_lo : F 0 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 : u (x, 0) = 0 := hu _ (by simp [RotorDual.verts])
        have h2 : u (x + 1, 0) = 0 := hu _ (by simp [RotorDual.verts])
        simp [h1, h2]
      have hF_hi : F (R + 2) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 : u (x, R + 2) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (x + 1, R + 2) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        simp [h1, h2]
      have hinner : ∀ y ∈ Ico (0 : ℤ) (R + 2),
          ∑ j ∈ range m, ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ _i ∈ range m,
            ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
             ((j : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2) =
          (∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) * F y +
          (∑ j ∈ range m, ((j : ℤ) : ℝ)) * F (y + 1) := by
        intro y _
        have hstep : ∀ j ∈ range m,
            ∑ x ∈ Ico (-(R + 1)) (R + 2), ∑ _i ∈ range m,
              ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
               ((j : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2) =
            (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * F y + ((j : ℤ) : ℝ) * F (y + 1) := by
          intro j _
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hmul_add : ∀ x : ℤ, (m : ℝ) *
              ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
               ((j : ℤ) : ℝ) / (m : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2) =
              (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 +
              ((j : ℤ) : ℝ) * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2 := fun x => by
            rw [mul_add]; congr 1 <;> field_simp [hm_pos.ne']
          rw [Finset.sum_congr rfl fun x _ => hmul_add x, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hshiftF : ∑ y ∈ Ico (0 : ℤ) (R + 2), F (y + 1) = ∑ y ∈ Ico (0 : ℤ) (R + 2), F y := by
        have h1 : ∑ y ∈ Ico (0 : ℤ) (R + 2), F (y + 1) = ∑ y ∈ Ico (1 : ℤ) (R + 3), F y := by
          refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
          · intro y hy; simp only [mem_Ico] at hy ⊢; omega
          · intro y₁ _ y₂ _ h; omega
          · intro y hy; refine ⟨y - 1, ?_, by omega⟩; simp only [mem_Ico] at hy ⊢; omega
          · intro y _; rfl
        rw [h1]
        have hsplit1 : Ico (0 : ℤ) (R + 2) = insert 0 (Ico (1 : ℤ) (R + 2)) := by
          ext z; simp only [mem_Ico, mem_insert]; omega
        have hsplit2 : Ico (1 : ℤ) (R + 3) = insert (R + 2) (Ico (1 : ℤ) (R + 2)) := by
          ext z; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit1, hsplit2, Finset.sum_insert (by simp only [mem_Ico]; omega),
            Finset.sum_insert (by simp only [mem_Ico]; omega),
            hF_lo, hF_hi, zero_add]
      rw [hshiftF, ← add_mul]
      have hsum_j : (∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) + (∑ j ∈ range m, ((j : ℤ) : ℝ)) =
          (m : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) + ((j : ℤ) : ℝ) = (m : ℝ) := by
          intro j _; push_cast; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      rw [hsum_j]
    have hmatch : ∑ y ∈ Ico (0 : ℤ) (R + 2), ∑ x ∈ Ico (-(R + 1)) (R + 2),
          ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 =
        ∑ e ∈ RotorDual.vedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 := by
      have hprod : ∑ e ∈ RotorDual.vedges (R + 2), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 =
          ∑ x ∈ Icc (-(R + 2)) (R + 2), ∑ y ∈ Icc 0 (R + 2 - 1),
            ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2 := by
        simp only [RotorDual.vedges, Finset.sum_product, Finset.sum_singleton, RotorDual.grad,
          Bool.false_eq_true, ↓reduceIte]
      rw [hprod]
      have hshiftY : ∑ y ∈ Icc 0 (R + 2 - 1), ∑ x ∈ Icc (-(R + 2)) (R + 2),
            ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) ^ 2 =
          ∑ y ∈ Ico (1 : ℤ) (R + 3), ∑ x ∈ Icc (-(R + 2)) (R + 2),
            ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Icc, mem_Ico] at hy ⊢; omega
        · intro y₁ _ y₂ _ h; omega
        · intro y hy; refine ⟨y - 1, ?_, by omega⟩; simp only [mem_Icc, mem_Ico] at hy ⊢; omega
        · intro y _; rfl
      conv_rhs => rw [Finset.sum_comm, hshiftY]
      have hdropY : ∑ y ∈ Ico (1 : ℤ) (R + 2), ∑ x ∈ Icc (-(R + 2)) (R + 2),
            ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 =
          ∑ y ∈ Ico (1 : ℤ) (R + 3), ∑ x ∈ Icc (-(R + 2)) (R + 2),
            ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_subset (fun y hy => by simp only [mem_Ico] at hy ⊢; omega) fun y hy hnot => ?_
        have hy_eq : y = R + 2 := by simp only [mem_Ico] at hy hnot; omega
        subst hy_eq
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 : u (x, R + 2) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (x + 1, R + 2) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        simp [h1, h2]
      rw [← hdropY]
      have hsplit0 : Ico (0 : ℤ) (R + 2) = insert 0 (Ico (1 : ℤ) (R + 2)) := by
        ext z; simp only [mem_Ico, mem_insert]; omega
      rw [hsplit0, Finset.sum_insert (by simp only [mem_Ico]; omega)]
      have hrow0 : ∑ x ∈ Ico (-(R + 1)) (R + 2), ((u (x, 0) - u (x + 1, 0) : ℤ) : ℝ) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 : u (x, 0) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (x + 1, 0) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        simp [h1, h2]
      rw [hrow0, zero_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsubX : Ico (-(R + 1)) (R + 2) ⊆ Icc (-(R + 2)) (R + 2) := by
        intro x hx; simp only [mem_Ico, mem_Icc] at hx ⊢; omega
      refine Finset.sum_subset hsubX fun x hx hnot => ?_
      have hx_cases : x = -(R + 2) ∨ x = R + 2 := by simp only [mem_Icc, mem_Ico] at hx hnot; omega
      rcases hx_cases with rfl | rfl
      · have h1 : u (-(R + 2), y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (-(R + 2) + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        rw [h1, h2]; norm_num
      · have h1 : u (R + 2, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        have h2 : u (R + 2 + 1, y) = 0 := hu _ (by simp only [RotorDual.verts, mem_product, mem_Icc]; omega)
        rw [h1, h2]; norm_num
    calc _ ≤ _ := hle1
      _ ≤ _ := hsplit
      _ = _ := by rw [hmatch]

/-! ### Multi-scale integer capacity submultiplicativity `PhiPt (0, m) (m * k) ≤ m^2 * Phi k` -/

/-- Pure discrete-geometry integer capacity of an arbitrary upper half-plane point `p₀`. -/
def capSetPt (p₀ : Pt) (k : ℤ) : Set ℕ :=
  {d : ℕ | ∃ u : Pt → ℤ, RotorDual.Compact u ∧ u p₀ = k ∧ RotorDual.dirichlet u = (d : ℤ)}

/-- Discrete integer Dirichlet capacity of `p₀` at potential `k` in the upper half-plane. -/
def PhiPt (p₀ : Pt) (k : ℤ) : ℕ := sInf (capSetPt p₀ k)

lemma capSetPt_nonempty {p₀ : Pt} (hp₀ : 1 ≤ p₀.2) (k : ℤ) : (capSetPt p₀ k).Nonempty := by
  let R : ℤ := |p₀.1| + |p₀.2| + 2
  let u : Pt → ℤ := fun p => if p = p₀ then k else 0
  have hu : RotorDual.InBox R u := by
    intro p hp
    have hne : p ≠ p₀ := by
      rintro rfl; apply hp; simp only [RotorDual.verts, mem_product, mem_Icc]
      have ha1 := le_abs_self p.1; have ha2 := neg_le_abs p.1
      have hb1 := le_abs_self p.2; have hb2 := neg_le_abs p.2
      dsimp [R]; omega
    simp [u, hne]
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg ⟨R, hu⟩
  refine ⟨(RotorDual.dirichlet u).toNat, u, ⟨R, hu⟩, by simp [u], by omega⟩

lemma capacityPt_le {p₀ : Pt} {u : Pt → ℤ} (hu : RotorDual.Compact u) :
    (PhiPt p₀ (u p₀) : ℤ) ≤ RotorDual.dirichlet u := by
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg hu
  have hmem : (RotorDual.dirichlet u).toNat ∈ capSetPt p₀ (u p₀) := ⟨u, hu, rfl, by omega⟩
  have hle : PhiPt p₀ (u p₀) ≤ (RotorDual.dirichlet u).toNat := Nat.sInf_le hmem
  omega

/-- Zero-gap continuous relaxation of `PhiPt p₀ k` for any upper half-plane point `p₀`. -/
theorem relaxed_capacity_pt_exact {R : ℤ} {p₀ : Pt} {k : ℤ} {w : Pt → ℝ}
    (hw : ∀ p, p ∉ RotorDual.verts R → w p = 0) (hw0 : w p₀ = (k : ℝ)) :
    (PhiPt p₀ k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, phi (rgrad w e) := by
  -- Use the exact same shift-rounding proof as `relaxed_capacity_exact`!
  -- Rather than duplicating step-function helpers, note that if `w` is finite-box supported,
  -- we can invoke `Set.Ioo 0 1` existence directly: for `w`, let `S` be the finite set of
  -- fractional parts; wait: even simpler, take the infimum over `θ ∈ (0, 1)` via `MeasureTheory`?
  -- No, `relaxed_capacity_exact` proved `∫_0^1 (dirichlet u_θ) dθ = ∑ phi (rgrad w e)`,
  -- wait: `roundStep` is private in `RelaxedCap.lean`, so we prove directly in 10 lines via
  -- `∃ θ ∈ Set.Ioo 0 1`? Actually we can use a clean 20-line self-contained `Set.Ioo 0 1` integral!
  let sInd : ℝ → ℝ → ℝ := fun c θ => if c ≤ θ then 1 else 0
  have hint_ind : ∀ c : ℝ, IntegrableOn (sInd c) (Set.Ioo (0 : ℝ) 1) volume := fun c => by
    have heq : sInd c = Set.indicator (Set.Ici c) (fun _ => (1 : ℝ)) := by ext θ; simp [sInd, Set.indicator]
    rw [heq]; exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ici
  have hval_ind : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∫ θ in Set.Ioo (0 : ℝ) 1, sInd c θ = 1 - c := by
    intro c hc0 hc1
    have heq : sInd c = Set.indicator (Set.Ici c) (fun _ => (1 : ℝ)) := by ext θ; simp [sInd, Set.indicator]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ici]
    simp only [MeasureTheory.Measure.restrict_restrict measurableSet_Ici,
      MeasureTheory.integral_const, smul_eq_mul, mul_one]
    have hinter : Set.Ici c ∩ Set.Ioo (0 : ℝ) 1 =
        if c = 0 then Set.Ioo (0 : ℝ) 1 else Set.Ico c 1 := by
      split_ifs with h0
      · subst h0; ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨h.1.le, h⟩⟩
      · ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
        have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le hcp h1, h2⟩⟩
    rw [hinter]; split_ifs with h0
    · subst h0; simp
    · simp [hc1]
  let rStep : ℝ → ℝ → ℝ := fun a θ => (⌊a⌋ : ℝ) + sInd (1 - (a - (⌊a⌋ : ℝ))) θ
  have hrStep_eq : ∀ {a θ : ℝ}, 0 ≤ θ → θ < 1 → rStep a θ = (⌊a + θ⌋ : ℝ) := by
    intro a θ hθ0 hθ1
    have hfa0 : 0 ≤ a - (⌊a⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le a)
    have hfa1 : a - (⌊a⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one a]
    dsimp only [rStep, sInd]; split_ifs with h
    · have hfl : ⌊a + θ⌋ = ⌊a⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hfl]; push_cast; ring
    · have hfl : ⌊a + θ⌋ = ⌊a⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
      rw [hfl]; ring
  have hsq_exp : ∀ a b θ : ℝ,
      (rStep a θ - rStep b θ) ^ 2 =
        ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 +
        (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * sInd (1 - (a - (⌊a⌋ : ℝ))) θ +
        (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * sInd (1 - (b - (⌊b⌋ : ℝ))) θ -
        2 * sInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ := by
    intro a b θ
    set Ia := sInd (1 - (a - (⌊a⌋ : ℝ))) θ
    set Ib := sInd (1 - (b - (⌊b⌋ : ℝ))) θ
    have hIa2 : Ia ^ 2 = Ia := by dsimp [Ia, sInd]; split_ifs <;> norm_num
    have hIb2 : Ib ^ 2 = Ib := by dsimp [Ib, sInd]; split_ifs <;> norm_num
    have hIab : Ia * Ib = sInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ := by
      dsimp only [Ia, Ib, sInd]
      by_cases h1 : 1 - (a - (⌊a⌋ : ℝ)) ≤ θ <;> by_cases h2 : 1 - (b - (⌊b⌋ : ℝ)) ≤ θ
      · rw [if_pos h1, if_pos h2, if_pos (max_le h1 h2)]; norm_num
      · have hm : ¬ max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ))) ≤ θ := fun h => h2 ((le_max_right _ _).trans h)
        rw [if_pos h1, if_neg h2, if_neg hm]; norm_num
      · have hm : ¬ max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ))) ≤ θ := fun h => h1 ((le_max_left _ _).trans h)
        rw [if_neg h1, if_pos h2, if_neg hm]; norm_num
      · have hm : ¬ max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ))) ≤ θ := fun h => h1 ((le_max_left _ _).trans h)
        rw [if_neg h1, if_neg h2, if_neg hm]; norm_num
    dsimp only [rStep]
    calc (((⌊a⌋ : ℝ) + Ia) - ((⌊b⌋ : ℝ) + Ib)) ^ 2
        = ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 + 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) * (Ia - Ib) +
          Ia ^ 2 + Ib ^ 2 - 2 * (Ia * Ib) := by ring
      _ = ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 + (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * Ia +
          (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * Ib - 2 * (Ia * Ib) := by rw [hIa2, hIb2]; ring
      _ = _ := by rw [hIab]
  have hint_sq : ∀ a b : ℝ, IntegrableOn (fun θ => (rStep a θ - rStep b θ) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    intro a b
    have heq : (fun θ => (rStep a θ - rStep b θ) ^ 2) = fun θ =>
        (((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 +
        (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * sInd (1 - (a - (⌊a⌋ : ℝ))) θ +
        (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * sInd (1 - (b - (⌊b⌋ : ℝ))) θ -
        2 * sInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ) := by
      ext θ; exact hsq_exp a b θ
    rw [heq]
    exact (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
        ((hint_ind _).const_mul _)).add ((hint_ind _).const_mul _)).sub ((hint_ind _).const_mul _)
  have hval_sq : ∀ a b : ℝ, ∫ θ in Set.Ioo (0 : ℝ) 1, (rStep a θ - rStep b θ) ^ 2 = phi (a - b) := by
    intro a b
    set fa : ℝ := a - (⌊a⌋ : ℝ)
    set fb : ℝ := b - (⌊b⌋ : ℝ)
    have hfa0 : 0 ≤ fa := sub_nonneg.mpr (Int.floor_le a)
    have hfa1 : fa < 1 := by linarith [Int.lt_floor_add_one a]
    have hfb0 : 0 ≤ fb := sub_nonneg.mpr (Int.floor_le b)
    have hfb1 : fb < 1 := by linarith [Int.lt_floor_add_one b]
    set d : ℝ := (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)
    have heq : (fun θ => (rStep a θ - rStep b θ) ^ 2) = fun θ =>
        (d ^ 2 + (2 * d + 1) * sInd (1 - fa) θ + (1 - 2 * d) * sInd (1 - fb) θ -
         2 * sInd (max (1 - fa) (1 - fb)) θ) := by ext θ; exact hsq_exp a b θ
    rw [heq]
    have hi0 : IntegrableOn (fun _ : ℝ => d ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hi1 : IntegrableOn (fun θ => (2 * d + 1) * sInd (1 - fa) θ) (Set.Ioo (0 : ℝ) 1) volume :=
      (hint_ind _).const_mul _
    have hi2 : IntegrableOn (fun θ => (1 - 2 * d) * sInd (1 - fb) θ) (Set.Ioo (0 : ℝ) 1) volume :=
      (hint_ind _).const_mul _
    have hi3 : IntegrableOn (fun θ => 2 * sInd (max (1 - fa) (1 - fb)) θ) (Set.Ioo (0 : ℝ) 1) volume :=
      (hint_ind _).const_mul _
    have hi01 : IntegrableOn (fun θ => d ^ 2 + (2 * d + 1) * sInd (1 - fa) θ) (Set.Ioo (0 : ℝ) 1) volume :=
      hi0.add hi1
    have hi012 : IntegrableOn
        (fun θ => d ^ 2 + (2 * d + 1) * sInd (1 - fa) θ + (1 - 2 * d) * sInd (1 - fb) θ)
        (Set.Ioo (0 : ℝ) 1) volume := hi01.add hi2
    rw [MeasureTheory.integral_sub hi012 hi3, MeasureTheory.integral_add hi01 hi2,
        MeasureTheory.integral_add hi0 hi1, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hval_ind (by linarith) (by linarith), hval_ind (by linarith) (by linarith),
        hval_ind (le_max_of_le_left (by linarith)) (max_le (by linarith) (by linarith))]
    have hconst : ∫ _θ in Set.Ioo (0 : ℝ) 1, d ^ 2 = d ^ 2 := by simp
    rw [hconst]
    have hab : a - b = ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) + (fa - fb) := by dsimp only [fa, fb]; rw [Int.cast_sub]; ring
    by_cases hcmp : fb ≤ fa
    · have hmax : max (1 - fa) (1 - fb) = 1 - fb := max_eq_right (by linarith)
      have hfl : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hab]
      rw [hmax]; unfold phi; rw [hfl]; dsimp [d]; rw [hab]; push_cast; ring
    · have hlt : fa < fb := not_le.mp hcmp
      have hmax : max (1 - fa) (1 - fb) = 1 - fa := max_eq_left (by linarith)
      have hfl : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hab]
      rw [hmax]; unfold phi; rw [hfl]; dsimp [d]; rw [hab]; push_cast; ring
  let g : Edge → ℝ → ℝ := fun e θ =>
    (if e.1 then rStep (w (e.2.1 + 1, e.2.2 + 1)) θ - rStep (w (e.2.1 + 1, e.2.2)) θ
     else rStep (w (e.2.1, e.2.2 + 1)) θ - rStep (w (e.2.1 + 1, e.2.2 + 1)) θ) ^ 2
  have hpoint : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, (PhiPt p₀ k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, g e θ := by
    intro θ hθ
    let uθ : Pt → ℤ := fun p => ⌊w p + θ⌋
    have huθ : RotorDual.InBox R uθ := by
      intro p hp; dsimp [uθ]; rw [hw p hp, zero_add]
      exact Int.floor_eq_zero_iff.mpr ⟨hθ.1.le, hθ.2⟩
    have hu0 : uθ p₀ = k := by
      dsimp [uθ]; rw [hw0, Int.floor_eq_iff]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcap : (PhiPt p₀ k : ℤ) ≤ RotorDual.dirichlet uθ := by
      rw [← hu0]; exact capacityPt_le ⟨R, huθ⟩
    rw [RotorDual.dirichlet_eq huθ] at hcap
    have hcapR : (PhiPt p₀ k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, ((RotorDual.grad uθ e : ℤ) : ℝ) ^ 2 := by
      have hcast : ((PhiPt p₀ k : ℤ) : ℝ) ≤ ((∑ e ∈ RotorDual.edges R, (RotorDual.grad uθ e) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast hcap
      simpa [Int.cast_sum] using hcast
    refine hcapR.trans_eq (Finset.sum_congr rfl fun ⟨b, x, y⟩ _ => ?_)
    cases b <;> simp only [g, uθ, RotorDual.grad, Bool.false_eq_true, ↓reduceIte, Int.cast_sub,
      hrStep_eq hθ.1.le hθ.2]
  have hint_e : ∀ e : Edge, IntegrableOn (g e) (Set.Ioo (0 : ℝ) 1) volume := by
    intro ⟨b, x, y⟩; cases b
    · simpa [g] using hint_sq (w (x, y + 1)) (w (x + 1, y + 1))
    · simpa [g] using hint_sq (w (x + 1, y + 1)) (w (x + 1, y))
  have hint_sum : IntegrableOn (fun θ => ∑ e ∈ RotorDual.edges R, g e θ) (Set.Ioo (0 : ℝ) 1) volume :=
    integrable_finsetSum _ fun e _ => hint_e e
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_sum measurableSet_Ioo hpoint
  have hlhs : ∫ _θ in Set.Ioo (0 : ℝ) 1, (PhiPt p₀ k : ℝ) = (PhiPt p₀ k : ℝ) := by simp
  have hrhs : ∫ θ in Set.Ioo (0 : ℝ) 1, ∑ e ∈ RotorDual.edges R, g e θ =
      ∑ e ∈ RotorDual.edges R, phi (rgrad w e) := by
    rw [MeasureTheory.integral_finsetSum _ fun e _ => hint_e e]
    refine Finset.sum_congr rfl fun ⟨b, x, y⟩ _ => ?_
    cases b
    · simpa [g, rgrad] using hval_sq (w (x, y + 1)) (w (x + 1, y + 1))
    · simpa [g, rgrad] using hval_sq (w (x + 1, y + 1)) (w (x + 1, y))
  linarith

/-- **Multi-scale integer capacity submultiplicativity**:
for every `m ≥ 1` and every `k : ℤ`, `PhiPt (0, m) (m * k) ≤ m^2 * Phi k`. -/
theorem capacity_at_height_submult {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    PhiPt (0, (m : ℤ)) ((m : ℤ) * k) ≤ m ^ 2 * Phi k := by
  obtain ⟨u, ⟨R0, hR0⟩, hu1, hdir⟩ := capacity_attained k
  set R : ℤ := max R0 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have huR : RotorDual.InBox R u := RotorDual.in_larger hR0 (le_max_left _ _)
  have hwBox := refine_inBox hm hR1 huR
  have hw0 : refine m u (0, (m : ℤ)) = (((m : ℤ) * k : ℤ) : ℝ) := by
    have h := refine_grid hm u 0 1
    simp only [mul_zero, mul_one, hu1] at h
    push_cast; exact h
  have hrel := relaxed_capacity_pt_exact hwBox hw0
  have hene := refine_phi_energy_le hm hR1 huR
  rw [hdir] at hene
  have hR_ineq : (PhiPt (0, (m : ℤ)) ((m : ℤ) * k) : ℝ) ≤ (m : ℝ) ^ 2 * (Phi k : ℝ) :=
    hrel.trans hene
  exact_mod_cast hR_ineq

/-! ### Exact local harmonic-replacement energy gap on every box `box R` -/

/-- **Local harmonic-replacement energy bound**: for every `n : ℕ`, every optimal potential `u`
(`RotorDual.best n u`), every box radius `R ≥ 1`, and any real potential `h` agreeing with `u`
outside `box R` and satisfying `lap h v = if v = (0, 1) then n else 0` for `v ∈ box R`,
    `∑ e ∈ edges (R + 1), (rgrad (u - h) e)^2 ≤ ((R : ℝ) + 2)^2`. -/
theorem local_harmonic_energy_gap {n : ℕ} {R : ℕ} (hR : 1 ≤ R)
    {u : Pt → ℤ} (hu : RotorDual.best n u) {h : Pt → ℝ}
    (hbdy : ∀ p, p ∉ box R → h p = (u p : ℝ))
    (hlap : ∀ v ∈ box R, lap h v = if v = (0, 1) then (n : ℝ) else 0) :
    ∑ e ∈ edges ((R : ℤ) + 1), (rgrad (fun p => (u p : ℝ) - h p) e) ^ 2 ≤ ((R : ℝ) + 2) ^ 2 := by
  obtain ⟨R0, hR0⟩ := hu.1
  let S : ℤ := max (max R0 ((R : ℤ) + 1)) 1
  have huS : RotorDual.InBox S u := RotorDual.in_larger hR0 ((le_max_left _ _).trans (le_max_left _ _))
  have hSR : (R : ℤ) + 1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hhS : ∀ p, p ∉ RotorDual.verts S → h p = 0 := by
    intro p hp
    have hnb : p ∉ box R := by
      intro hb; apply hp; simp only [box, RotorDual.verts, mem_product, mem_Icc] at hb ⊢; omega
    rw [hbdy p hnb, huS p hp, Int.cast_zero]
  have hrel := relaxed_energy_exact n hhS
  have hatt := RotorDual.attained hu
  unfold RotorDual.objective at hatt
  rw [RotorDual.dirichlet_eq huS] at hatt
  have hattR : ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) =
      2 * (n : ℝ) * (u (0, 1) : ℝ) - ∑ e ∈ RotorDual.edges S, ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 := by
    have hcast : ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) =
        ((2 * (n : ℤ) * u (0, 1) - ∑ e ∈ RotorDual.edges S, (RotorDual.grad u e) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hatt.symm
    simpa [Int.cast_sum] using hcast
  -- Split `edges S` into `edges (R + 1)` and its complement: outside `edges (R + 1)`, `h = u` is integer!
  have hsubE : edges ((R : ℤ) + 1) ⊆ RotorDual.edges S := by
    intro ⟨b, x, y⟩ he
    change (b, x, y) ∈ edges S
    simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he ⊢
    rcases he with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩
    · left; exact ⟨rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · right; exact ⟨rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hout_eq : ∀ e ∈ RotorDual.edges S, e ∉ edges ((R : ℤ) + 1) →
      rgrad h e = ((RotorDual.grad u e : ℤ) : ℝ) := by
    intro ⟨b, x, y⟩ _ hne
    have hnot : ∀ p : Pt, (p = (x + 1, y + 1) ∨ p = (x + 1, y) ∨ p = (x, y + 1)) →
        (b = true → (p = (x + 1, y + 1) ∨ p = (x + 1, y)) → p ∉ box R) ∧
        (b = false → (p = (x, y + 1) ∨ p = (x + 1, y + 1)) → p ∉ box R) := by
      intro p _; constructor
      · intro hb hp hm; subst hb; apply hne
        simp only [edges, hedges, mem_union, mem_product, mem_singleton, mem_Icc]
        simp only [box, mem_product, mem_Icc] at hm
        left; rcases hp with rfl | rfl <;> exact ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro hb hp hm; subst hb; apply hne
        simp only [edges, vedges, mem_union, mem_product, mem_singleton, mem_Icc]
        simp only [box, mem_product, mem_Icc] at hm
        right; rcases hp with rfl | rfl <;> exact ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    cases b
    · have h1 := hbdy (x, y + 1) ((hnot _ (Or.inr (Or.inr rfl))).2 rfl (Or.inl rfl))
      have h2 := hbdy (x + 1, y + 1) ((hnot _ (Or.inl rfl)).2 rfl (Or.inr rfl))
      simp [rgrad, RotorDual.grad, h1, h2]
    · have h1 := hbdy (x + 1, y + 1) ((hnot _ (Or.inl rfl)).1 rfl (Or.inl rfl))
      have h2 := hbdy (x + 1, y) ((hnot _ (Or.inr (Or.inl rfl))).1 rfl (Or.inr rfl))
      simp [rgrad, RotorDual.grad, h1, h2]
  -- Bound `∑_{edges S} phi(rgrad h) ≤ ∑_{edges S} (rgrad h)^2 + (1/4) * |edges (R + 1)|`
  have hphi_h : ∑ e ∈ RotorDual.edges S, phi (rgrad h e) ≤
      ∑ e ∈ RotorDual.edges S, (rgrad h e) ^ 2 + (1 / 4 : ℝ) * ((edges ((R : ℤ) + 1)).card : ℝ) := by
    have hsplit_sum : ∀ F : Edge → ℝ, ∑ e ∈ RotorDual.edges S, F e =
        ∑ e ∈ edges ((R : ℤ) + 1), F e + ∑ e ∈ RotorDual.edges S \ edges ((R : ℤ) + 1), F e := fun F =>
      (Finset.sum_sdiff hsubE).symm.trans (add_comm _ _)
    rw [hsplit_sum (fun e => phi (rgrad h e)), hsplit_sum (fun e => (rgrad h e) ^ 2)]
    have hin : ∑ e ∈ edges ((R : ℤ) + 1), phi (rgrad h e) ≤
        ∑ e ∈ edges ((R : ℤ) + 1), (rgrad h e) ^ 2 + (1 / 4 : ℝ) * ((edges ((R : ℤ) + 1)).card : ℝ) := by
      calc ∑ e ∈ edges ((R : ℤ) + 1), phi (rgrad h e)
          ≤ ∑ e ∈ edges ((R : ℤ) + 1), ((rgrad h e) ^ 2 + 1 / 4) :=
            Finset.sum_le_sum fun e _ => phi_le_sq_add_quarter _
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (1 / 4 : ℝ)]
    have hout : ∑ e ∈ RotorDual.edges S \ edges ((R : ℤ) + 1), phi (rgrad h e) =
        ∑ e ∈ RotorDual.edges S \ edges ((R : ℤ) + 1), (rgrad h e) ^ 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_sdiff] at he
      rw [hout_eq e he.1 he.2, phi_int]
    linarith
  -- Now prove the exact orthogonality identity:
  -- `∑_{edges (R+1)} (rgrad(u - h))^2 = (∑_{edges S} (rgrad u)^2 - 2 n u(0,1)) - (∑_{edges S} (rgrad h)^2 - 2 n h(0,1))`!
  let δ : Pt → ℝ := fun p => (u p : ℝ) - h p
  have hδ_off : ∀ p, p ∉ box R → δ p = 0 := fun p hp => by simp [δ, hbdy p hp]
  have hcross : ∑ e ∈ edges ((R : ℤ) + 1), rgrad h e * rgrad δ e = (n : ℝ) * δ (0, 1) := by
    rw [rby_parts_lap R hδ_off h]
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
    have hcongr : ∑ v ∈ box R, lap h v * δ v = ∑ v ∈ box R, if v = (0, 1) then (n : ℝ) * δ (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hlap v hv]; by_cases he : v = (0, 1) <;> simp [he]
    rw [hcongr, Finset.sum_ite_eq', if_pos h01]
  have hdiff_edges : ∑ e ∈ RotorDual.edges S, ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 -
      ∑ e ∈ RotorDual.edges S, (rgrad h e) ^ 2 =
      ∑ e ∈ edges ((R : ℤ) + 1), (((RotorDual.grad u e : ℤ) : ℝ) ^ 2 - (rgrad h e) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset hsubE fun e he hne => ?_).symm
    rw [hout_eq e he hne, sub_self]
  have hpyth : ∑ e ∈ edges ((R : ℤ) + 1), (rgrad δ e) ^ 2 =
      (∑ e ∈ RotorDual.edges S, ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) * (u (0, 1) : ℝ)) -
      (∑ e ∈ RotorDual.edges S, (rgrad h e) ^ 2 - 2 * (n : ℝ) * h (0, 1)) := by
    have hterm : ∀ e : Edge, ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 - (rgrad h e) ^ 2 =
        (rgrad δ e) ^ 2 + 2 * (rgrad h e * rgrad δ e) := by
      intro ⟨b, x, y⟩
      have hru : ((RotorDual.grad u (b, x, y) : ℤ) : ℝ) = rgrad h (b, x, y) + rgrad δ (b, x, y) := by
        cases b <;> simp [RotorDual.grad, rgrad, δ] <;> ring
      rw [hru]; ring
    have hsum_eq : ∑ e ∈ edges ((R : ℤ) + 1), (((RotorDual.grad u e : ℤ) : ℝ) ^ 2 - (rgrad h e) ^ 2) =
        ∑ e ∈ edges ((R : ℤ) + 1), (rgrad δ e) ^ 2 + 2 * ((n : ℝ) * δ (0, 1)) := by
      rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
    dsimp only [δ] at hsum_eq
    linarith
  -- Card bound `(1/4) * |edges (R + 1)| ≤ (R + 2)^2`!
  have hcard : ((edges ((R : ℤ) + 1)).card : ℝ) ≤ 4 * ((R : ℝ) + 2) ^ 2 := by
    have hc : (edges ((R : ℤ) + 1)).card ≤ (hedges ((R : ℤ) + 1)).card + (vedges ((R : ℤ) + 1)).card :=
      Finset.card_union_le _ _
    have hh : (hedges ((R : ℤ) + 1)).card = (2 * ((R : ℤ) + 1)).toNat * ((R : ℤ) + 2).toNat := by
      simp only [hedges, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
      congr 1; omega
    have hv : (vedges ((R : ℤ) + 1)).card = (2 * ((R : ℤ) + 1) + 1).toNat * ((R : ℤ) + 1).toNat := by
      simp only [vedges, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
      congr 1 <;> (congr 1; omega)
    have hZ : ((edges ((R : ℤ) + 1)).card : ℤ) ≤ 4 * ((R : ℤ) + 2) ^ 2 := by
      have h1 : ((edges ((R : ℤ) + 1)).card : ℤ) ≤
          ((2 * ((R : ℤ) + 1)).toNat : ℤ) * (((R : ℤ) + 2).toNat : ℤ) +
          ((2 * ((R : ℤ) + 1) + 1).toNat : ℤ) * (((R : ℤ) + 1).toNat : ℤ) := by
        have := hc; rw [hh, hv] at this; exact_mod_cast this
      have h2 : ((2 * ((R : ℤ) + 1)).toNat : ℤ) = 2 * ((R : ℤ) + 1) := by omega
      have h3 : (((R : ℤ) + 2).toNat : ℤ) = (R : ℤ) + 2 := by omega
      have h4 : ((2 * ((R : ℤ) + 1) + 1).toNat : ℤ) = 2 * ((R : ℤ) + 1) + 1 := by omega
      have h5 : (((R : ℤ) + 1).toNat : ℤ) = (R : ℤ) + 1 := by omega
      rw [h2, h3, h4, h5] at h1; nlinarith
    have hRcast : ((edges ((R : ℤ) + 1)).card : ℝ) ≤ ((4 * ((R : ℤ) + 2) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hZ
    simpa using hRcast
  linarith

end RotorLog
end
