import DeficitLower

/-!
# Exact continuous convex relaxation of integer capacity, Fenchel dual deficit bound,
# exact amplitude-scaling slope inequalities, and symmetric clamped minimizers for A402155

Define the piecewise-linear convex envelope of `m ↦ m ^ 2` on `ℤ`:

    phi (t : ℝ) : ℝ := (2 * (⌊t⌋ : ℝ) + 1) * t - (⌊t⌋ : ℝ) * ((⌊t⌋ : ℝ) + 1).

We prove:
1. `phi_int`, `sq_le_phi`, `phi_le_sq_add_quarter`, `phi_abs_eq_of_abs_le_one`, `phi_neg`,
   `phi_linear_lower`, `phi_convex`: elementary properties of `phi` (including `phi(t) = |t|`
   for `|t| ≤ 1`, explaining the `L¹` free-boundary facets of optimal potentials).
2. `relaxed_capacity_exact`: **zero-gap continuous relaxation** of the pure discrete-geometry
   integer capacity `Phi(k)`: for every `k : ℤ` and every compactly supported real potential
   `w : Pt → ℝ` in `verts R` with `w (0, 1) = k`,
       `(Phi k : ℝ) ≤ ∑ e ∈ edges R, phi (rgrad w e)`,
   proved via randomized-shift rounding `u_θ(p) = ⌊w p + θ⌋` averaged over `θ ∈ (0, 1)`.
3. `relaxed_energy_exact`: **zero-gap continuous relaxation** of the rotor walk energy `E n - n`:
   for every `n : ℕ` and every compactly supported real potential `w : Pt → ℝ` in `verts R`
   (even with non-integer `w (0, 1)`),
       `2 * n * w (0, 1) - ∑ e ∈ edges R, phi (rgrad w e) ≤ (E n - n : ℝ)`.
4. `fenchel_young_phi` & `dual_deficit_lower`: exact Fenchel–Young duality gives the finite-box
   rounding lower bound
       `∑ e ∈ edges (R + 1), (n * rgrad (GR R) e - round (n * rgrad (GR R) e))^2 ≤ n^2 * q 0 - (E n - n)`
   for every box `R ≥ 1` containing an optimal potential.
5. `energyDeficit_sharp_upper`: plugging `w = n • GR R` into `relaxed_energy_exact` with
   `R = ⌊√(144 n)⌋ + 2` gives a Hardy-free sharp linear bound `n^2 * q 0 - (E n - n) ≤ 400 * n`.
6. `capacity_attained_clamped_sym`: every `Phi k` (`k ≥ 0`) is attained by an **exact
   left-right symmetric** integer potential `u(x, y) = u(-x, y)` satisfying `0 ≤ u p ≤ k`
   everywhere.
7. `capacity_scaling_bounds`: substituting `w = ((k ± 1) / k) * u` into `relaxed_capacity_exact`
   gives the **exact, zero-constant** amplitude-scaling slope inequalities for every `k ≥ 1`
   and every clamped minimizer `u` of `Phi k`:
       `|((Phi (k + 1) : ℝ) - (Phi k : ℝ)) - 2 * (Phi k : ℝ) / k| ≤ (∑ e ∈ edges R, |grad u e|) / k`.
-/

noncomputable section
namespace RotorLog
open Finset Real MeasureTheory OMA.S_oeis_a402155

/-- Piecewise-linear convex envelope of `m ↦ m ^ 2` (`m : ℤ`) on `ℝ`. -/
def phi (t : ℝ) : ℝ :=
  (2 * (⌊t⌋ : ℝ) + 1) * t - (⌊t⌋ : ℝ) * ((⌊t⌋ : ℝ) + 1)

lemma phi_eq_convex_comb (t : ℝ) :
    phi t = (1 - (t - (⌊t⌋ : ℝ))) * (⌊t⌋ : ℝ) ^ 2 +
            (t - (⌊t⌋ : ℝ)) * ((⌊t⌋ : ℝ) + 1) ^ 2 := by
  unfold phi; ring

lemma phi_sub_sq (t : ℝ) :
    phi t - t ^ 2 = (t - (⌊t⌋ : ℝ)) * (1 - (t - (⌊t⌋ : ℝ))) := by
  unfold phi; ring

lemma phi_int (m : ℤ) : phi (m : ℝ) = (m : ℝ) ^ 2 := by
  unfold phi; simp; ring

lemma sq_le_phi (t : ℝ) : t ^ 2 ≤ phi t := by
  have h1 : (0 : ℝ) ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have h2 : (0 : ℝ) ≤ 1 - (t - (⌊t⌋ : ℝ)) := by linarith [Int.lt_floor_add_one t]
  linarith [phi_sub_sq t, mul_nonneg h1 h2]

lemma phi_le_sq_add_quarter (t : ℝ) : phi t ≤ t ^ 2 + 1 / 4 := by
  have hsq : 0 ≤ ((t - (⌊t⌋ : ℝ)) - 1 / 2) ^ 2 := sq_nonneg _
  linarith [phi_sub_sq t]

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t :=
  (sq_nonneg t).trans (sq_le_phi t)

lemma phi_abs_eq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : phi t = |t| := by
  rw [abs_le] at ht
  by_cases h1 : t = 1
  · subst h1; simpa using phi_int 1
  · have hlt1 : t < 1 := lt_of_le_of_ne ht.2 h1
    by_cases h0 : 0 ≤ t
    · have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simp; linarith⟩
      unfold phi; rw [hfl, abs_of_nonneg h0]; norm_num
    · have hfl : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      unfold phi; rw [hfl, abs_of_neg (not_le.mp h0)]; norm_num

lemma phi_neg (t : ℝ) : phi (-t) = phi t := by
  by_cases hint : t = (⌊t⌋ : ℝ)
  · conv_lhs => rw [hint]
    conv_rhs => rw [hint]
    rw [← Int.cast_neg, phi_int, phi_int]
    push_cast; ring
  · have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm hint)
    have hgt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hfl : ⌊-t⌋ = -⌊t⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    unfold phi; rw [hfl]; push_cast; ring

lemma phi_linear_lower (m : ℤ) (t : ℝ) :
    (2 * (m : ℝ) + 1) * t - (m : ℝ) * ((m : ℝ) + 1) ≤ phi t := by
  set n : ℤ := ⌊t⌋ with hn_def
  set f : ℝ := t - (n : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le t)
  have hf1 : 0 ≤ 1 - f := by linarith [Int.lt_floor_add_one t]
  have hid : phi t - ((2 * (m : ℝ) + 1) * t - (m : ℝ) * ((m : ℝ) + 1)) =
      (1 - f) * (((n - m) * (n - m - 1) : ℤ) : ℝ) +
      f * (((n - m + 1) * (n - m) : ℤ) : ℝ) := by
    unfold phi
    rw [← hn_def]
    have ht : t = (n : ℝ) + f := by dsimp [f]; ring
    push_cast; rw [ht]; ring
  have hZ1 : (0 : ℤ) ≤ (n - m) * (n - m - 1) := by
    by_cases h : n - m ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hZ2 : (0 : ℤ) ≤ (n - m + 1) * (n - m) := by
    by_cases h : n - m ≤ -1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hR1 : (0 : ℝ) ≤ (((n - m) * (n - m - 1) : ℤ) : ℝ) := by exact_mod_cast hZ1
  have hR2 : (0 : ℝ) ≤ (((n - m + 1) * (n - m) : ℤ) : ℝ) := by exact_mod_cast hZ2
  linarith [mul_nonneg hf1 hR1, mul_nonneg hf0 hR2]

lemma phi_convex : ConvexOn ℝ Set.univ phi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set m : ℤ := ⌊a * x + b * y⌋
  have hx := phi_linear_lower m x
  have hy := phi_linear_lower m y
  have hcomb : phi (a * x + b * y) =
      (2 * (m : ℝ) + 1) * (a * x + b * y) - (m : ℝ) * ((m : ℝ) + 1) := rfl
  have hmulx := mul_le_mul_of_nonneg_left hx ha
  have hmuly := mul_le_mul_of_nonneg_left hy hb
  have hlin : a * ((2 * (m : ℝ) + 1) * x - (m : ℝ) * ((m : ℝ) + 1)) +
      b * ((2 * (m : ℝ) + 1) * y - (m : ℝ) * ((m : ℝ) + 1)) =
      (2 * (m : ℝ) + 1) * (a * x + b * y) - (a + b) * ((m : ℝ) * ((m : ℝ) + 1)) := by ring
  rw [hab, one_mul] at hlin
  simp only [smul_eq_mul]
  linarith

/-! ### Randomized-shift rounding over `θ ∈ (0, 1)` -/

private def stepInd (c θ : ℝ) : ℝ := if c ≤ θ then 1 else 0

private lemma integrableOn_stepInd (c : ℝ) :
    IntegrableOn (stepInd c) (Set.Ioo (0 : ℝ) 1) volume := by
  have heq : stepInd c = Set.indicator (Set.Ici c) (fun _ => (1 : ℝ)) := by
    ext θ; simp [stepInd, Set.indicator]
  rw [heq]
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ici

private lemma setIntegral_stepInd {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, stepInd c θ = 1 - c := by
  have heq : stepInd c = Set.indicator (Set.Ici c) (fun _ => (1 : ℝ)) := by
    ext θ; simp [stepInd, Set.indicator]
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
  rw [hinter]
  split_ifs with h0
  · subst h0; simp
  · simp [hc1]

private lemma stepInd_mul (c₁ c₂ θ : ℝ) :
    stepInd c₁ θ * stepInd c₂ θ = stepInd (max c₁ c₂) θ := by
  unfold stepInd
  by_cases h1 : c₁ ≤ θ <;> by_cases h2 : c₂ ≤ θ
  · simp [h1, h2, max_le h1 h2]
  · have hm : ¬ max c₁ c₂ ≤ θ := fun h => h2 ((le_max_right c₁ c₂).trans h)
    simp [h1, h2, hm]
  · have hm : ¬ max c₁ c₂ ≤ θ := fun h => h1 ((le_max_left c₁ c₂).trans h)
    simp [h1, h2, hm]
  · have hm : ¬ max c₁ c₂ ≤ θ := fun h => h1 ((le_max_left c₁ c₂).trans h)
    simp [h1, h2, hm]

private def roundStep (a θ : ℝ) : ℝ :=
  (⌊a⌋ : ℝ) + stepInd (1 - (a - (⌊a⌋ : ℝ))) θ

private lemma roundStep_eq_floor {a θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    roundStep a θ = (⌊a + θ⌋ : ℝ) := by
  set fa : ℝ := a - (⌊a⌋ : ℝ)
  have hfa0 : 0 ≤ fa := sub_nonneg.mpr (Int.floor_le a)
  have hfa1 : fa < 1 := by linarith [Int.lt_floor_add_one a]
  unfold roundStep stepInd
  split_ifs with h
  · have hfl : ⌊a + θ⌋ = ⌊a⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl]; push_cast; ring
  · have hfl : ⌊a + θ⌋ = ⌊a⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hfl]; ring

private lemma integrableOn_roundStep (a : ℝ) :
    IntegrableOn (roundStep a) (Set.Ioo (0 : ℝ) 1) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add (integrableOn_stepInd _)

private lemma setIntegral_roundStep (a : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, roundStep a θ = a := by
  set fa : ℝ := a - (⌊a⌋ : ℝ)
  have hfa0 : 0 ≤ fa := sub_nonneg.mpr (Int.floor_le a)
  have hfa1 : fa < 1 := by linarith [Int.lt_floor_add_one a]
  unfold roundStep
  have hc : IntegrableOn (fun _ : ℝ => (⌊a⌋ : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  rw [MeasureTheory.integral_add hc (integrableOn_stepInd _)]
  rw [setIntegral_stepInd (by linarith) (by linarith)]
  have hconst : ∫ _θ in Set.Ioo (0 : ℝ) 1, (⌊a⌋ : ℝ) = (⌊a⌋ : ℝ) := by simp
  rw [hconst]; ring

private lemma roundStep_sub_sq_expand (a b θ : ℝ) :
    (roundStep a θ - roundStep b θ) ^ 2 =
      ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 +
      (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * stepInd (1 - (a - (⌊a⌋ : ℝ))) θ +
      (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * stepInd (1 - (b - (⌊b⌋ : ℝ))) θ -
      2 * stepInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ := by
  set Ia := stepInd (1 - (a - (⌊a⌋ : ℝ))) θ
  set Ib := stepInd (1 - (b - (⌊b⌋ : ℝ))) θ
  have hIa2 : Ia ^ 2 = Ia := by dsimp [Ia, stepInd]; split_ifs <;> norm_num
  have hIb2 : Ib ^ 2 = Ib := by dsimp [Ib, stepInd]; split_ifs <;> norm_num
  have hIab : Ia * Ib = stepInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ :=
    stepInd_mul _ _ θ
  unfold roundStep
  calc (((⌊a⌋ : ℝ) + Ia) - ((⌊b⌋ : ℝ) + Ib)) ^ 2
      = ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 + 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) * (Ia - Ib) +
        Ia ^ 2 + Ib ^ 2 - 2 * (Ia * Ib) := by ring
    _ = ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 + (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * Ia +
        (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * Ib - 2 * (Ia * Ib) := by rw [hIa2, hIb2]; ring
    _ = _ := by rw [hIab]

private lemma integrableOn_roundStep_sub_sq (a b : ℝ) :
    IntegrableOn (fun θ => (roundStep a θ - roundStep b θ) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  have heq : (fun θ => (roundStep a θ - roundStep b θ) ^ 2) = fun θ =>
      (((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) ^ 2 +
      (2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) + 1) * stepInd (1 - (a - (⌊a⌋ : ℝ))) θ +
      (1 - 2 * ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) * stepInd (1 - (b - (⌊b⌋ : ℝ))) θ -
      2 * stepInd (max (1 - (a - (⌊a⌋ : ℝ))) (1 - (b - (⌊b⌋ : ℝ)))) θ) := by
    ext θ; exact roundStep_sub_sq_expand a b θ
  rw [heq]
  exact (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      ((integrableOn_stepInd _).const_mul _)).add
      ((integrableOn_stepInd _).const_mul _)).sub
      ((integrableOn_stepInd _).const_mul _)

private lemma setIntegral_roundStep_sub_sq (a b : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, (roundStep a θ - roundStep b θ) ^ 2 = phi (a - b) := by
  set fa : ℝ := a - (⌊a⌋ : ℝ)
  set fb : ℝ := b - (⌊b⌋ : ℝ)
  have hfa0 : 0 ≤ fa := sub_nonneg.mpr (Int.floor_le a)
  have hfa1 : fa < 1 := by linarith [Int.lt_floor_add_one a]
  have hfb0 : 0 ≤ fb := sub_nonneg.mpr (Int.floor_le b)
  have hfb1 : fb < 1 := by linarith [Int.lt_floor_add_one b]
  set d : ℝ := (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)
  have heq : (fun θ => (roundStep a θ - roundStep b θ) ^ 2) = fun θ =>
      (d ^ 2 + (2 * d + 1) * stepInd (1 - fa) θ + (1 - 2 * d) * stepInd (1 - fb) θ -
       2 * stepInd (max (1 - fa) (1 - fb)) θ) := by
    ext θ; exact roundStep_sub_sq_expand a b θ
  rw [heq]
  have hi0 : IntegrableOn (fun _ : ℝ => d ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi1 : IntegrableOn (fun θ => (2 * d + 1) * stepInd (1 - fa) θ) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_stepInd _).const_mul _
  have hi2 : IntegrableOn (fun θ => (1 - 2 * d) * stepInd (1 - fb) θ) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_stepInd _).const_mul _
  have hi3 : IntegrableOn (fun θ => 2 * stepInd (max (1 - fa) (1 - fb)) θ) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_stepInd _).const_mul _
  have hi01 : IntegrableOn (fun θ => d ^ 2 + (2 * d + 1) * stepInd (1 - fa) θ) (Set.Ioo (0 : ℝ) 1) volume :=
    hi0.add hi1
  have hi012 : IntegrableOn
      (fun θ => d ^ 2 + (2 * d + 1) * stepInd (1 - fa) θ + (1 - 2 * d) * stepInd (1 - fb) θ)
      (Set.Ioo (0 : ℝ) 1) volume :=
    hi01.add hi2
  rw [MeasureTheory.integral_sub hi012 hi3,
      MeasureTheory.integral_add hi01 hi2,
      MeasureTheory.integral_add hi0 hi1,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [setIntegral_stepInd (by linarith) (by linarith),
      setIntegral_stepInd (by linarith) (by linarith),
      setIntegral_stepInd (le_max_of_le_left (by linarith)) (max_le (by linarith) (by linarith))]
  have hconst : ∫ _θ in Set.Ioo (0 : ℝ) 1, d ^ 2 = d ^ 2 := by simp
  rw [hconst]
  have hab : a - b = ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) + (fa - fb) := by
    dsimp only [fa, fb]; rw [Int.cast_sub]; ring
  by_cases hcmp : fb ≤ fa
  · have hmax : max (1 - fa) (1 - fb) = 1 - fb := max_eq_right (by linarith)
    have hfl : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hab]
    rw [hmax]; unfold phi; rw [hfl]; dsimp [d]; rw [hab]; push_cast; ring
  · have hlt : fa < fb := not_le.mp hcmp
    have hmax : max (1 - fa) (1 - fb) = 1 - fa := max_eq_left (by linarith)
    have hfl : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hab]
    rw [hmax]; unfold phi; rw [hfl]; dsimp [d]; rw [hab]; push_cast; ring

private lemma rgrad_roundStep {w : Pt → ℝ} {e : Edge} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ((RotorDual.grad (fun p => ⌊w p + θ⌋) e : ℤ) : ℝ) =
      if e.1 then roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2)) θ
      else roundStep (w (e.2.1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ := by
  rcases e with ⟨b, x, y⟩
  cases b <;> simp only [RotorDual.grad, Bool.false_eq_true, ↓reduceIte, Int.cast_sub,
    roundStep_eq_floor hθ0 hθ1]

private lemma integrableOn_edge_roundStep (w : Pt → ℝ) (e : Edge) :
    IntegrableOn (fun θ =>
      (if e.1 then roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2)) θ
       else roundStep (w (e.2.1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
  rcases e with ⟨b, x, y⟩
  cases b
  · simpa using integrableOn_roundStep_sub_sq (w (x, y + 1)) (w (x + 1, y + 1))
  · simpa using integrableOn_roundStep_sub_sq (w (x + 1, y + 1)) (w (x + 1, y))

private lemma setIntegral_edge_roundStep (w : Pt → ℝ) (e : Edge) :
    ∫ θ in Set.Ioo (0 : ℝ) 1,
      (if e.1 then roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2)) θ
       else roundStep (w (e.2.1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ) ^ 2 =
      phi (rgrad w e) := by
  rcases e with ⟨b, x, y⟩
  cases b
  · simpa [rgrad] using setIntegral_roundStep_sub_sq (w (x, y + 1)) (w (x + 1, y + 1))
  · simpa [rgrad] using setIntegral_roundStep_sub_sq (w (x + 1, y + 1)) (w (x + 1, y))

/-! ### Exact continuous convex relaxations (zero integrality gap!) -/

/-- **Zero-gap continuous relaxation of integer capacity `Phi k`**: for any compactly supported
real potential `w` in `verts R` with `w (0, 1) = k`, `(Phi k : ℝ) ≤ ∑ e ∈ edges R, phi (rgrad w e)`. -/
theorem relaxed_capacity_exact {R : ℤ} {k : ℤ} {w : Pt → ℝ}
    (hw : ∀ p, p ∉ RotorDual.verts R → w p = 0) (hw1 : w (0, 1) = (k : ℝ)) :
    (Phi k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, phi (rgrad w e) := by
  let g : Edge → ℝ → ℝ := fun e θ =>
    (if e.1 then roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2)) θ
     else roundStep (w (e.2.1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ) ^ 2
  have hpoint : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, (Phi k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, g e θ := by
    intro θ hθ
    let uθ : Pt → ℤ := fun p => ⌊w p + θ⌋
    have huθ : RotorDual.InBox R uθ := by
      intro p hp
      dsimp [uθ]; rw [hw p hp, zero_add]
      exact Int.floor_eq_zero_iff.mpr ⟨hθ.1.le, hθ.2⟩
    have hu1 : uθ (0, 1) = k := by
      dsimp [uθ]; rw [hw1, Int.floor_eq_iff]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcap : (Phi k : ℤ) ≤ RotorDual.dirichlet uθ := by
      rw [← hu1]; exact capacity_le ⟨R, huθ⟩
    rw [RotorDual.dirichlet_eq huθ] at hcap
    have hcapR : (Phi k : ℝ) ≤ ∑ e ∈ RotorDual.edges R, ((RotorDual.grad uθ e : ℤ) : ℝ) ^ 2 := by
      have hcast : ((Phi k : ℤ) : ℝ) ≤ ((∑ e ∈ RotorDual.edges R, (RotorDual.grad uθ e) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast hcap
      simpa [Int.cast_sum] using hcast
    refine hcapR.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
    dsimp [g]; rw [rgrad_roundStep hθ.1.le hθ.2]
  have hint_sum : IntegrableOn (fun θ => ∑ e ∈ RotorDual.edges R, g e θ) (Set.Ioo (0 : ℝ) 1) volume :=
    integrable_finsetSum _ fun e _ => integrableOn_edge_roundStep w e
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_sum measurableSet_Ioo hpoint
  have hlhs : ∫ _θ in Set.Ioo (0 : ℝ) 1, (Phi k : ℝ) = (Phi k : ℝ) := by simp
  have hrhs : ∫ θ in Set.Ioo (0 : ℝ) 1, ∑ e ∈ RotorDual.edges R, g e θ =
      ∑ e ∈ RotorDual.edges R, phi (rgrad w e) := by
    rw [MeasureTheory.integral_finsetSum _ fun e _ => integrableOn_edge_roundStep w e]
    exact Finset.sum_congr rfl fun e _ => setIntegral_edge_roundStep w e
  linarith

/-- **Zero-gap continuous relaxation of the rotor walk energy `E n - n`**: holds for EVERY
compactly supported real potential `w` in `verts R`, even with non-integer `w (0, 1)`. -/
theorem relaxed_energy_exact (n : ℕ) {R : ℤ} {w : Pt → ℝ}
    (hw : ∀ p, p ∉ RotorDual.verts R → w p = 0) :
    2 * (n : ℝ) * w (0, 1) - ∑ e ∈ RotorDual.edges R, phi (rgrad w e) ≤
      ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by
  let g : Edge → ℝ → ℝ := fun e θ =>
    (if e.1 then roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2)) θ
     else roundStep (w (e.2.1, e.2.2 + 1)) θ - roundStep (w (e.2.1 + 1, e.2.2 + 1)) θ) ^ 2
  have hpoint : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      2 * (n : ℝ) * roundStep (w (0, 1)) θ - ∑ e ∈ RotorDual.edges R, g e θ ≤
        ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by
    intro θ hθ
    let uθ : Pt → ℤ := fun p => ⌊w p + θ⌋
    have huθ : RotorDual.InBox R uθ := by
      intro p hp
      dsimp [uθ]; rw [hw p hp, zero_add]
      exact Int.floor_eq_zero_iff.mpr ⟨hθ.1.le, hθ.2⟩
    have hwk := RotorDual.weak n ⟨R, huθ⟩
    unfold RotorDual.objective at hwk
    rw [RotorDual.dirichlet_eq huθ] at hwk
    have hwkR : 2 * (n : ℝ) * (uθ (0, 1) : ℝ) -
        ∑ e ∈ RotorDual.edges R, ((RotorDual.grad uθ e : ℤ) : ℝ) ^ 2 ≤
        ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by
      have hcast : ((2 * (n : ℤ) * uθ (0, 1) - ∑ e ∈ RotorDual.edges R, (RotorDual.grad uθ e) ^ 2 : ℤ) : ℝ) ≤
          ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hwk
      simpa [Int.cast_sum] using hcast
    have h0 : roundStep (w (0, 1)) θ = (uθ (0, 1) : ℝ) := roundStep_eq_floor hθ.1.le hθ.2
    have hsum : ∑ e ∈ RotorDual.edges R, g e θ =
        ∑ e ∈ RotorDual.edges R, ((RotorDual.grad uθ e : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun e _ => by dsimp [g]; rw [rgrad_roundStep hθ.1.le hθ.2]
    rw [h0, hsum]; exact hwkR
  have hint_l : IntegrableOn (fun θ => 2 * (n : ℝ) * roundStep (w (0, 1)) θ) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_roundStep _).const_mul _
  have hint_r : IntegrableOn (fun θ => ∑ e ∈ RotorDual.edges R, g e θ) (Set.Ioo (0 : ℝ) 1) volume :=
    integrable_finsetSum _ fun e _ => integrableOn_edge_roundStep w e
  have hmono : ∫ θ in Set.Ioo (0 : ℝ) 1,
      (2 * (n : ℝ) * roundStep (w (0, 1)) θ - ∑ e ∈ RotorDual.edges R, g e θ) ≤
      ∫ _θ in Set.Ioo (0 : ℝ) 1, ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) :=
    MeasureTheory.setIntegral_mono_on (hint_l.sub hint_r)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpoint
  have hlhs_eval : ∫ θ in Set.Ioo (0 : ℝ) 1,
      (2 * (n : ℝ) * roundStep (w (0, 1)) θ - ∑ e ∈ RotorDual.edges R, g e θ) =
      2 * (n : ℝ) * w (0, 1) - ∑ e ∈ RotorDual.edges R, phi (rgrad w e) := by
    rw [MeasureTheory.integral_sub hint_l hint_r, MeasureTheory.integral_const_mul,
        setIntegral_roundStep,
        MeasureTheory.integral_finsetSum _ fun e _ => integrableOn_edge_roundStep w e]
    congr 1
    exact Finset.sum_congr rfl fun e _ => setIntegral_edge_roundStep w e
  have hrhs_eval : ∫ _θ in Set.Ioo (0 : ℝ) 1, ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) =
      ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by simp
  linarith

/-! ### Exact Fenchel–Young duality and sharp linear upper/lower deficit bounds -/

/-- Pointwise Fenchel–Young inequality for `phi`: `2 a t ≤ phi a + (t^2 - dist(t, ℤ)^2)`. -/
theorem fenchel_young_phi (a t : ℝ) :
    2 * a * t ≤ phi a + (t ^ 2 - (t - (round t : ℝ)) ^ 2) := by
  have hnear : ∀ m : ℤ, (t - (round t : ℝ)) ^ 2 ≤ (t - (m : ℝ)) ^ 2 := by
    intro m
    have h1 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have h2 : |t - (round t : ℝ)| ≤ |t - (m : ℝ)| := by
      by_cases hm : m = round t
      · subst hm; exact le_rfl
      · have hdist : (1 : ℝ) ≤ |(round t : ℝ) - (m : ℝ)| := by
          have hZ : (1 : ℤ) ≤ |round t - m| := by
            rcases lt_or_gt_of_ne hm with h | h
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          have hR : (1 : ℝ) ≤ ((|round t - m| : ℤ) : ℝ) := by exact_mod_cast hZ
          simpa [Int.cast_abs] using hR
        have htri : |(round t : ℝ) - (m : ℝ)| ≤ |t - (round t : ℝ)| + |t - (m : ℝ)| := by
          have hid : (round t : ℝ) - (m : ℝ) = -(t - (round t : ℝ)) + (t - (m : ℝ)) := by ring
          rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_neg])
        linarith
    have hsq : |t - (round t : ℝ)| ^ 2 ≤ |t - (m : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    simpa [sq_abs] using hsq
  set m : ℤ := ⌊a⌋
  set f : ℝ := a - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le a)
  have hf1 : 0 ≤ 1 - f := by linarith [Int.lt_floor_add_one a]
  have hm0 := hnear m
  have hm1 := hnear (m + 1)
  have ha : a = (1 - f) * (m : ℝ) + f * ((m : ℝ) + 1) := by dsimp [f]; ring
  have hphi := phi_eq_convex_comb a
  have hcomb : (1 - f) * ((t - (m : ℝ)) ^ 2 - (t - (round t : ℝ)) ^ 2) +
      f * ((t - ((m : ℝ) + 1)) ^ 2 - (t - (round t : ℝ)) ^ 2) ≥ 0 :=
    add_nonneg (mul_nonneg hf1 (sub_nonneg.mpr hm0))
      (mul_nonneg hf0 (by push_cast at hm1; exact sub_nonneg.mpr hm1))
  nlinarith [ha, hphi, hcomb]

lemma Ginf_nonneg (p : Pt) : 0 ≤ Ginf p := by
  rcases p with ⟨x, y⟩
  by_cases hy : y ≤ 0
  · rw [Ginf_zero hy]
  · have hy1 : 1 ≤ y := by omega
    by_contra hlt
    have hneg : Ginf (x, y) < 0 := not_le.mp hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (6 / (-Ginf (x, y)))
    let R : ℕ := max (max x.natAbs y.natAbs) M + 1
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have h_eps : 6 / (R : ℝ) < -Ginf (x, y) := by
      have hMR : (M : ℝ) < (R : ℝ) := by exact_mod_cast (by dsimp [R]; omega : M < R)
      have hgt : 6 / (-Ginf (x, y)) < (R : ℝ) := hM.trans hMR
      rw [div_lt_iff₀ hR_pos]
      have := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hgt
      linarith
    have hnn_all : ∀ q : Pt, 0 ≤ Ginf q + 6 / (R : ℝ) := by
      apply box_min_nonneg (R := R)
      · intro q hq
        by_cases hqy : q.2 ≤ 0
        · rw [Ginf_zero hqy]; positivity
        · have hqy1 : 1 ≤ q.2 := by omega
          have hbig : (R : ℝ) ≤ max |(q.1 : ℝ)| (q.2 : ℝ) := by
            simp only [box, mem_product, mem_Icc] at hq
            have hZ : (R : ℤ) ≤ max |q.1| q.2 := by
              rcases le_or_gt 0 q.1 with hqx | hqx
              · rw [abs_of_nonneg hqx]; simp only [le_max_iff]; omega
              · rw [abs_of_neg hqx]; simp only [le_max_iff]; omega
            have hRcast : (R : ℝ) ≤ ((max |q.1| q.2 : ℤ) : ℝ) := by exact_mod_cast hZ
            simpa [Int.cast_max, Int.cast_abs] using hRcast
          have hinv := Ginf_le_inv hqy1 (x := q.1)
          have hle : |Ginf q| ≤ 6 / (R : ℝ) := by
            have h2 : |Ginf q| ≤ 2 / (R : ℝ) :=
              hinv.trans (div_le_div_of_nonneg_left (by norm_num) hR_pos hbig)
            have h4 : (2 : ℝ) / (R : ℝ) ≤ 6 / (R : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hR_pos.le
            exact h2.trans h4
          linarith [(abs_le.mp hle).1]
      · intro q hq
        have hqy : 1 ≤ q.2 := (mem_Icc.mp (mem_product.mp hq).2).1
        have hlap : lap (fun p => Ginf p + 6 / (R : ℝ)) q = lap Ginf q := by
          unfold lap; ring
        rw [hlap, Ginf_lap hqy]; split_ifs <;> norm_num
    linarith [hnn_all (x, y)]

private lemma GR_le_q0 {R : ℕ} (hR : 1 ≤ R) : GR R (0, 1) ≤ q 0 := by
  have hrepr := green_repr hR (f := Ginf) (fun x => Ginf_zero le_rfl)
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
  have hsum_lap : ∑ v ∈ box R, GR R v * lap Ginf v = GR R (0, 1) := by
    have hcongr : ∑ v ∈ box R, GR R v * lap Ginf v =
        ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
      rw [Ginf_lap hy]; by_cases he : v = (0, 1) <;> simp [he]
    rw [hcongr, Finset.sum_ite_eq', if_pos h01]
  have hnn : 0 ≤ ∑ w ∈ outerPlus R, Ginf w * pR R w := by
    apply Finset.sum_nonneg
    intro w _
    exact mul_nonneg (Ginf_nonneg w) (pR_nonneg R w)
  have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
  linarith

private lemma sum_rgrad_GR_mul {R : ℕ} (hR : 1 ≤ R) {f : Pt → ℝ}
    (hf : ∀ p, p ∉ box R → f p = 0) :
    ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad f e = f (0, 1) := by
  change ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad f e = f (0, 1)
  rw [rby_parts_lap R hf (GR R)]
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
  have hcongr : ∑ v ∈ box R, lap (GR R) v * f v = ∑ v ∈ box R, if v = (0, 1) then f (0, 1) else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [GR_lap hv]; by_cases he : v = (0, 1) <;> simp [he]
  rw [hcongr, Finset.sum_ite_eq', if_pos h01]

/-- **Exact finite-box Fenchel dual lower bound on the energy deficit**: for any box `R ≥ 1`
containing an optimal potential `u` (`RotorDual.best n u` with support in `verts R`), the sum of
squared nearest-integer distances of `n * rgrad (GR R)` over `edges (R + 1)` lower-bounds
`n^2 * q 0 - (E n - n)`. -/
theorem dual_deficit_lower {n : ℕ} {R : ℕ} (hR : 1 ≤ R)
    {u : Pt → ℤ} (hu : RotorDual.best n u) (hBox : RotorDual.InBox (R : ℤ) u) :
    ∑ e ∈ RotorDual.edges ((R : ℤ) + 1),
      ((n : ℝ) * rgrad (GR R) e - (round ((n : ℝ) * rgrad (GR R) e) : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by
  have hBox1 : RotorDual.InBox ((R : ℤ) + 1) u := RotorDual.in_larger hBox (by omega)
  have hu_off : ∀ p, p ∉ box R → (u p : ℝ) = 0 := fun p hp => by
    have hv : p ∉ RotorDual.verts (R : ℤ) := by
      intro hm; apply hp; simp only [box, RotorDual.verts, mem_product, mem_Icc] at hm ⊢; omega
    simp [hBox p hv]
  have hgreen_u : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1),
      rgrad (GR R) e * rgrad (fun p => (u p : ℝ)) e = (u (0, 1) : ℝ) :=
    sum_rgrad_GR_mul hR hu_off
  have hgreen_G : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (rgrad (GR R) e) ^ 2 = GR R (0, 1) := by
    simpa [sq] using sum_rgrad_GR_mul hR (fun p hp => GR_off hp)
  have hfy : ∀ e ∈ RotorDual.edges ((R : ℤ) + 1),
      2 * (n : ℝ) * (rgrad (GR R) e * rgrad (fun p => (u p : ℝ)) e) ≤
        ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 +
        ((n : ℝ) ^ 2 * (rgrad (GR R) e) ^ 2 -
          ((n : ℝ) * rgrad (GR R) e - (round ((n : ℝ) * rgrad (GR R) e) : ℝ)) ^ 2) := by
    intro e _
    have h := fenchel_young_phi ((RotorDual.grad u e : ℤ) : ℝ) ((n : ℝ) * rgrad (GR R) e)
    rw [phi_int] at h
    have hgu : rgrad (fun p => (u p : ℝ)) e = ((RotorDual.grad u e : ℤ) : ℝ) := by
      rcases e with ⟨b, x, y⟩; cases b <;> simp [rgrad, RotorDual.grad]
    rw [hgu]
    linarith [show ((n : ℝ) * rgrad (GR R) e) ^ 2 = (n : ℝ) ^ 2 * (rgrad (GR R) e) ^ 2 by ring]
  have hsum := Finset.sum_le_sum hfy
  rw [← Finset.mul_sum, hgreen_u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hgreen_G] at hsum
  have hatt : ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) =
      2 * (n : ℝ) * (u (0, 1) : ℝ) -
        ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 := by
    have h1 := RotorDual.attained hu
    unfold RotorDual.objective at h1
    rw [RotorDual.dirichlet_eq hBox1] at h1
    have hcast : ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) =
        ((2 * (n : ℤ) * u (0, 1) - ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (RotorDual.grad u e) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    simpa [Int.cast_sum] using hcast
  have hGR_le := GR_le_q0 hR
  nlinarith

/-- Edge cardinality upper bound: `(edges S).card ≤ 4 * (S + 1)^2` for `1 ≤ S`. -/
private lemma edges_card_le_four_sq {S : ℤ} (hS : 1 ≤ S) :
    ((RotorDual.edges S).card : ℝ) ≤ 4 * ((S : ℝ) + 1) ^ 2 := by
  have hcard : (RotorDual.edges S).card ≤ (RotorDual.hedges S).card + (RotorDual.vedges S).card :=
    Finset.card_union_le _ _
  have hh : (RotorDual.hedges S).card = (2 * S).toNat * (S + 1).toNat := by
    simp only [RotorDual.hedges, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    congr 1 <;> omega
  have hv : (RotorDual.vedges S).card = (2 * S + 1).toNat * S.toNat := by
    simp only [RotorDual.vedges, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    congr 1 <;> omega
  have hnat : ((RotorDual.edges S).card : ℤ) ≤ 4 * (S + 1) ^ 2 := by
    have h1 : ((RotorDual.edges S).card : ℤ) ≤
        ((2 * S).toNat : ℤ) * ((S + 1).toNat : ℤ) + ((2 * S + 1).toNat : ℤ) * (S.toNat : ℤ) := by
      have := hcard; rw [hh, hv] at this; exact_mod_cast this
    have h2 : ((2 * S).toNat : ℤ) = 2 * S := by omega
    have h3 : ((S + 1).toNat : ℤ) = S + 1 := by omega
    have h4 : ((2 * S + 1).toNat : ℤ) = 2 * S + 1 := by omega
    have h5 : (S.toNat : ℤ) = S := by omega
    rw [h2, h3, h4, h5] at h1
    nlinarith
  exact_mod_cast hnat

/-- **Hardy-free sharp linear upper bound on the energy deficit**: plugging `w = n • GR R` into
`relaxed_energy_exact` with `R = ⌊√(144 n)⌋ + 2` improves the linear upper constant from `20608`
down to `400` without using the 2D Hardy inequality. -/
theorem energyDeficit_sharp_upper {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) ≤ 400 * (n : ℝ) := by
  let s : ℕ := Nat.sqrt (144 * n)
  let R : ℕ := s + 2
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  let w : Pt → ℝ := fun p => (n : ℝ) * GR R p
  have hw : ∀ p, p ∉ RotorDual.verts ((R : ℤ) + 1) → w p = 0 := by
    intro p hp
    have hnb : p ∉ box R := by
      intro hb; apply hp
      simp only [box, RotorDual.verts, mem_product, mem_Icc] at hb ⊢; omega
    simp [w, GR_off hnb]
  have hrel := relaxed_energy_exact n hw
  have hgrad_w : ∀ e : Edge, rgrad w e = (n : ℝ) * rgrad (GR R) e := by
    intro ⟨b, x, y⟩; cases b <;> simp [w, rgrad] <;> ring
  have hphi_le : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), phi (rgrad w e) ≤
      (n : ℝ) ^ 2 * GR R (0, 1) + (1 / 4 : ℝ) * ((RotorDual.edges ((R : ℤ) + 1)).card : ℝ) := by
    have h1 : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), phi (rgrad w e) ≤
        ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), ((rgrad w e) ^ 2 + 1 / 4) :=
      Finset.sum_le_sum fun e _ => phi_le_sq_add_quarter _
    have h2 : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), ((rgrad w e) ^ 2 + 1 / 4) =
        (n : ℝ) ^ 2 * (∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (rgrad (GR R) e) ^ 2) +
        (1 / 4 : ℝ) * ((RotorDual.edges ((R : ℤ) + 1)).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (1 / 4 : ℝ)]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [hgrad_w e]; ring
    have hgreen_G : ∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (rgrad (GR R) e) ^ 2 = GR R (0, 1) := by
      simpa [sq] using sum_rgrad_GR_mul hR1 (fun p hp => GR_off hp)
    rw [hgreen_G] at h2
    linarith
  have hcard := edges_card_le_four_sq (S := (R : ℤ) + 1) (by omega)
  have hsub := (abs_le.mp (Ginf_sub_GR hR1)).2
  have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
  have hs_le : s * s ≤ 144 * n := Nat.sqrt_le (144 * n)
  have hs_gt : 144 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (144 * n)
  have hs_lin : s ≤ 12 * n := by
    have h1 : 144 * n ≤ (12 * n) * (12 * n) := by nlinarith
    exact (Nat.sqrt_le_sqrt h1).trans (by rw [Nat.sqrt_eq])
  have hRp_pos : (0 : ℝ) < ((R : ℝ) + 1) := by positivity
  have hRp_sq_ge : 144 * (n : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by
    have hZ : (144 * n : ℕ) ≤ (s + 3) * (s + 3) := by nlinarith
    have hR_eq : (R : ℝ) + 1 = ((s + 3 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
    rw [hR_eq, sq]; exact_mod_cast hZ
  have hR2_sq_le : (((R : ℤ) + 1 : ℤ) : ℝ) + 1 ≤ (s : ℝ) + 4 := by
    dsimp [R]; push_cast; linarith
  have hR2_sq_bound : ((((R : ℤ) + 1 : ℤ) : ℝ) + 1) ^ 2 ≤ 240 * (n : ℝ) + 16 := by
    have hZ : (s + 4) * (s + 4) ≤ 240 * n + 16 := by nlinarith
    have hR_eq : ((((R : ℤ) + 1 : ℤ) : ℝ) + 1) = ((s + 4 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
    rw [hR_eq, sq]; exact_mod_cast hZ
  have hterm1 : (n : ℝ) ^ 2 * (q 0 - GR R (0, 1)) ≤ 143 * (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have h1 : (n : ℝ) ^ 2 * (q 0 - GR R (0, 1)) ≤ (n : ℝ) ^ 2 * (20480 / ((R : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    have h2 : (n : ℝ) ^ 2 * (20480 / ((R : ℝ) + 1) ^ 2) ≤ 143 * (n : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hRp_pos)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact h1.trans h2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw0 : w (0, 1) = (n : ℝ) * GR R (0, 1) := rfl
  nlinarith

/-! ### Exact left-right symmetric clamped minimizers of `Phi k` -/

private lemma dirichlet_mirror {R : ℤ} {v : Pt → ℤ} (hR : RotorDual.InBox R v) :
    RotorDual.dirichlet (fun p => v (-p.1, p.2)) = RotorDual.dirichlet v := by
  let vm : Pt → ℤ := fun p => v (-p.1, p.2)
  set S : ℤ := max R 0 + 2
  have hvS : RotorDual.InBox S v := RotorDual.in_larger hR (by omega)
  have hvmR : RotorDual.InBox (max R 0 + 1) vm := by
    intro ⟨x, y⟩ hp; dsimp [vm]; apply hR
    intro hm; apply hp; simp only [RotorDual.verts, mem_product, mem_Icc] at hm ⊢; omega
  have hvmS : RotorDual.InBox S vm := RotorDual.in_larger hvmR (by omega)
  have hdisj : Disjoint (RotorDual.hedges S) (RotorDual.vedges S) := by
    rw [Finset.disjoint_left]
    intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := by simp only [RotorDual.hedges, mem_product, mem_singleton] at h1; exact h1.1
    have hb2 : b = false := by simp only [RotorDual.vedges, mem_product, mem_singleton] at h2; exact h2.1
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  rw [RotorDual.dirichlet_eq hvmS, RotorDual.dirichlet_eq hvS,
      RotorDual.edges, Finset.sum_union hdisj, Finset.sum_union hdisj]
  congr 1
  · let Hcore : Finset Edge := ({true} : Finset Bool) ×ˢ (Icc (-S) (S - 2) ×ˢ Icc 0 S)
    have hsub : Hcore ⊆ RotorDual.hedges S := by
      intro ⟨b, x, y⟩ hm
      simp only [Hcore, RotorDual.hedges, mem_product, mem_singleton, mem_Icc] at hm ⊢
      exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
    have hzero_vm : ∀ e ∈ RotorDual.hedges S, e ∉ Hcore → (RotorDual.grad vm e) ^ 2 = 0 := by
      intro ⟨b, x, y⟩ hm hnc
      simp only [RotorDual.hedges, mem_product, mem_singleton, mem_Icc] at hm
      have hx : x = S - 1 := by
        by_contra hne; apply hnc
        simp only [Hcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
      rcases hm with ⟨rfl, _, _⟩
      have h1 : vm (x + 1, y + 1) = 0 := hvmR _ (by simp [RotorDual.verts]; omega)
      have h2 : vm (x + 1, y) = 0 := hvmR _ (by simp [RotorDual.verts]; omega)
      simp [RotorDual.grad, h1, h2]
    have hzero_v : ∀ e ∈ RotorDual.hedges S, e ∉ Hcore → (RotorDual.grad v e) ^ 2 = 0 := by
      intro ⟨b, x, y⟩ hm hnc
      simp only [RotorDual.hedges, mem_product, mem_singleton, mem_Icc] at hm
      have hx : x = S - 1 := by
        by_contra hne; apply hnc
        simp only [Hcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
      rcases hm with ⟨rfl, _, _⟩
      have h1 : v (x + 1, y + 1) = 0 := hR _ (by simp [RotorDual.verts]; omega)
      have h2 : v (x + 1, y) = 0 := hR _ (by simp [RotorDual.verts]; omega)
      simp [RotorDual.grad, h1, h2]
    rw [← Finset.sum_subset hsub hzero_vm, ← Finset.sum_subset hsub hzero_v]
    refine Finset.sum_bij (fun e _ => (true, -e.2.1 - 2, e.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨b, x, y⟩ hm
      simp only [Hcore, mem_product, mem_singleton, mem_Icc] at hm ⊢
      exact ⟨trivial, ⟨by omega, by omega⟩, hm.2.2⟩
    · intro ⟨b1, x1, y1⟩ h1 ⟨b2, x2, y2⟩ h2 heq
      simp only [Hcore, mem_product, mem_singleton] at h1 h2
      rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, hx, hy⟩
      have hx' : x1 = x2 := by omega
      subst hx'; subst hy; rfl
    · intro ⟨b, x, y⟩ hm
      simp only [Hcore, mem_product, mem_singleton, mem_Icc] at hm
      rcases hm with ⟨rfl, hx, hy⟩
      refine ⟨(true, -x - 2, y), ?_, ?_⟩
      · simp only [Hcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨trivial, ⟨by omega, by omega⟩, hy⟩
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · intro ⟨b, x, y⟩ hm
      simp only [Hcore, mem_product, mem_singleton] at hm
      rcases hm with ⟨rfl, _⟩
      simp only [RotorDual.grad, ↓reduceIte, vm]
      have h1 : -(x + 1) = -x - 2 + 1 := by omega
      rw [h1]
  · let Vcore : Finset Edge := ({false} : Finset Bool) ×ˢ (Icc (-S) (S - 1) ×ˢ Icc 0 (S - 1))
    have hsub : Vcore ⊆ RotorDual.vedges S := by
      intro ⟨b, x, y⟩ hm
      simp only [Vcore, RotorDual.vedges, mem_product, mem_singleton, mem_Icc] at hm ⊢
      exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
    have hzero_vm : ∀ e ∈ RotorDual.vedges S, e ∉ Vcore → (RotorDual.grad vm e) ^ 2 = 0 := by
      intro ⟨b, x, y⟩ hm hnc
      simp only [RotorDual.vedges, mem_product, mem_singleton, mem_Icc] at hm
      have hx : x = S := by
        by_contra hne; apply hnc
        simp only [Vcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
      rcases hm with ⟨rfl, _, _⟩
      have h1 : vm (x, y + 1) = 0 := hvmR _ (by simp [RotorDual.verts]; omega)
      have h2 : vm (x + 1, y + 1) = 0 := hvmR _ (by simp [RotorDual.verts]; omega)
      simp [RotorDual.grad, h1, h2]
    have hzero_v : ∀ e ∈ RotorDual.vedges S, e ∉ Vcore → (RotorDual.grad v e) ^ 2 = 0 := by
      intro ⟨b, x, y⟩ hm hnc
      simp only [RotorDual.vedges, mem_product, mem_singleton, mem_Icc] at hm
      have hx : x = S := by
        by_contra hne; apply hnc
        simp only [Vcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨hm.1, ⟨hm.2.1.1, by omega⟩, hm.2.2⟩
      rcases hm with ⟨rfl, _, _⟩
      have h1 : v (x, y + 1) = 0 := hR _ (by simp [RotorDual.verts]; omega)
      have h2 : v (x + 1, y + 1) = 0 := hR _ (by simp [RotorDual.verts]; omega)
      simp [RotorDual.grad, h1, h2]
    rw [← Finset.sum_subset hsub hzero_vm, ← Finset.sum_subset hsub hzero_v]
    refine Finset.sum_bij (fun e _ => (false, -e.2.1 - 1, e.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨b, x, y⟩ hm
      simp only [Vcore, mem_product, mem_singleton, mem_Icc] at hm ⊢
      exact ⟨trivial, ⟨by omega, by omega⟩, hm.2.2⟩
    · intro ⟨b1, x1, y1⟩ h1 ⟨b2, x2, y2⟩ h2 heq
      simp only [Vcore, mem_product, mem_singleton] at h1 h2
      rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, hx, hy⟩
      have hx' : x1 = x2 := by omega
      subst hx'; subst hy; rfl
    · intro ⟨b, x, y⟩ hm
      simp only [Vcore, mem_product, mem_singleton, mem_Icc] at hm
      rcases hm with ⟨rfl, hx, hy⟩
      refine ⟨(false, -x - 1, y), ?_, ?_⟩
      · simp only [Vcore, mem_product, mem_singleton, mem_Icc]
        exact ⟨trivial, ⟨by omega, by omega⟩, hy⟩
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · intro ⟨b, x, y⟩ hm
      simp only [Vcore, mem_product, mem_singleton] at hm
      rcases hm with ⟨rfl, _⟩
      simp only [RotorDual.grad, Bool.false_eq_true, ↓reduceIte, vm]
      have h1 : -x = -x - 1 + 1 := by omega
      have h2 : -(x + 1) = -x - 1 := by omega
      rw [h1, h2]; ring

private lemma clamp_grad_sq_le (a b k : ℤ) (hk : 0 ≤ k) :
    (min (max a 0) k - min (max b 0) k) ^ 2 ≤ (a - b) ^ 2 := by
  have hlow : -|a - b| ≤ min (max a 0) k - min (max b 0) k := by
    rcases le_or_gt 0 (a - b) with h | h
    · rw [abs_of_nonneg h]; simp only [min_def, max_def]; split_ifs <;> omega
    · rw [abs_of_neg h]; simp only [min_def, max_def]; split_ifs <;> omega
  have hhi : min (max a 0) k - min (max b 0) k ≤ |a - b| := by
    rcases le_or_gt 0 (a - b) with h | h
    · rw [abs_of_nonneg h]; simp only [min_def, max_def]; split_ifs <;> omega
    · rw [abs_of_neg h]; simp only [min_def, max_def]; split_ifs <;> omega
  nlinarith [sq_abs (a - b)]

/-- Every `Phi k` (`k ≥ 0`) is attained by an **exact left-right symmetric** compact integer
potential `u` satisfying `u(-x, y) = u(x, y)` and `0 ≤ u p ≤ k` everywhere. -/
theorem capacity_attained_clamped_sym {k : ℤ} (hk : 0 ≤ k) :
    ∃ u : Pt → ℤ, RotorDual.Compact u ∧ u (0, 1) = k ∧
      RotorDual.dirichlet u = (Phi k : ℤ) ∧
      (∀ p : Pt, 0 ≤ u p ∧ u p ≤ k) ∧
      (∀ x y : ℤ, u (-x, y) = u (x, y)) := by
  obtain ⟨u0, ⟨R, hR⟩, hu0_1, hdir0⟩ := capacity_attained k
  let v : Pt → ℤ := fun p => min (max (u0 p) 0) k
  have hvBox : RotorDual.InBox R v := by
    intro p hp; simp only [v, hR p hp, min_def, max_def]; split_ifs <;> omega
  have hv1 : v (0, 1) = k := by simp only [v, hu0_1, min_def, max_def]; split_ifs <;> omega
  have hv_le : RotorDual.dirichlet v ≤ RotorDual.dirichlet u0 := by
    rw [RotorDual.dirichlet_eq hvBox, RotorDual.dirichlet_eq hR]
    apply Finset.sum_le_sum
    intro ⟨b, x, y⟩ _
    cases b <;> exact clamp_grad_sq_le _ _ k hk
  have hv_eq : RotorDual.dirichlet v = (Phi k : ℤ) := by
    have hge := capacity_le ⟨R, hvBox⟩
    rw [hv1] at hge; omega
  let vm : Pt → ℤ := fun p => v (-p.1, p.2)
  set R1 : ℤ := max R 0 + 1
  have hvBox1 : RotorDual.InBox R1 v := RotorDual.in_larger hvBox (by omega)
  have hvmBox : RotorDual.InBox R1 vm := by
    intro ⟨x, y⟩ hp
    dsimp [vm]
    apply hvBox
    intro hm
    apply hp
    simp only [RotorDual.verts, mem_product, mem_Icc] at hm ⊢
    omega
  have hvm_eq : RotorDual.dirichlet vm = (Phi k : ℤ) := by
    rw [dirichlet_mirror hvBox, hv_eq]
  let us : Pt → ℤ := fun p => (v p + vm p) / 2
  let uc : Pt → ℤ := fun p => (v p + vm p + 1) / 2
  have husBox : RotorDual.InBox R1 us := by
    intro p hp; dsimp [us]; rw [hvBox1 p hp, hvmBox p hp]; omega
  have hucBox : RotorDual.InBox R1 uc := by
    intro p hp; dsimp [uc]; rw [hvBox1 p hp, hvmBox p hp]; omega
  have hus1 : us (0, 1) = k := by dsimp [us, vm]; simp only [hv1]; omega
  have huc1 : uc (0, 1) = k := by dsimp [uc, vm]; simp only [hv1]; omega
  have hpar : RotorDual.dirichlet us + RotorDual.dirichlet uc ≤
      RotorDual.dirichlet v + RotorDual.dirichlet vm := by
    rw [RotorDual.dirichlet_eq husBox, RotorDual.dirichlet_eq hucBox,
        RotorDual.dirichlet_eq hvBox1, RotorDual.dirichlet_eq hvmBox,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ⟨b, x, y⟩ _
    have hpt : ∀ a₁ a₂ b₁ b₂ : ℤ,
        ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) ^ 2 + ((a₁ + a₂ + 1) / 2 - (b₁ + b₂ + 1) / 2) ^ 2 ≤
        (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
      intro a₁ a₂ b₁ b₂
      have h3 : (a₁ + a₂) % 2 = 0 ∨ (a₁ + a₂) % 2 = 1 := by omega
      have h4 : (b₁ + b₂) % 2 = 0 ∨ (b₁ + b₂) % 2 = 1 := by omega
      have h5 : 2 * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) =
          ((a₁ + a₂) - (b₁ + b₂)) ^ 2 + ((a₁ - a₂) - (b₁ - b₂)) ^ 2 := by ring
      rcases h3 with ha | ha <;> rcases h4 with hb | hb
      · have hq1 : (a₁ + a₂ + 1) / 2 = (a₁ + a₂) / 2 := by omega
        have hq2 : (b₁ + b₂ + 1) / 2 = (b₁ + b₂) / 2 := by omega
        have hd : (a₁ + a₂) - (b₁ + b₂) = 2 * ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) := by omega
        rw [hd] at h5
        rw [hq1, hq2]; nlinarith [sq_nonneg ((a₁ - a₂) - (b₁ - b₂))]
      · have hq1 : (a₁ + a₂ + 1) / 2 = (a₁ + a₂) / 2 := by omega
        have hq2 : (b₁ + b₂ + 1) / 2 = (b₁ + b₂) / 2 + 1 := by omega
        have hd : (a₁ + a₂) - (b₁ + b₂) = 2 * ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) - 1 := by omega
        have hne : (a₁ - a₂) - (b₁ - b₂) ≠ 0 := by omega
        have hsq1 : 1 ≤ ((a₁ - a₂) - (b₁ - b₂)) ^ 2 := by
          rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        rw [hd] at h5
        rw [hq1, hq2]; nlinarith
      · have hq1 : (a₁ + a₂ + 1) / 2 = (a₁ + a₂) / 2 + 1 := by omega
        have hq2 : (b₁ + b₂ + 1) / 2 = (b₁ + b₂) / 2 := by omega
        have hd : (a₁ + a₂) - (b₁ + b₂) = 2 * ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) + 1 := by omega
        have hne : (a₁ - a₂) - (b₁ - b₂) ≠ 0 := by omega
        have hsq1 : 1 ≤ ((a₁ - a₂) - (b₁ - b₂)) ^ 2 := by
          rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        rw [hd] at h5
        rw [hq1, hq2]; nlinarith
      · have hq1 : (a₁ + a₂ + 1) / 2 = (a₁ + a₂) / 2 + 1 := by omega
        have hq2 : (b₁ + b₂ + 1) / 2 = (b₁ + b₂) / 2 + 1 := by omega
        have hd : (a₁ + a₂) - (b₁ + b₂) = 2 * ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) := by omega
        rw [hd] at h5
        rw [hq1, hq2]; nlinarith [sq_nonneg ((a₁ - a₂) - (b₁ - b₂))]
    cases b <;> exact hpt _ _ _ _
  have hus_ge := capacity_le ⟨R1, husBox⟩
  have huc_ge := capacity_le ⟨R1, hucBox⟩
  rw [hus1] at hus_ge
  rw [huc1] at huc_ge
  have hus_eq : RotorDual.dirichlet us = (Phi k : ℤ) := by omega
  refine ⟨us, ⟨R1, husBox⟩, hus1, hus_eq, ?_, ?_⟩
  · intro p
    have hv_b : ∀ q : Pt, 0 ≤ v q ∧ v q ≤ k := fun q => by
      simp only [v, min_def, max_def]; split_ifs <;> omega
    have h1 := hv_b p
    have h2 := hv_b (-p.1, p.2)
    dsimp [us, vm]; omega
  · intro x y; dsimp [us, vm]; simp only [neg_neg, add_comm]

/-! ### Exact, zero-constant amplitude-scaling slope inequalities for `Phi k` -/

private lemma phi_scale_up {k : ℕ} (hk : 1 ≤ k) {d : ℤ} (hd : |d| ≤ (k : ℤ)) :
    phi (((k : ℝ) + 1) / (k : ℝ) * (d : ℝ)) =
      (1 + 2 / (k : ℝ)) * (d : ℝ) ^ 2 + (|d| : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set m : ℤ := |d|
  have hm0 : 0 ≤ m := abs_nonneg d
  have hmk : m ≤ (k : ℤ) := hd
  have hm_cast : (|d| : ℝ) = (m : ℝ) := by dsimp [m]; exact_mod_cast rfl
  have hphi_abs : phi (((k : ℝ) + 1) / (k : ℝ) * (d : ℝ)) =
      phi (((k : ℝ) + 1) / (k : ℝ) * (m : ℝ)) := by
    rcases le_or_gt 0 d with h | h
    · have hm : m = d := abs_of_nonneg h; rw [hm]
    · have hm : m = -d := abs_of_neg h
      rw [hm, Int.cast_neg, mul_neg, phi_neg]
  have hsq : (d : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    have hZ : d ^ 2 = m ^ 2 := by dsimp [m]; exact (sq_abs d).symm
    exact_mod_cast hZ
  rw [hphi_abs, hsq, hm_cast]
  by_cases heq : m = (k : ℤ)
  · rw [heq, Int.cast_natCast]
    have hval : ((k : ℝ) + 1) / (k : ℝ) * (k : ℝ) = (((k : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [hval, phi_int]; push_cast; field_simp [hk_pos.ne']; ring
  · have hlt : m < (k : ℤ) := lt_of_le_of_ne hmk heq
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hm_lt : (m : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    have hsplit : ((k : ℝ) + 1) / (k : ℝ) * (m : ℝ) = (m : ℝ) + (m : ℝ) / (k : ℝ) := by
      field_simp [hk_pos.ne']
    have hfl : ⌊((k : ℝ) + 1) / (k : ℝ) * (m : ℝ)⌋ = m := by
      rw [hsplit, Int.floor_eq_iff]
      constructor
      · linarith [div_nonneg hm_nn hk_pos.le]
      · have hdiv : (m : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hm_lt
        linarith
    unfold phi; rw [hfl, hsplit]; ring

private lemma phi_scale_down {k : ℕ} (hk : 1 ≤ k) {d : ℤ} (hd : |d| ≤ (k : ℤ)) :
    phi (((k : ℝ) - 1) / (k : ℝ) * (d : ℝ)) =
      (1 - 2 / (k : ℝ)) * (d : ℝ) ^ 2 + (|d| : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set m : ℤ := |d|
  have hm0 : 0 ≤ m := abs_nonneg d
  have hmk : m ≤ (k : ℤ) := hd
  have hm_cast : (|d| : ℝ) = (m : ℝ) := by dsimp [m]; exact_mod_cast rfl
  have hphi_abs : phi (((k : ℝ) - 1) / (k : ℝ) * (d : ℝ)) =
      phi (((k : ℝ) - 1) / (k : ℝ) * (m : ℝ)) := by
    rcases le_or_gt 0 d with h | h
    · have hm : m = d := abs_of_nonneg h; rw [hm]
    · have hm : m = -d := abs_of_neg h
      rw [hm, Int.cast_neg, mul_neg, phi_neg]
  have hsq : (d : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    have hZ : d ^ 2 = m ^ 2 := by dsimp [m]; exact (sq_abs d).symm
    exact_mod_cast hZ
  rw [hphi_abs, hsq, hm_cast]
  by_cases h0 : m = 0
  · rw [h0]; simp [phi]
  · by_cases heq : m = (k : ℤ)
    · rw [heq, Int.cast_natCast]
      have hval : ((k : ℝ) - 1) / (k : ℝ) * (k : ℝ) = (((k : ℤ) - 1 : ℤ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hval, phi_int]; push_cast; field_simp [hk_pos.ne']; ring
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_lt : (m : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_ne hmk heq)
      have hsplit : ((k : ℝ) - 1) / (k : ℝ) * (m : ℝ) = (m : ℝ) - (m : ℝ) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      have hfl : ⌊((k : ℝ) - 1) / (k : ℝ) * (m : ℝ)⌋ = m - 1 := by
        rw [hsplit, Int.floor_eq_iff]; push_cast
        have h1 : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
        have h2 : (m : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hm_lt
        constructor <;> linarith
      unfold phi; rw [hfl, hsplit]; push_cast; ring

/-- **Exact, zero-constant amplitude-scaling slope inequalities for `Phi k`**: for every `k ≥ 1`
and every clamped minimizer `u` of `Phi k` (`0 ≤ u ≤ k`), scaling `u` by `(k ± 1) / k` inside
the zero-gap continuous relaxation `relaxed_capacity_exact` yields:
  `Phi(k+1) ≤ (1 + 2/k) Phi(k) + ||∇u||₁ / k`,
  `Phi(k-1) ≤ (1 - 2/k) Phi(k) + ||∇u||₁ / k`, and hence
  `|(Phi(k+1) - Phi(k)) - 2 Phi(k) / k| ≤ ||∇u||₁ / k`. -/
theorem capacity_scaling_bounds {k : ℕ} (hk : 1 ≤ k) {R : ℤ} {u : Pt → ℤ}
    (hBox : RotorDual.InBox R u) (hu1 : u (0, 1) = (k : ℤ))
    (hdir : RotorDual.dirichlet u = (Phi (k : ℤ) : ℤ))
    (hclamp : ∀ p : Pt, 0 ≤ u p ∧ u p ≤ (k : ℤ)) :
    (Phi ((k : ℤ) + 1) : ℝ) ≤ (1 + 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
      (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) ∧
    (Phi ((k : ℤ) - 1) : ℝ) ≤ (1 - 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
      (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) ∧
    |((Phi ((k : ℤ) + 1) : ℝ) - (Phi (k : ℤ) : ℝ)) - 2 * (Phi (k : ℤ) : ℝ) / (k : ℝ)| ≤
      (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hgrad_le : ∀ e : Edge, |RotorDual.grad u e| ≤ (k : ℤ) := by
    intro ⟨b, x, y⟩
    cases b <;> simp only [RotorDual.grad, Bool.false_eq_true, ↓reduceIte]
    · have h1 := hclamp (x, y + 1); have h2 := hclamp (x + 1, y + 1); rw [abs_le]; omega
    · have h1 := hclamp (x + 1, y + 1); have h2 := hclamp (x + 1, y); rw [abs_le]; omega
  have hPhi_sum : (Phi (k : ℤ) : ℝ) = ∑ e ∈ RotorDual.edges R, ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 := by
    rw [RotorDual.dirichlet_eq hBox] at hdir
    have hcast : ((Phi (k : ℤ) : ℤ) : ℝ) = ((∑ e ∈ RotorDual.edges R, (RotorDual.grad u e) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hdir.symm
    simpa [Int.cast_sum] using hcast
  have hup : (Phi ((k : ℤ) + 1) : ℝ) ≤ (1 + 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
      (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) := by
    let wp : Pt → ℝ := fun p => ((k : ℝ) + 1) / (k : ℝ) * (u p : ℝ)
    have hwp : ∀ p, p ∉ RotorDual.verts R → wp p = 0 := fun p hp => by simp [wp, hBox p hp]
    have hwp1 : wp (0, 1) = (((k : ℤ) + 1 : ℤ) : ℝ) := by
      dsimp [wp]; rw [hu1]; push_cast; field_simp [hk_pos.ne']
    have hrel := relaxed_capacity_exact hwp hwp1
    have hsum : ∑ e ∈ RotorDual.edges R, phi (rgrad wp e) =
        (1 + 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
        (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) := by
      have hterm : ∀ e ∈ RotorDual.edges R,
          phi (rgrad wp e) = (1 + 2 / (k : ℝ)) * ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 +
            (|RotorDual.grad u e| : ℝ) / (k : ℝ) := by
        intro e _
        have hg : rgrad wp e = ((k : ℝ) + 1) / (k : ℝ) * ((RotorDual.grad u e : ℤ) : ℝ) := by
          rcases e with ⟨b, x, y⟩; cases b <;> simp [wp, rgrad, RotorDual.grad] <;> ring
        rw [hg, phi_scale_up hk (hgrad_le e)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hPhi_sum]
    linarith
  have hdn : (Phi ((k : ℤ) - 1) : ℝ) ≤ (1 - 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
      (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) := by
    let wm : Pt → ℝ := fun p => ((k : ℝ) - 1) / (k : ℝ) * (u p : ℝ)
    have hwm : ∀ p, p ∉ RotorDual.verts R → wm p = 0 := fun p hp => by simp [wm, hBox p hp]
    have hwm1 : wm (0, 1) = (((k : ℤ) - 1 : ℤ) : ℝ) := by
      dsimp [wm]; rw [hu1]; push_cast; field_simp [hk_pos.ne']
    have hrel := relaxed_capacity_exact hwm hwm1
    have hsum : ∑ e ∈ RotorDual.edges R, phi (rgrad wm e) =
        (1 - 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) +
        (∑ e ∈ RotorDual.edges R, (|RotorDual.grad u e| : ℝ)) / (k : ℝ) := by
      have hterm : ∀ e ∈ RotorDual.edges R,
          phi (rgrad wm e) = (1 - 2 / (k : ℝ)) * ((RotorDual.grad u e : ℤ) : ℝ) ^ 2 +
            (|RotorDual.grad u e| : ℝ) / (k : ℝ) := by
        intro e _
        have hg : rgrad wm e = ((k : ℝ) - 1) / (k : ℝ) * ((RotorDual.grad u e : ℤ) : ℝ) := by
          rcases e with ⟨b, x, y⟩; cases b <;> simp [wm, rgrad, RotorDual.grad] <;> ring
        rw [hg, phi_scale_down hk (hgrad_le e)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hPhi_sum]
    linarith
  have hconv : (2 : ℝ) * (Phi (k : ℤ) : ℝ) ≤ (Phi ((k : ℤ) - 1) : ℝ) + (Phi ((k : ℤ) + 1) : ℝ) := by
    have hZ := capacity_convex (k : ℤ)
    exact_mod_cast hZ
  refine ⟨hup, hdn, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : (1 - 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) = (Phi (k : ℤ) : ℝ) - 2 * (Phi (k : ℤ) : ℝ) / (k : ℝ) := by ring
    linarith
  · have h1 : (1 + 2 / (k : ℝ)) * (Phi (k : ℤ) : ℝ) = (Phi (k : ℤ) : ℝ) + 2 * (Phi (k : ℤ) : ℝ) / (k : ℝ) := by ring
    linarith

end RotorLog
end
