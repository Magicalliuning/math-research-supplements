import OrbitAutocorrelation

/-!
# Arbitrary `m`-Tuple Block Mixing, `m`-Fold Total Correlation Decay, and Exact Diffusive Variance Scaling

Extends `KLMixing` and `OrbitAutocorrelation` from 2-block correlations to arbitrary `m`-tuple
joint correlations and multi-digit random-walk variance on the true greedy digit stream `D` of
OEIS A303462:

1. **Arbitrary `m`-tuple disjoint block mixing**:
   * `multiBlockLaw M h Δ`: joint empirical law of `(D[n + Δ i .. n + Δ i + h))_{i : Fin m}` over `n < M`.
   * `multiBlock_kl_bound`: whenever `Δ : Fin m → ℕ` has pairwise disjoint length-`h` windows
     (`∀ i < j, Δ i + h ≤ Δ j`) inside `[0, L)`,
     `klDiv (multiBlockLaw M h Δ) unifLaw ≤ 25000 * L^2 / log₂ M`.
   * `multiBlock_mixing`: `multiBlockLaw M h Δ u → 1 / 10^(m * h)` as `M → ∞`.
   * `multi_observable_mixing_bound`: for ANY `m` bounded block observables `f : Fin m → (Fin h → Fin 10) → ℝ`
     (`|f i u| ≤ B i`),
     `|E_M[∏_i f_i(X_i)] - ∏_i E_unif[f_i]| ≤ 2 * (∏_i B i) * √(12500 * L^2 / log₂ M)`.

2. **`m`-point centered digit correlation decay**:
   * `k_point_centered_digit_rate` & `k_point_centered_digit_tendsto_zero`: for ANY `m ≥ 1`
     strictly increasing offsets `Δ : Fin m → ℕ` bounded by `L`,
     `|(1/M) ∑_{n < M} ∏_{i : Fin m} (D (n + Δ i) - 9/2)| ≤ 2 * (9/2)^m * √(12500 * L^2 / log₂ M) → 0`.

3. **Exact Diffusive (Green–Kubo / Random-Walk) Variance Scaling of Window Digit Sums**:
   * `window_digit_sum_variance_rate` & `window_digit_sum_variance_tendsto`:
     for EVERY window length `W ≥ 1`, let `S_W(n) = ∑_{j < W} (D (n + j) - 9/2)`. Then
     `|(1/M) ∑_{n < M} S_W(n)^2 - (33 / 4) * W| ≤ (81 / 2) * W^2 * √(12500 * W^2 / log₂ M)`,
     hence `(1/M) ∑_{n < M} S_W(n)^2 → (33 / 4) * W` as `M → ∞` (exact linear diffusive scaling,
     with all off-diagonal lag autocovariances canceling asymptotically).
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Arbitrary `m`-tuple disjoint block mixing -/

/-- Joint empirical distribution of `m` length-`h` blocks at offsets `Δ : Fin m → ℕ` over `n < M`. -/
def multiBlockLaw (M m h : ℕ) (Δ : Fin m → ℕ) (u : Fin m → Fin h → Fin 10) : ℝ :=
  (((Finset.range M).filter fun n =>
      ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val).card : ℝ) / (M : ℝ)

private lemma fin_div_lt {m h : ℕ} (k : Fin (m * h)) : k.val / h < m :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm m h))

/-- Coordinate embedding `Fin (m * h) → Fin L` for `m` disjoint length-`h` blocks at offsets `Δ`. -/
private def multiBlockIdx {m h L : ℕ} (hh : 0 < h) (Δ : Fin m → ℕ)
    (hL : ∀ i : Fin m, Δ i + h ≤ L) (k : Fin (m * h)) : Fin L :=
  ⟨Δ ⟨k.val / h, fin_div_lt k⟩ + k.val % h, by
    have h1 := hL ⟨k.val / h, fin_div_lt k⟩
    have h2 : k.val % h < h := Nat.mod_lt _ hh
    omega⟩

private lemma multiBlockIdx_injective {m h L : ℕ} (hh : 0 < h) (Δ : Fin m → ℕ)
    (hsep : ∀ i j : Fin m, i.val < j.val → Δ i + h ≤ Δ j)
    (hL : ∀ i : Fin m, Δ i + h ≤ L) :
    Function.Injective (multiBlockIdx hh Δ hL) := by
  intro k₁ k₂ heq
  have hval : Δ ⟨k₁.val / h, fin_div_lt k₁⟩ + k₁.val % h = Δ ⟨k₂.val / h, fin_div_lt k₂⟩ + k₂.val % h :=
    congrArg Fin.val heq
  have hr₁ : k₁.val % h < h := Nat.mod_lt _ hh
  have hr₂ : k₂.val % h < h := Nat.mod_lt _ hh
  have hq : k₁.val / h = k₂.val / h := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep ⟨k₁.val / h, fin_div_lt k₁⟩ ⟨k₂.val / h, fin_div_lt k₂⟩ hlt
      omega
    · have := hsep ⟨k₂.val / h, fin_div_lt k₂⟩ ⟨k₁.val / h, fin_div_lt k₁⟩ hgt
      omega
  have hD_eq : Δ ⟨k₁.val / h, fin_div_lt k₁⟩ = Δ ⟨k₂.val / h, fin_div_lt k₂⟩ := by
    congr 1; exact Fin.ext hq
  have hr : k₁.val % h = k₂.val % h := by omega
  have h1 := Nat.div_add_mod k₁.val h
  have h2 := Nat.div_add_mod k₂.val h
  have hmul : h * (k₁.val / h) = h * (k₂.val / h) := congrArg (h * ·) hq
  exact Fin.ext (by omega)

/-- Equivalence `(Fin (m * h) → Fin 10) ≃ (Fin m → Fin h → Fin 10)`. -/
private def splitMultiEquiv {m h : ℕ} (hh : 0 < h) :
    (Fin (m * h) → Fin 10) ≃ (Fin m → Fin h → Fin 10) where
  toFun w i j := w ⟨i.val * h + j.val, by
    have h1 : (i.val + 1) * h ≤ m * h := Nat.mul_le_mul_right h (by omega)
    have h2 : (i.val + 1) * h = i.val * h + h := by ring
    omega⟩
  invFun u k := u ⟨k.val / h, fin_div_lt k⟩ ⟨k.val % h, Nat.mod_lt _ hh⟩
  left_inv w := by
    funext k
    dsimp only
    congr 1; apply Fin.ext
    have hdm := Nat.div_add_mod k.val h
    linarith [Nat.mul_comm (k.val / h) h, hdm]
  right_inv u := by
    funext i j
    have hq : (i.val * h + j.val) / h = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hr : (i.val * h + j.val) % h = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact congr (congrArg u (Fin.ext hq)) (Fin.ext hr)

private lemma multiBlockLaw_eq_coord {M m h L : ℕ} (hh : 0 < h) (Δ : Fin m → ℕ)
    (hL : ∀ i : Fin m, Δ i + h ≤ L) (u : Fin m → Fin h → Fin 10) :
    multiBlockLaw M m h Δ u =
      coordEmpLaw M (multiBlockIdx hh Δ hL) ((splitMultiEquiv hh).symm u) := by
  unfold multiBlockLaw coordEmpLaw
  congr 3
  ext n; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _; constructor
  · intro hall k
    dsimp [multiBlockIdx, splitMultiEquiv]
    rw [← Nat.add_assoc]
    exact hall ⟨k.val / h, fin_div_lt k⟩ ⟨k.val % h, Nat.mod_lt _ hh⟩
  · intro hall i j
    have hidx : i.val * h + j.val < m * h := by
      have h1 : (i.val + 1) * h ≤ m * h := Nat.mul_le_mul_right h (by omega)
      have h2 : (i.val + 1) * h = i.val * h + h := by ring
      omega
    have hk := hall ⟨i.val * h + j.val, hidx⟩
    dsimp [multiBlockIdx, splitMultiEquiv] at hk
    have hq : (i.val * h + j.val) / h = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hr : (i.val * h + j.val) % h = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hi_eq : (⟨(i.val * h + j.val) / h,
        fin_div_lt ⟨i.val * h + j.val, hidx⟩⟩ : Fin m) = i := Fin.ext hq
    have hj_eq : (⟨(i.val * h + j.val) % h, Nat.mod_lt _ hh⟩ : Fin h) = j := Fin.ext hr
    rw [hi_eq, hj_eq, hr, ← Nat.add_assoc] at hk
    exact hk

/-- Quantitative KL divergence bound for `m` pairwise-disjoint length-`h` blocks at offsets `Δ`
inside `[0, L)`: `klDiv (multiBlockLaw M m h Δ) unifLaw ≤ 25000 * L^2 / log₂ M`. -/
theorem multiBlock_kl_bound {M m h L : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hLpos : 1 ≤ L)
    (Δ : Fin m → ℕ)
    (hsep : ∀ i j : Fin m, i.val < j.val → Δ i + h ≤ Δ j)
    (hL : ∀ i : Fin m, Δ i + h ≤ L) :
    klDiv (multiBlockLaw M m h Δ) unifLaw ≤ 25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  have hh0 : 0 < h := by omega
  have heq : klDiv (multiBlockLaw M m h Δ) unifLaw =
      klDiv (coordEmpLaw M (multiBlockIdx hh0 Δ hL)) unifLaw := by
    unfold klDiv
    rw [← Equiv.sum_comp (splitMultiEquiv hh0)]
    apply Finset.sum_congr rfl; intro w _
    rw [multiBlockLaw_eq_coord hh0 Δ hL, Equiv.symm_apply_apply]
    have hu : (unifLaw ((splitMultiEquiv hh0) w) : ℝ) = unifLaw w := by
      unfold unifLaw
      rw [Fintype.card_congr (splitMultiEquiv hh0).symm]
    rw [hu]
  rw [heq]
  exact coord_kl_bound hM hLpos (multiBlockIdx_injective hh0 Δ hsep hL)

private lemma multiBlockLaw_sum_eq {M m h : ℕ} (Δ : Fin m → ℕ)
    (F : (Fin m → Fin h → Fin 10) → ℝ) :
    (∑ n ∈ Finset.range M,
        F (fun i j => ⟨D (n + Δ i + j.val), bounded _⟩)) / (M : ℝ) =
      ∑ u : Fin m → Fin h → Fin 10, multiBlockLaw M m h Δ u * F u := by
  have hfib : ∑ n ∈ Finset.range M, F (fun i j => ⟨D (n + Δ i + j.val), bounded _⟩) =
      ∑ u : Fin m → Fin h → Fin 10,
        (((Finset.range M).filter fun n =>
            ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val).card : ℝ) * F u := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.range M)
      (t := (Finset.univ : Finset (Fin m → Fin h → Fin 10)))
      (g := fun n (i : Fin m) (j : Fin h) => (⟨D (n + Δ i + j.val), bounded _⟩ : Fin 10))
      (f := fun n => F (fun i j => ⟨D (n + Δ i + j.val), bounded _⟩))
      (fun _ _ => Finset.mem_univ _)).symm
    rw [h1]
    apply Finset.sum_congr rfl; intro u _
    have hfilt : (Finset.range M).filter
        (fun n => (fun (i : Fin m) (j : Fin h) => (⟨D (n + Δ i + j.val), bounded _⟩ : Fin 10)) = u) =
        (Finset.range M).filter (fun n =>
          ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _; constructor
      · intro h i j; exact congrArg Fin.val (congrFun (congrFun h i) j)
      · intro h; funext i j; exact Fin.ext (h i j)
    rw [hfilt]
    have hcongr : ∑ n ∈ (Finset.range M).filter (fun n =>
          ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val),
        F (fun i j => ⟨D (n + Δ i + j.val), bounded _⟩) =
        ∑ _n ∈ (Finset.range M).filter (fun n =>
          ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val), F u := by
      apply Finset.sum_congr rfl; intro n hn
      have hmatch := (Finset.mem_filter.mp hn).2
      have hfun : (fun (i : Fin m) (j : Fin h) => (⟨D (n + Δ i + j.val), bounded _⟩ : Fin 10)) = u := by
        funext i j; exact Fin.ext (hmatch i j)
      rw [hfun]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  unfold multiBlockLaw; ring

/-- Quantitative `m`-observable joint mixing bound for ANY `m` bounded block observables
`f : Fin m → (Fin h → Fin 10) → ℝ` (`|f i u| ≤ B i`) on disjoint windows in `[0, L)`. -/
theorem multi_observable_mixing_bound {M m h L : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hLpos : 1 ≤ L)
    (Δ : Fin m → ℕ)
    (hsep : ∀ i j : Fin m, i.val < j.val → Δ i + h ≤ Δ j)
    (hL : ∀ i : Fin m, Δ i + h ≤ L)
    (f : Fin m → (Fin h → Fin 10) → ℝ) (B : Fin m → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hf : ∀ i u, |f i u| ≤ B i) :
    |(∑ n ∈ Finset.range M, ∏ i : Fin m, f i (fun j : Fin h => ⟨D (n + Δ i + j.val), bounded _⟩)) / (M : ℝ) -
      ∏ i : Fin m, (∑ u : Fin h → Fin 10, unifLaw u * f i u)| ≤
      2 * (∏ i : Fin m, B i) * Real.sqrt (12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hh0 : 0 < h := by omega
  let F : (Fin m → Fin h → Fin 10) → ℝ := fun u => ∏ i : Fin m, f i (u i)
  rw [multiBlockLaw_sum_eq Δ F]
  have hunif_prod : ∏ i : Fin m, (∑ u : Fin h → Fin 10, unifLaw u * f i u) =
      ∑ u : Fin m → Fin h → Fin 10, unifLaw u * F u := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.prod_mul_distrib]
    have hu : ∏ _i : Fin m, (unifLaw (u _i) : ℝ) = unifLaw u := by
      unfold unifLaw
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Finset.prod_const, Finset.card_univ, one_div, ← inv_pow, ← pow_mul]
    rw [hu]
  rw [hunif_prod, ← Finset.sum_sub_distrib]
  have hF_bd : ∀ u : Fin m → Fin h → Fin 10, |F u| ≤ ∏ i : Fin m, B i := fun u => by
    dsimp [F]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hf i (u i))
  have hB_prod_nn : 0 ≤ ∏ i : Fin m, B i := Finset.prod_nonneg fun i _ => hB i
  have h1 : |∑ u : Fin m → Fin h → Fin 10, (multiBlockLaw M m h Δ u * F u - unifLaw u * F u)| ≤
      (∑ u : Fin m → Fin h → Fin 10, |multiBlockLaw M m h Δ u - unifLaw u|) * (∏ i : Fin m, B i) := by
    calc |∑ u, (multiBlockLaw M m h Δ u * F u - unifLaw u * F u)|
        ≤ ∑ u, |multiBlockLaw M m h Δ u * F u - unifLaw u * F u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, |multiBlockLaw M m h Δ u - unifLaw u| * (∏ i : Fin m, B i) := by
          apply Finset.sum_le_sum; intro u _
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hF_bd u) (abs_nonneg _)
      _ = (∑ u, |multiBlockLaw M m h Δ u - unifLaw u|) * (∏ i : Fin m, B i) := (Finset.sum_mul _ _ _).symm
  have hP_nn : ∀ u, 0 ≤ multiBlockLaw M m h Δ u := fun u => by
    rw [multiBlockLaw_eq_coord hh0 Δ hL]; exact coordEmpLaw_nonneg M _ _
  have hsumP : ∑ u, multiBlockLaw M m h Δ u = 1 := by
    have heq : ∑ u, multiBlockLaw M m h Δ u =
        ∑ w : Fin (m * h) → Fin 10, coordEmpLaw M (multiBlockIdx hh0 Δ hL) w := by
      rw [← Equiv.sum_comp (splitMultiEquiv hh0)]
      apply Finset.sum_congr rfl; intro w _
      rw [multiBlockLaw_eq_coord hh0 Δ hL, Equiv.symm_apply_apply]
    rw [heq]; exact sum_coordEmpLaw (by omega) _
  have hsumQ : ∑ u : Fin m → Fin h → Fin 10, (unifLaw u : ℝ) = 1 := by
    unfold unifLaw; simp
  have hpinsk := pinsker_ineq (multiBlockLaw M m h Δ) unifLaw hP_nn
    (fun _ => by unfold unifLaw; positivity) hsumP hsumQ
  have hkl := multiBlock_kl_bound hM hh hLpos Δ hsep hL
  have hdiv : klDiv (multiBlockLaw M m h Δ) unifLaw / 2 ≤
      12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    have h2 : (25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  have htv : ∑ u, |multiBlockLaw M m h Δ u - unifLaw u| = 2 * tvDist (multiBlockLaw M m h Δ) unifLaw := by
    unfold tvDist; ring
  calc |∑ u, (multiBlockLaw M m h Δ u * F u - unifLaw u * F u)|
      ≤ (∑ u, |multiBlockLaw M m h Δ u - unifLaw u|) * (∏ i : Fin m, B i) := h1
    _ = 2 * tvDist (multiBlockLaw M m h Δ) unifLaw * (∏ i : Fin m, B i) := by rw [htv]
    _ ≤ 2 * Real.sqrt (12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) * (∏ i : Fin m, B i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpinsk.trans hsqrt) (by norm_num)) hB_prod_nn
    _ = 2 * (∏ i : Fin m, B i) * Real.sqrt (12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring

/-! ## 2. `m`-point centered digit correlation decay -/

/-- Quantitative `m`-point centered digit correlation decay: for ANY `m ≥ 1` strictly increasing
offsets `Δ : Fin m → ℕ` with `Δ i + 1 ≤ L`,
`|(1/M) ∑_{n < M} ∏_{i : Fin m} (D (n + Δ i) - 9/2)| ≤ 2 * (9/2)^m * √(12500 * L^2 / log₂ M)`. -/
theorem k_point_centered_digit_rate {M m L : ℕ} (hM : 2 ≤ M) (hm : 1 ≤ m) (hLpos : 1 ≤ L)
    (Δ : Fin m → ℕ) (hmono : StrictMono Δ) (hL : ∀ i : Fin m, Δ i + 1 ≤ L) :
    |(∑ n ∈ Finset.range M, ∏ i : Fin m, ((D (n + Δ i) : ℝ) - 9 / 2)) / (M : ℝ)| ≤
      2 * (9 / 2 : ℝ) ^ m * Real.sqrt (12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  let f : Fin m → (Fin 1 → Fin 10) → ℝ := fun _ u => ((u 0).val : ℝ) - 9 / 2
  have hzero : ∀ i : Fin m, ∑ u : Fin 1 → Fin 10, unifLaw u * f i u = 0 := by
    intro i
    have hunif : ∀ u : Fin 1 → Fin 10, (unifLaw u : ℝ) = 1 / 10 := fun _ => by unfold unifLaw; simp
    simp_rw [hunif, ← Finset.mul_sum]
    have heq : ∑ u : Fin 1 → Fin 10, f i u = ∑ d : Fin 10, ((d.val : ℝ) - 9 / 2) := by
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 10)) _ _ (fun _ => rfl)
    rw [heq]
    norm_num [Fin.sum_univ_succ]
  have hprod0 : ∏ i : Fin m, (∑ u : Fin 1 → Fin 10, unifLaw u * f i u) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) (hzero ⟨0, by omega⟩)
  have hsep : ∀ i j : Fin m, i.val < j.val → Δ i + 1 ≤ Δ j := fun i j hij =>
    hmono (show i < j from hij)
  have hbd : ∀ i u, |f i u| ≤ 9 / 2 := fun _ u => by
    dsimp [f]
    have h0 : (0 : ℝ) ≤ ((u 0).val : ℝ) := Nat.cast_nonneg _
    have h9 : ((u 0).val : ℝ) ≤ 9 := by exact_mod_cast (show (u 0).val ≤ 9 by omega)
    rw [abs_le]; constructor <;> linarith
  have hmix := multi_observable_mixing_bound hM (by decide : 1 ≤ 1) hLpos Δ hsep hL f (fun _ => 9 / 2)
    (fun _ => by norm_num) hbd
  rw [hprod0, sub_zero] at hmix
  have hprodB : ∏ _i : Fin m, (9 / 2 : ℝ) = (9 / 2 : ℝ) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprodB] at hmix
  have hrew : (∑ n ∈ Finset.range M, ∏ i : Fin m, f i (fun j : Fin 1 => ⟨D (n + Δ i + j.val), bounded _⟩)) / (M : ℝ) =
      (∑ n ∈ Finset.range M, ∏ i : Fin m, ((D (n + Δ i) : ℝ) - 9 / 2)) / (M : ℝ) := rfl
  rwa [hrew] at hmix

/-- Every `m`-point centered digit correlation `(1/M) ∑_{n < M} ∏_{i < m} (D (n + Δ i) - 9/2)`
converges to `0` as `M → ∞`. -/
theorem k_point_centered_digit_tendsto_zero {m : ℕ} (hm : 1 ≤ m)
    (Δ : Fin m → ℕ) (hmono : StrictMono Δ) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, ∏ i : Fin m, ((D (n + Δ i) : ℝ) - 9 / 2)) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  let L := Finset.univ.sup Δ + 1
  have hLpos : 1 ≤ L := by dsimp [L]; omega
  have hL : ∀ i : Fin m, Δ i + 1 ≤ L := fun i => by
    have := Finset.le_sup (f := Δ) (Finset.mem_univ i); dsimp [L]; omega
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hterm : Filter.Tendsto
      (fun M : ℕ => 2 * (9 / 2 : ℝ) ^ m * Real.sqrt (12500 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := 12500 * (L : ℝ) ^ 2)).div_atTop hlog)
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul (2 * (9 / 2 : ℝ) ^ m)
    rwa [mul_zero] at hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (k_point_centered_digit_rate (le_trans (le_max_right _ _) hM) hm hLpos Δ hmono hL)
    (hN₀ M (le_trans (le_max_left _ _) hM))

/-! ## 3. Exact Diffusive (Random-Walk) Variance Scaling of Window Digit Sums -/

private lemma centered_digit_shift_sq_rate {M j : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) ^ 2) / (M : ℝ) - 33 / 4| ≤
      (81 / 2) * Real.sqrt (12500 * ((j + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  let Δ : Fin 1 → ℕ := fun _ => j
  let f : Fin 1 → (Fin 1 → Fin 10) → ℝ := fun _ u => (((u 0).val : ℝ) - 9 / 2) ^ 2
  have hsep : ∀ a b : Fin 1, a.val < b.val → Δ a + 1 ≤ Δ b := fun a b h => by omega
  have hL : ∀ a : Fin 1, Δ a + 1 ≤ j + 1 := fun _ => le_rfl
  have hbd : ∀ a u, |f a u| ≤ 81 / 4 := fun _ u => by
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 : (0 : ℝ) ≤ ((u 0).val : ℝ) := Nat.cast_nonneg _
    have h9 : ((u 0).val : ℝ) ≤ 9 := by exact_mod_cast (show (u 0).val ≤ 9 by omega)
    nlinarith
  have hmix := multi_observable_mixing_bound hM (by decide : 1 ≤ 1) (by omega : 1 ≤ j + 1) Δ hsep hL
    f (fun _ => 81 / 4) (fun _ => by norm_num) hbd
  have hval_unif : ∏ a : Fin 1, (∑ u : Fin 1 → Fin 10, unifLaw u * f a u) = 33 / 4 := by
    rw [Fin.prod_univ_one]
    have hunif : ∀ u : Fin 1 → Fin 10, (unifLaw u : ℝ) = 1 / 10 := fun _ => by unfold unifLaw; simp
    simp_rw [hunif, ← Finset.mul_sum]
    have heq : ∑ u : Fin 1 → Fin 10, f 0 u = ∑ d : Fin 10, ((d.val : ℝ) - 9 / 2) ^ 2 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 10)) _ _ (fun _ => rfl)
    rw [heq]; norm_num [Fin.sum_univ_succ]
  have hrew : (∑ n ∈ Finset.range M, ∏ a : Fin 1, f a (fun k : Fin 1 => ⟨D (n + Δ a + k.val), bounded _⟩)) / (M : ℝ) =
      (∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) ^ 2) / (M : ℝ) := by
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [Fin.prod_univ_one]; simp only [f, Δ, Fin.val_zero, Nat.add_zero]
  rw [hval_unif, hrew] at hmix
  have hB : 2 * (∏ _a : Fin 1, (81 / 4 : ℝ)) = 81 / 2 := by norm_num
  rwa [hB] at hmix

/-- Exact quantitative diffusive variance scaling of the centered `W`-digit window sum
`S_W(n) = ∑_{j < W} (D (n + j) - 9/2)`:
`|(1/M) ∑_{n < M} S_W(n)^2 - (33 / 4) * W| ≤ (81 / 2) * W^2 * √(12500 * W^2 / log₂ M)`. -/
theorem window_digit_sum_variance_rate {M W : ℕ} (hM : 2 ≤ M) (hW : 1 ≤ W) :
    |(∑ n ∈ Finset.range M, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2) / (M : ℝ) -
      (33 / 4 : ℝ) * (W : ℝ)| ≤
      (81 / 2 : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hexpand :
      (∑ n ∈ Finset.range M, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2) / (M : ℝ) =
      ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
        (∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) := by
    have hsq : ∀ n : ℕ, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2 =
        ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
          ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2) := fun n => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm, Finset.sum_div]
  have htarget : (33 / 4 : ℝ) * (W : ℝ) =
      ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W, (if j = k then (33 / 4 : ℝ) else 0) := by
    simp only [Finset.sum_ite_eq]
    have : ∑ j ∈ Finset.range W, (if j ∈ Finset.range W then (33 / 4 : ℝ) else 0) =
        ∑ _j ∈ Finset.range W, (33 / 4 : ℝ) := by
      apply Finset.sum_congr rfl; intro j hj; rw [if_pos hj]
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hexpand, htarget]
  have hsub :
      (∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
        (∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ)) -
      (∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W, (if j = k then (33 / 4 : ℝ) else 0)) =
      ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
        ((∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) -
          (if j = k then (33 / 4 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]
  rw [hsub]
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < M))
  have hterm_bd : ∀ j ∈ Finset.range W, ∀ k ∈ Finset.range W,
      |(∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) -
        (if j = k then (33 / 4 : ℝ) else 0)| ≤
      (81 / 2 : ℝ) * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
    intro j hj k hk
    have hjW : j < W := Finset.mem_range.mp hj
    have hkW : k < W := Finset.mem_range.mp hk
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      have hsq_eq : ∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + j) : ℝ) - 9 / 2) =
          ∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) ^ 2 := by
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hsq_eq]
      have h1 := centered_digit_shift_sq_rate (M := M) (j := j) hM
      have hleW : ((j + 1 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show j + 1 ≤ W by omega)
      have hsq_le : Real.sqrt (12500 * ((j + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) ≤
          Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        have : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by nlinarith
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
    · rw [if_neg hjk, sub_zero]
      let a := min j k
      let b := max j k
      have hab : a < b := by dsimp [a, b]; omega
      let Δ : Fin 2 → ℕ := ![a, b]
      have hmono : StrictMono Δ := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [Δ]
      have hL : ∀ i : Fin 2, Δ i + 1 ≤ W := by
        intro i; fin_cases i <;> dsimp [Δ, a, b] <;> omega
      have h2pt := k_point_centered_digit_rate (M := M) (m := 2) (L := W) hM (by decide) hW Δ hmono hL
      have hprod_eq : (∑ n ∈ Finset.range M, ∏ i : Fin 2, ((D (n + Δ i) : ℝ) - 9 / 2)) / (M : ℝ) =
          (∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) := by
        congr 1; apply Finset.sum_congr rfl; intro n _
        rw [Fin.prod_univ_two]
        dsimp [Δ, a, b]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; ring
      rw [hprod_eq] at h2pt
      have hconst : 2 * (9 / 2 : ℝ) ^ 2 = 81 / 2 := by norm_num
      rwa [hconst] at h2pt
  calc |∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
          ((∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) -
            (if j = k then (33 / 4 : ℝ) else 0))|
      ≤ ∑ j ∈ Finset.range W, |∑ k ∈ Finset.range W,
          ((∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) -
            (if j = k then (33 / 4 : ℝ) else 0))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
          |(∑ n ∈ Finset.range M, ((D (n + j) : ℝ) - 9 / 2) * ((D (n + k) : ℝ) - 9 / 2)) / (M : ℝ) -
            (if j = k then (33 / 4 : ℝ) else 0)| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range W, ∑ _k ∈ Finset.range W,
          ((81 / 2 : ℝ) * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hterm_bd j hj k hk
    _ = (81 / 2 : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Exact diffusive limit of the `W`-digit window sum variance:
`(1/M) ∑_{n < M} (∑_{j < W} (D (n + j) - 9/2))^2 → (33 / 4) * W` as `M → ∞`. -/
theorem window_digit_sum_variance_tendsto {W : ℕ} (hW : 1 ≤ W) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2) / (M : ℝ))
      Filter.atTop (nhds ((33 / 4 : ℝ) * (W : ℝ))) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hterm : Filter.Tendsto
      (fun M : ℕ => (81 / 2 : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := 12500 * (W : ℝ) ^ 2)).div_atTop hlog)
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul ((81 / 2 : ℝ) * (W : ℝ) ^ 2)
    rwa [mul_zero] at hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (window_digit_sum_variance_rate (le_trans (le_max_right _ _) hM) hW)
    (hN₀ M (le_trans (le_max_left _ _) hM))

end
end Suffix303

#print axioms Suffix303.multiBlock_kl_bound
#print axioms Suffix303.multi_observable_mixing_bound
#print axioms Suffix303.k_point_centered_digit_rate
#print axioms Suffix303.k_point_centered_digit_tendsto_zero
#print axioms Suffix303.window_digit_sum_variance_rate
#print axioms Suffix303.window_digit_sum_variance_tendsto
