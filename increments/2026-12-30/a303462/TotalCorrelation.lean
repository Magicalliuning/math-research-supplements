import KTupleMixing

/-!
# Watanabe `m`-Fold Total Correlation, Conditional Shannon Entropy Rate, and Rényi-2 Collision Entropy

Derives flagship information-theoretic laws on the true greedy digit stream `D` of OEIS A303462
from `KLNormality`, `KLMixing`, and `KTupleMixing`:

1. **Watanabe `m`-fold Total Correlation (Multi-Information)**:
   * `multiMarginal M m h Δ i`: `i`-th marginal distribution of `multiBlockLaw M m h Δ`.
   * `multiTotalCorr M m h Δ := klDiv (multiBlockLaw M m h Δ) (∏_i multiMarginal_i)`.
   * `multiBlock_kl_eq_totalCorr_add_marginals`: exact Pythagorean KL decomposition
     `klDiv P unif = multiTotalCorr + ∑_i klDiv (marginal_i) unif`.
   * `multiTotalCorr_eq_entropy_gap`: exact Shannon entropy formula
     `multiTotalCorr M m h Δ = (∑_i shannonEnt (marginal_i)) - shannonEnt (multiBlockLaw)`.
   * `multiTotalCorr_bounds` & `multiTotalCorr_tendsto_zero`:
     `0 ≤ multiTotalCorr M m h Δ ≤ 25000 * L^2 / log₂ M → 0`.

2. **Exact Conditional Shannon Entropy Rate & Block Entropy Rate**:
   * `kl_mono_succ`: `kl M h ≤ kl M (h + 1)` via KL data-processing inequality.
   * `condBlockEntropy M h := shannonEnt (empLaw M (h + 1)) - shannonEnt (empLaw M h)`.
   * `condBlockEntropy_bounds` & `condBlockEntropy_tendsto_log10`:
     `log 10 - 25000 * (h + 1)^2 / log₂ M ≤ condBlockEntropy M h ≤ log 10`, hence `→ log 10`.
   * `block_entropy_rate_tendsto`: `shannonEnt (empLaw M h) / h → log 10`.

3. **Rényi-2 Collision Probability & Collision Entropy**:
   * `collisionProb M h := ∑ u, (empLaw M h u)^2`, `renyi2Ent M h := -log (collisionProb M h)`.
   * `collisionProb_bounds` & `collisionProb_tendsto`:
     `1 / 10^h ≤ collisionProb M h ≤ 1 / 10^h + 50000 * h^2 / log₂ M → 1 / 10^h`.
   * `renyi2Ent_le` & `renyi2Ent_tendsto`: `renyi2Ent M h ≤ h * log 10` and `→ h * log 10`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Watanabe `m`-Fold Total Correlation -/

/-- The `i`-th block marginal distribution of `multiBlockLaw M m h Δ`. -/
def multiMarginal (M m h : ℕ) (Δ : Fin m → ℕ) (i : Fin m) : (Fin h → Fin 10) → ℝ :=
  pushforwardLaw (fun u : Fin m → Fin h → Fin 10 => u i) (multiBlockLaw M m h Δ)

/-- Watanabe `m`-fold total correlation (multi-information) of the `m` blocks at offsets `Δ`. -/
def multiTotalCorr (M m h : ℕ) (Δ : Fin m → ℕ) : ℝ :=
  klDiv (multiBlockLaw M m h Δ) (fun u => ∏ i : Fin m, multiMarginal M m h Δ i (u i))

private lemma multiBlockLaw_nonneg (M m h : ℕ) (Δ : Fin m → ℕ) (u : Fin m → Fin h → Fin 10) :
    0 ≤ multiBlockLaw M m h Δ u := by
  unfold multiBlockLaw; positivity

private lemma sum_multiBlockLaw {M m h : ℕ} (hM : 0 < M) (Δ : Fin m → ℕ) :
    ∑ u : Fin m → Fin h → Fin 10, multiBlockLaw M m h Δ u = 1 := by
  unfold multiBlockLaw
  rw [← Finset.sum_div]
  have htot : ∑ u : Fin m → Fin h → Fin 10,
      ((Finset.range M).filter fun n =>
        ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val).card = M := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.range M)
      (t := (Finset.univ : Finset (Fin m → Fin h → Fin 10)))
      (f := fun n (i : Fin m) (j : Fin h) => (⟨D (n + Δ i + j.val), bounded _⟩ : Fin 10))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_range] at hfib
    conv_rhs => rw [hfib]
    apply Finset.sum_congr rfl; intro u _
    congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _; constructor
    · intro h; funext i j; exact Fin.ext (h i j)
    · intro h i j; exact congrArg Fin.val (congrFun (congrFun h i) j)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (∑ u : Fin m → Fin h → Fin 10,
      (((Finset.range M).filter fun n =>
        ∀ i : Fin m, ∀ j : Fin h, D (n + Δ i + j.val) = (u i j).val).card : ℝ)) = (M : ℝ) by
      exact_mod_cast htot, div_self hMne]

private lemma multiMarginal_nonneg (M m h : ℕ) (Δ : Fin m → ℕ) (i : Fin m)
    (v : Fin h → Fin 10) : 0 ≤ multiMarginal M m h Δ i v :=
  pushforwardLaw_nonneg _ (multiBlockLaw_nonneg M m h Δ) v

private lemma sum_multiMarginal {M m h : ℕ} (hM : 0 < M) (Δ : Fin m → ℕ) (i : Fin m) :
    ∑ v : Fin h → Fin 10, multiMarginal M m h Δ i v = 1 := by
  unfold multiMarginal
  rw [sum_pushforwardLaw, sum_multiBlockLaw hM Δ]

private lemma multiBlockLaw_le_marginal (M m h : ℕ) (Δ : Fin m → ℕ)
    (u : Fin m → Fin h → Fin 10) (i : Fin m) :
    multiBlockLaw M m h Δ u ≤ multiMarginal M m h Δ i (u i) := by
  unfold multiMarginal pushforwardLaw
  exact Finset.single_le_sum (fun w _ => multiBlockLaw_nonneg M m h Δ w) (by simp)

/-- Exact Pythagorean KL decomposition for `m` blocks:
`klDiv (multiBlockLaw M m h Δ) unifLaw = multiTotalCorr M m h Δ + ∑ i, klDiv (multiMarginal M m h Δ i) unifLaw`. -/
theorem multiBlock_kl_eq_totalCorr_add_marginals (M m h : ℕ) (Δ : Fin m → ℕ) :
    klDiv (multiBlockLaw M m h Δ) unifLaw =
      multiTotalCorr M m h Δ + ∑ i : Fin m, klDiv (multiMarginal M m h Δ i) unifLaw := by
  let P := multiBlockLaw M m h Δ
  let Marg : Fin m → (Fin h → Fin 10) → ℝ := multiMarginal M m h Δ
  have hP_nn : ∀ u, 0 ≤ P u := multiBlockLaw_nonneg M m h Δ
  have hM_nn : ∀ i v, 0 ≤ Marg i v := multiMarginal_nonneg M m h Δ
  have hunif_pos : ∀ v : Fin h → Fin 10, 0 < (unifLaw v : ℝ) := fun _ => by
    unfold unifLaw; positivity
  have hunif_prod : ∀ u : Fin m → Fin h → Fin 10,
      (unifLaw u : ℝ) = ∏ i : Fin m, (unifLaw (u i) : ℝ) := fun u => by
    unfold unifLaw
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Finset.prod_const, Finset.card_univ, one_div, ← inv_pow, ← pow_mul]
  have hterm : ∀ u : Fin m → Fin h → Fin 10,
      klTerm (P u) (unifLaw u) =
        klTerm (P u) (∏ i : Fin m, Marg i (u i)) +
          ∑ i : Fin m, (if P u = 0 then 0 else P u * Real.log (Marg i (u i) / unifLaw (u i))) := by
    intro u
    by_cases hPu : P u = 0
    · simp [klTerm, hPu]
    · have hP_pos : 0 < P u := lt_of_le_of_ne (hP_nn u) (Ne.symm hPu)
      have hMi_pos : ∀ i : Fin m, 0 < Marg i (u i) := fun i =>
        lt_of_lt_of_le hP_pos (multiBlockLaw_le_marginal M m h Δ u i)
      have hprodM_pos : 0 < ∏ i : Fin m, Marg i (u i) :=
        Finset.prod_pos fun i _ => hMi_pos i
      have hunif_u_pos : 0 < (unifLaw u : ℝ) := by unfold unifLaw; positivity
      have hlog_sum : ∑ i : Fin m, Real.log (Marg i (u i) / unifLaw (u i)) =
          Real.log ((∏ i : Fin m, Marg i (u i)) / (unifLaw u : ℝ)) := by
        rw [hunif_prod u, ← Finset.prod_div_distrib,
          Real.log_prod fun i _ => (div_pos (hMi_pos i) (hunif_pos (u i))).ne']
      simp only [klTerm, hPu, ↓reduceIte, ← Finset.mul_sum, hlog_sum]
      have hdiv_eq : P u / (unifLaw u : ℝ) =
          (P u / (∏ i : Fin m, Marg i (u i))) * ((∏ i : Fin m, Marg i (u i)) / (unifLaw u : ℝ)) := by
        field_simp [hprodM_pos.ne', hunif_u_pos.ne']
      rw [hdiv_eq, Real.log_mul (div_pos hP_pos hprodM_pos).ne' (div_pos hprodM_pos hunif_u_pos).ne']
      ring
  have hsum_marg : ∀ i : Fin m,
      ∑ u : Fin m → Fin h → Fin 10,
        (if P u = 0 then 0 else P u * Real.log (Marg i (u i) / unifLaw (u i))) =
      klDiv (Marg i) unifLaw := by
    intro i
    rw [← Finset.sum_fiberwise Finset.univ (fun u : Fin m → Fin h → Fin 10 => u i)]
    unfold klDiv
    apply Finset.sum_congr rfl; intro v _
    let F := Finset.univ.filter fun u : Fin m → Fin h → Fin 10 => u i = v
    by_cases hMv : Marg i v = 0
    · unfold klTerm; rw [if_pos hMv]
      apply Finset.sum_eq_zero; intro u hu
      have hle : P u ≤ Marg i v := by
        have hEq : u i = v := (Finset.mem_filter.mp hu).2
        rw [← hEq]; exact multiBlockLaw_le_marginal M m h Δ u i
      have hP0 : P u = 0 := le_antisymm (hle.trans hMv.le) (hP_nn u)
      simp [hP0]
    · unfold klTerm; rw [if_neg hMv]
      have hcongr : ∑ u ∈ F, (if P u = 0 then 0 else P u * Real.log (Marg i (u i) / unifLaw (u i))) =
          ∑ u ∈ F, P u * Real.log (Marg i v / unifLaw v) := by
        apply Finset.sum_congr rfl; intro u hu
        have hEq : u i = v := (Finset.mem_filter.mp hu).2
        by_cases hPu : P u = 0
        · simp [hPu]
        · simp [hPu, hEq]
      have hF_eq : ∑ u ∈ F, P u = Marg i v := by
        dsimp [F, Marg, P, multiMarginal, pushforwardLaw]
        exact Finset.sum_congr (by ext w; simp) (fun _ _ => rfl)
      rw [hcongr, ← Finset.sum_mul, hF_eq]
  change ∑ u, klTerm (P u) (unifLaw u) =
    (∑ u, klTerm (P u) (∏ i : Fin m, Marg i (u i))) + ∑ i : Fin m, klDiv (Marg i) unifLaw
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hsum_marg i

/-- Exact Shannon entropy representation of Watanabe `m`-fold total correlation:
`multiTotalCorr M m h Δ = (∑ i, shannonEnt (multiMarginal M m h Δ i)) - shannonEnt (multiBlockLaw M m h Δ)`. -/
theorem multiTotalCorr_eq_entropy_gap {M m h : ℕ} (hM : 0 < M) (Δ : Fin m → ℕ) :
    multiTotalCorr M m h Δ =
      (∑ i : Fin m, shannonEnt (multiMarginal M m h Δ i)) - shannonEnt (multiBlockLaw M m h Δ) := by
  have hpyth := multiBlock_kl_eq_totalCorr_add_marginals M m h Δ
  have hkl_joint := klDiv_unif_eq_sub_shannonEnt (multiBlockLaw M m h Δ) (sum_multiBlockLaw hM Δ)
  have hkl_marg : ∀ i : Fin m,
      klDiv (multiMarginal M m h Δ i) unifLaw =
        Real.log (Fintype.card (Fin h → Fin 10) : ℝ) - shannonEnt (multiMarginal M m h Δ i) :=
    fun i => klDiv_unif_eq_sub_shannonEnt _ (sum_multiMarginal hM Δ i)
  have hcard_joint : Real.log (Fintype.card (Fin m → Fin h → Fin 10) : ℝ) =
      (m : ℝ) * Real.log (Fintype.card (Fin h → Fin 10) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hsum_marg : ∑ i : Fin m, klDiv (multiMarginal M m h Δ i) unifLaw =
      (m : ℝ) * Real.log (Fintype.card (Fin h → Fin 10) : ℝ) -
        ∑ i : Fin m, shannonEnt (multiMarginal M m h Δ i) := by
    simp_rw [hkl_marg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hkl_joint, hcard_joint, hsum_marg] at hpyth
  linarith

/-- Nonnegativity and explicit `O(L^2 / log₂ M)` upper bound on Watanabe `m`-fold total
correlation for `m` pairwise-disjoint length-`h` blocks inside `[0, L)`. -/
theorem multiTotalCorr_bounds {M m h L : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hLpos : 1 ≤ L)
    (Δ : Fin m → ℕ)
    (hsep : ∀ i j : Fin m, i.val < j.val → Δ i + h ≤ Δ j)
    (hL : ∀ i : Fin m, Δ i + h ≤ L) :
    0 ≤ multiTotalCorr M m h Δ ∧
    multiTotalCorr M m h Δ ≤ 25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  let P := multiBlockLaw M m h Δ
  let Marg := multiMarginal M m h Δ
  have hM0 : 0 < M := by omega
  have hP_nn : ∀ u, 0 ≤ P u := multiBlockLaw_nonneg M m h Δ
  have hM_nn : ∀ i v, 0 ≤ Marg i v := multiMarginal_nonneg M m h Δ
  have hsumProd : ∑ u : Fin m → Fin h → Fin 10, (∏ i : Fin m, Marg i (u i)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => sum_multiMarginal hM0 Δ i
  have hsupp : ∀ u, 0 < P u → 0 < ∏ i : Fin m, Marg i (u i) := fun u hPu =>
    Finset.prod_pos fun i _ => lt_of_lt_of_le hPu (multiBlockLaw_le_marginal M m h Δ u i)
  constructor
  · exact gibbs_ineq P (fun u => ∏ i : Fin m, Marg i (u i)) hP_nn
      (fun u => Finset.prod_nonneg fun i _ => hM_nn i (u i))
      (sum_multiBlockLaw hM0 Δ) hsumProd hsupp
  · have hpyth := multiBlock_kl_eq_totalCorr_add_marginals M m h Δ
    have hkl_bd := multiBlock_kl_bound hM hh hLpos Δ hsep hL
    have hmarg_nn : 0 ≤ ∑ i : Fin m, klDiv (Marg i) unifLaw :=
      Finset.sum_nonneg fun i _ =>
        gibbs_ineq (Marg i) unifLaw (hM_nn i) (fun _ => by unfold unifLaw; positivity)
          (sum_multiMarginal hM0 Δ i) (by unfold unifLaw; simp)
          (fun _ _ => by unfold unifLaw; positivity)
    linarith

/-- Watanabe `m`-fold total correlation vanishes as `M → ∞` for any `m` disjoint length-`h` blocks. -/
theorem multiTotalCorr_tendsto_zero {m h : ℕ} (hh : 1 ≤ h)
    (Δ : Fin m → ℕ) (hsep : ∀ i j : Fin m, i.val < j.val → Δ i + h ≤ Δ j) :
    Filter.Tendsto (fun M : ℕ => multiTotalCorr M m h Δ) Filter.atTop (nhds 0) := by
  let L := Finset.univ.sup Δ + h
  have hLpos : 1 ≤ L := by dsimp [L]; omega
  have hL : ∀ i : Fin m, Δ i + h ≤ L := fun i => by
    have := Finset.le_sup (f := Δ) (Finset.mem_univ i); dsimp [L]; omega
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have htop : Filter.Tendsto (fun M : ℕ => 25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := 25000 * (L : ℝ) ^ 2)).div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (multiTotalCorr_bounds hM hh hLpos Δ hsep hL).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (multiTotalCorr_bounds hM hh hLpos Δ hsep hL).2

/-! ## 2. Conditional Shannon Entropy Rate & Block Entropy Rate -/

/-- Monotonicity of empirical block KL redundancy in block length: `kl M h ≤ kl M (h + 1)`. -/
theorem kl_mono_succ (M h : ℕ) : kl M h ≤ kl M (h + 1) := by
  unfold kl
  let π : (Fin (h + 1) → Fin 10) → (Fin h → Fin 10) := fun w j => w (Fin.castSucc j)
  have hP : pushforwardLaw π (empLaw M (h + 1)) = empLaw M h := by
    have h1 := pushforward_empLaw_eq_coordEmpLaw M (Fin.castSucc : Fin h → Fin (h + 1))
    rw [h1]
    funext u; unfold coordEmpLaw empLaw; rfl
  have hQ : pushforwardLaw π (unifLaw : (Fin (h + 1) → Fin 10) → ℝ) = unifLaw :=
    pushforward_unifLaw_coord (Fin.castSucc_injective h)
  rw [← hP, ← hQ]
  exact klDiv_pushforward_le π (empLaw M (h + 1)) unifLaw (empLaw_nonneg M (h + 1))
    (fun _ => by unfold unifLaw; positivity)

/-- Empirical conditional Shannon entropy `H_M(D_{n+h} | D_n, ..., D_{n+h-1})`
defined as `shannonEnt (empLaw M (h + 1)) - shannonEnt (empLaw M h)`. -/
def condBlockEntropy (M h : ℕ) : ℝ :=
  shannonEnt (empLaw M (h + 1)) - shannonEnt (empLaw M h)

/-- Exact identity relating conditional entropy to the KL increment:
`condBlockEntropy M h = log 10 - (kl M (h + 1) - kl M h)`. -/
theorem condBlockEntropy_eq_log10_sub_kl_diff {M : ℕ} (hM : 0 < M) (h : ℕ) :
    condBlockEntropy M h = Real.log 10 - (kl M (h + 1) - kl M h) := by
  unfold condBlockEntropy kl
  have h1 := klDiv_unif_eq_sub_shannonEnt (empLaw M (h + 1)) (sum_empLaw hM (h + 1))
  have h0 := klDiv_unif_eq_sub_shannonEnt (empLaw M h) (sum_empLaw hM h)
  have hc1 : Real.log (Fintype.card (Fin (h + 1) → Fin 10) : ℝ) = ((h + 1 : ℕ) : ℝ) * Real.log 10 := by
    simp [Real.log_pow]
  have hc0 : Real.log (Fintype.card (Fin h → Fin 10) : ℝ) = (h : ℝ) * Real.log 10 := by
    simp [Real.log_pow]
  rw [hc1] at h1; rw [hc0] at h0
  push_cast at h1
  linarith

/-- Sharp two-sided quantitative bounds on empirical conditional Shannon entropy:
`log 10 - 25000 * (h + 1)^2 / log₂ M ≤ condBlockEntropy M h ≤ log 10`. -/
theorem condBlockEntropy_bounds {M : ℕ} (hM : 2 ≤ M) (h : ℕ) :
    Real.log 10 - 25000 * ((h + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) ≤ condBlockEntropy M h ∧
    condBlockEntropy M h ≤ Real.log 10 := by
  have hM0 : 0 < M := by omega
  rw [condBlockEntropy_eq_log10_sub_kl_diff hM0 h]
  have hmono := kl_mono_succ M h
  have hkl_nn : 0 ≤ kl M h :=
    gibbs_ineq (empLaw M h) unifLaw (empLaw_nonneg M h) (fun _ => by unfold unifLaw; positivity)
      (sum_empLaw hM0 h) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
  have hkl_up := kl_bound hM (by omega : 1 ≤ h + 1)
  constructor <;> linarith

/-- The conditional Shannon entropy of the next digit given `h` previous digits converges to
the maximal value `log 10` as `M → ∞`. -/
theorem condBlockEntropy_tendsto_log10 (h : ℕ) :
    Filter.Tendsto (fun M : ℕ => condBlockEntropy M h) Filter.atTop (nhds (Real.log 10)) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hlow : Filter.Tendsto
      (fun M : ℕ => Real.log 10 - 25000 * ((h + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
      Filter.atTop (nhds (Real.log 10)) := by
    have h0 := (tendsto_const_nhds (x := 25000 * ((h + 1 : ℕ) : ℝ) ^ 2)).div_atTop hlog
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (condBlockEntropy_bounds hM h).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (condBlockEntropy_bounds hM h).2

/-- The empirical per-digit Shannon block entropy rate `shannonEnt (empLaw M h) / h` converges
to the maximum `log 10` as `M → ∞` for every block length `h ≥ 1`. -/
theorem block_entropy_rate_tendsto {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => shannonEnt (empLaw M h) / (h : ℝ))
      Filter.atTop (nhds (Real.log 10)) := by
  have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hlow : Filter.Tendsto
      (fun M : ℕ => Real.log 10 - (25000 * (h : ℝ) / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds (Real.log 10)) := by
    have h0 := (tendsto_const_nhds (x := 25000 * (h : ℝ))).div_atTop hlog
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    have hM0 : 0 < M := by omega
    have hkl_eq := klDiv_unif_eq_sub_shannonEnt (empLaw M h) (sum_empLaw hM0 h)
    have hc : Real.log (Fintype.card (Fin h → Fin 10) : ℝ) = (h : ℝ) * Real.log 10 := by
      simp [Real.log_pow]
    rw [hc] at hkl_eq
    have hkl_bd : klDiv (empLaw M h) unifLaw ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
      kl_bound hM hh
    have hsh : (h : ℝ) * Real.log 10 - 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) ≤
        shannonEnt (empLaw M h) := by linarith
    have hdiv := div_le_div_of_nonneg_right hsh hpos.le
    have hrew : ((h : ℝ) * Real.log 10 - 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / (h : ℝ) =
        Real.log 10 - 25000 * (h : ℝ) / Real.logb 2 (M : ℝ) := by
      field_simp [hpos.ne']
    rwa [hrew] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hkl_eq := klDiv_unif_eq_sub_shannonEnt (empLaw M h) (sum_empLaw (by omega) h)
    have hc : Real.log (Fintype.card (Fin h → Fin 10) : ℝ) = (h : ℝ) * Real.log 10 := by
      simp [Real.log_pow]
    rw [hc] at hkl_eq
    have hkl_nn : 0 ≤ klDiv (empLaw M h) unifLaw :=
      gibbs_ineq (empLaw M h) unifLaw (empLaw_nonneg M h) (fun _ => by unfold unifLaw; positivity)
        (sum_empLaw (by omega) h) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have hsh : shannonEnt (empLaw M h) ≤ (h : ℝ) * Real.log 10 := by linarith
    have hdiv := div_le_div_of_nonneg_right hsh hpos.le
    rwa [mul_div_cancel_left₀ _ hpos.ne'] at hdiv

/-! ## 3. Rényi-2 Collision Probability & Collision Entropy -/

/-- Empirical `h`-block collision probability (index of coincidence / purity) on `[0, M)`. -/
def collisionProb (M h : ℕ) : ℝ :=
  ∑ u : Fin h → Fin 10, (empLaw M h u) ^ 2

/-- Empirical Rényi-2 (collision) entropy `-log (∑ u, (empLaw M h u)^2)`. -/
def renyi2Ent (M h : ℕ) : ℝ :=
  - Real.log (collisionProb M h)

private lemma sum_sq_sub_unif {α : Type*} [Fintype α] [Nonempty α] (P : α → ℝ)
    (hsumP : ∑ x, P x = 1) :
    ∑ x : α, (P x - (unifLaw x : ℝ)) ^ 2 = (∑ x : α, (P x) ^ 2) - 1 / (Fintype.card α : ℝ) := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hexp : ∀ x : α, (P x - (unifLaw x : ℝ)) ^ 2 =
      (P x) ^ 2 - (2 / (Fintype.card α : ℝ)) * P x + (1 / (Fintype.card α : ℝ)) ^ 2 := fun x => by
    unfold unifLaw; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]; ring

private lemma sum_sq_le_sq_sum {α : Type*} [Fintype α] (a : α → ℝ) (ha : ∀ x, 0 ≤ a x) :
    ∑ x : α, (a x) ^ 2 ≤ (∑ x : α, a x) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum; intro x _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun y _ => ha y) (Finset.mem_univ x)) (ha x)

/-- Sharp two-sided quantitative bounds on empirical `h`-block collision probability:
`1 / 10^h ≤ collisionProb M h ≤ 1 / 10^h + 50000 * h^2 / log₂ M`. -/
theorem collisionProb_bounds {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    1 / (10 : ℝ) ^ h ≤ collisionProb M h ∧
    collisionProb M h ≤ 1 / (10 : ℝ) ^ h + 50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  have hM0 : 0 < M := by omega
  have hident := sum_sq_sub_unif (empLaw M h) (sum_empLaw hM0 h)
  have hcard : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
  rw [hcard] at hident
  have hsq_nn : 0 ≤ ∑ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun u _ => sq_nonneg _
  constructor
  · change 1 / (10 : ℝ) ^ h ≤ ∑ u : Fin h → Fin 10, (empLaw M h u) ^ 2
    linarith
  · have hl2_l1 : ∑ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 ≤
        (∑ u : Fin h → Fin 10, |empLaw M h u - (unifLaw u : ℝ)|) ^ 2 := by
      have hrew : ∀ u, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 = |empLaw M h u - (unifLaw u : ℝ)| ^ 2 :=
        fun u => (sq_abs _).symm
      simp_rw [hrew]
      exact sum_sq_le_sq_sum _ fun u => abs_nonneg _
    have htv : ∑ u : Fin h → Fin 10, |empLaw M h u - (unifLaw u : ℝ)| = 2 * tvDist (empLaw M h) unifLaw := by
      unfold tvDist; ring
    have hpinsk := pinsker_ineq (empLaw M h) unifLaw (empLaw_nonneg M h)
      (fun _ => by unfold unifLaw; positivity) (sum_empLaw hM0 h) (by unfold unifLaw; simp)
    have hkl_nn : 0 ≤ klDiv (empLaw M h) unifLaw :=
      gibbs_ineq (empLaw M h) unifLaw (empLaw_nonneg M h) (fun _ => by unfold unifLaw; positivity)
        (sum_empLaw hM0 h) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have htv_sq : (2 * tvDist (empLaw M h) unifLaw) ^ 2 ≤ 2 * klDiv (empLaw M h) unifLaw := by
      have h1 : (tvDist (empLaw M h) unifLaw) ^ 2 ≤ (Real.sqrt (klDiv (empLaw M h) unifLaw / 2)) ^ 2 :=
        pow_le_pow_left₀ (by unfold tvDist; positivity) hpinsk 2
      rw [Real.sq_sqrt (by linarith)] at h1
      linarith
    have hkl_up : klDiv (empLaw M h) unifLaw ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
      kl_bound hM hh
    have h50 : 2 * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
        50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    change ∑ u : Fin h → Fin 10, (empLaw M h u) ^ 2 ≤ _
    rw [htv] at hl2_l1
    linarith

/-- Empirical `h`-block collision probability converges to `1 / 10^h` as `M → ∞`. -/
theorem collisionProb_tendsto {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => collisionProb M h) Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hup : Filter.Tendsto
      (fun M : ℕ => 1 / (10 : ℝ) ^ h + 50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) := by
    have h0 := (tendsto_const_nhds (x := 50000 * (h : ℝ) ^ 2)).div_atTop hlog
    simpa [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (collisionProb_bounds hM hh).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (collisionProb_bounds hM hh).2

/-- Upper bound on empirical Rényi-2 entropy: `renyi2Ent M h ≤ h * log 10` for all `M ≥ 1`. -/
theorem renyi2Ent_le {M : ℕ} (hM : 1 ≤ M) (h : ℕ) :
    renyi2Ent M h ≤ (h : ℝ) * Real.log 10 := by
  have hident := sum_sq_sub_unif (empLaw M h) (sum_empLaw (by omega) h)
  have hcard : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
  rw [hcard] at hident
  have hsq_nn : 0 ≤ ∑ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun u _ => sq_nonneg _
  have hlow : 1 / (10 : ℝ) ^ h ≤ collisionProb M h := by
    change 1 / (10 : ℝ) ^ h ≤ ∑ u : Fin h → Fin 10, (empLaw M h u) ^ 2
    linarith
  have hpos : 0 < 1 / (10 : ℝ) ^ h := by positivity
  have hlog_le := Real.log_le_log hpos hlow
  rw [one_div, Real.log_inv, Real.log_pow] at hlog_le
  unfold renyi2Ent; linarith

/-- Empirical Rényi-2 (collision) entropy converges to the maximal value `h * log 10` as `M → ∞`. -/
theorem renyi2Ent_tendsto {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => renyi2Ent M h) Filter.atTop (nhds ((h : ℝ) * Real.log 10)) := by
  have hpos : (1 / (10 : ℝ) ^ h) ≠ 0 := by positivity
  have hcont : ContinuousAt (fun x : ℝ => - Real.log x) (1 / (10 : ℝ) ^ h) :=
    (Real.continuousAt_log hpos).neg
  have hlim := hcont.tendsto.comp (collisionProb_tendsto hh)
  have hval : - Real.log (1 / (10 : ℝ) ^ h) = (h : ℝ) * Real.log 10 := by
    rw [one_div, Real.log_inv, Real.log_pow, neg_neg]
  rwa [hval] at hlim

end
end Suffix303

#print axioms Suffix303.multiBlock_kl_eq_totalCorr_add_marginals
#print axioms Suffix303.multiTotalCorr_eq_entropy_gap
#print axioms Suffix303.multiTotalCorr_bounds
#print axioms Suffix303.multiTotalCorr_tendsto_zero
#print axioms Suffix303.kl_mono_succ
#print axioms Suffix303.condBlockEntropy_eq_log10_sub_kl_diff
#print axioms Suffix303.condBlockEntropy_bounds
#print axioms Suffix303.condBlockEntropy_tendsto_log10
#print axioms Suffix303.block_entropy_rate_tendsto
#print axioms Suffix303.collisionProb_bounds
#print axioms Suffix303.collisionProb_tendsto
#print axioms Suffix303.renyi2Ent_le
#print axioms Suffix303.renyi2Ent_tendsto
