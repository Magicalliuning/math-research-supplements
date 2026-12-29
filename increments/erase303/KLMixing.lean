import KLEffective
/-!
# KL Data-Processing Inequality, Arithmetic-Progression Normality, and Pairwise Block Mixing

Builds on `KLNormality.lean` and `KLEffective.lean` to prove unconditional ergodic mixing,
mutual-information decay, correlation decay, and arithmetic-progression base-10 normality on
the true greedy digit stream `D` of OEIS A303462:

* `klDiv_pushforward_le`: general finite KL data-processing inequality
  `klDiv (pushforwardLaw π P) (pushforwardLaw π Q) ≤ klDiv P Q`.
* `coord_kl_bound`: for any `M ≥ 2`, `1 ≤ L`, and any injective coordinate selector
  `idx : Fin h → Fin L`, the empirical law `coordEmpLaw M idx` of
  `y ↦ (D (y + idx 0), ..., D (y + idx (h - 1)))` (`y < M`) satisfies
  `klDiv (coordEmpLaw M idx) unifLaw ≤ 25000 * L^2 / log₂ M`.
* `ap_kl_bound` & `ap_base10_normality`: for EVERY arithmetic-progression step `a ≥ 1`,
  block length `h ≥ 1`, and word `u : Fin h → Fin 10`, the AP empirical law satisfies
  `klDiv (apEmpLaw M a h) unifLaw ≤ 25000 * ((h - 1) * a + 1)^2 / log₂ M` and
  `apEmpLaw M a h u → 1 / 10^h` as `M → ∞`.
* `joint_block_kl_bound` & `block_mixing`: for EVERY block length `h ≥ 1` and lag `Δ ≥ h`,
  the joint empirical law `jointBlockLaw M h Δ` of `(D[y..y+h), D[y+Δ..y+Δ+h))` satisfies
  `klDiv (jointBlockLaw M h Δ) unifLaw ≤ 25000 * (Δ + h)^2 / log₂ M`, so
  `jointBlockLaw M h Δ (u, v) → 1 / 10^(2h)` as `M → ∞`.
* `mutual_info_bound` & `mutual_info_tendsto_zero`: the empirical Shannon mutual information
  `I_M(X_0; X_Δ)` between `D[y..y+h)` and `D[y+Δ..y+Δ+h)` satisfies
  `0 ≤ mutualInfo M h Δ ≤ 25000 * (Δ + h)^2 / log₂ M → 0`.
* `observable_mixing_bound`: for any bounded observables `f, g : (Fin h → Fin 10) → ℝ`
  (`|f| ≤ A`, `|g| ≤ B`) and lag `Δ ≥ h`,
  `|E_M[f(X_0) g(X_Δ)] - E_unif[f] * E_unif[g]| ≤ 2 * A * B * √(12500 * (Δ + h)^2 / log₂ M)`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Finite KL Data-Processing Inequality -/

/-- Pushforward of a mass function `P : α → ℝ` along `π : α → β`. -/
def pushforwardLaw {α β : Type*} [Fintype α] (π : α → β) (P : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x => π x = y, P x

theorem pushforwardLaw_nonneg {α β : Type*} [Fintype α] (π : α → β) {P : α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (y : β) : 0 ≤ pushforwardLaw π P y :=
  Finset.sum_nonneg fun x _ => hP x

theorem sum_pushforwardLaw {α β : Type*} [Fintype α] [Fintype β] (π : α → β) (P : α → ℝ) :
    ∑ y : β, pushforwardLaw π P y = ∑ x : α, P x := by
  unfold pushforwardLaw
  exact Finset.sum_fiberwise Finset.univ π P

/-- Data-Processing Inequality for finite KL divergence: pushing forward both `P` and `Q`
along any map `π : α → β` cannot increase `klDiv`. -/
theorem klDiv_pushforward_le {α β : Type*} [Fintype α] [Fintype β] (π : α → β)
    (P Q : α → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 < Q x) :
    klDiv (pushforwardLaw π P) (pushforwardLaw π Q) ≤ klDiv P Q := by
  unfold klDiv
  have hpart : ∑ x : α, klTerm (P x) (Q x) =
      ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => π x = y), klTerm (P x) (Q x) :=
    (Finset.sum_fiberwise Finset.univ π (fun x => klTerm (P x) (Q x))).symm
  rw [hpart]
  apply Finset.sum_le_sum; intro y _
  let S := Finset.univ.filter fun x : α => π x = y
  by_cases hPy : pushforwardLaw π P y = 0
  · change (if pushforwardLaw π P y = 0 then 0 else _) ≤ ∑ x ∈ S, klTerm (P x) (Q x)
    rw [if_pos hPy]
    have hall0 : ∀ x ∈ S, P x = 0 := fun x hx => by
      have hle : P x ≤ ∑ z ∈ S, P z := Finset.single_le_sum (fun z _ => hP z) hx
      change P x ≤ pushforwardLaw π P y at hle
      linarith [hP x]
    have hsum0 : ∑ x ∈ S, klTerm (P x) (Q x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [klTerm, hall0 x hx]
    rw [hsum0]
  · have hPy_pos : 0 < pushforwardLaw π P y :=
      lt_of_le_of_ne (pushforwardLaw_nonneg π hP y) (Ne.symm hPy)
    unfold klTerm; rw [if_neg hPy]
    exact log_sum_ineq S P Q (fun x _ => hP x) (fun x _ => hQ x) hPy_pos

/-! ## 2. Coordinate Projections & General `coord_kl_bound` -/

/-- Empirical distribution of arbitrary coordinate projections `(D (y + idx j))_{j : Fin h}`
over `y ∈ [0, M)`. -/
def coordEmpLaw (M : ℕ) {h L : ℕ} (idx : Fin h → Fin L) (u : Fin h → Fin 10) : ℝ :=
  (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val).card : ℝ) /
    (M : ℝ)

theorem coordEmpLaw_nonneg (M : ℕ) {h L : ℕ} (idx : Fin h → Fin L) (u : Fin h → Fin 10) :
    0 ≤ coordEmpLaw M idx u := by
  unfold coordEmpLaw; positivity

theorem sum_coordEmpLaw {M : ℕ} (hM : 0 < M) {h L : ℕ} (idx : Fin h → Fin L) :
    ∑ u : Fin h → Fin 10, coordEmpLaw M idx u = 1 := by
  unfold coordEmpLaw
  rw [← Finset.sum_div]
  have htot : ∑ u : Fin h → Fin 10,
      ((Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val).card = M := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.range M) (t := (Finset.univ : Finset (Fin h → Fin 10)))
      (f := fun y (j : Fin h) => ⟨D (y + (idx j).val), bounded _⟩)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_range] at hfib
    conv_rhs => rw [hfib]
    apply Finset.sum_congr rfl; intro u _
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _; constructor
    · intro h; funext j; exact Fin.ext (h j)
    · intro h j; exact congrArg Fin.val (congrFun h j)
  have hcast : ∑ u : Fin h → Fin 10,
      (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val).card : ℝ) =
      (M : ℝ) := by exact_mod_cast htot
  rw [hcast, div_self (by positivity)]

/-- Pushforward of `empLaw M L` along coordinate restriction `w ↦ w ∘ idx` equals
`coordEmpLaw M idx`. -/
theorem pushforward_empLaw_eq_coordEmpLaw (M : ℕ) {h L : ℕ} (idx : Fin h → Fin L) :
    pushforwardLaw (fun (w : Fin L → Fin 10) (j : Fin h) => w (idx j)) (empLaw M L) =
      coordEmpLaw M idx := by
  funext u
  unfold pushforwardLaw empLaw coordEmpLaw
  rw [← Finset.sum_div]
  congr 1
  have hnat : ∑ w ∈ Finset.univ.filter (fun (w : Fin L → Fin 10) => (fun j => w (idx j)) = u),
      ((Finset.range M).filter fun y => ∀ t : Fin L, D (y + t.val) = (w t).val).card =
      ((Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val).card := by
    let S := (Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val
    let W := Finset.univ.filter fun (w : Fin L → Fin 10) => (fun j => w (idx j)) = u
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := W)
      (f := fun y (t : Fin L) => ⟨D (y + t.val), bounded _⟩)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        funext j; exact Fin.ext ((Finset.mem_filter.mp hy).2 j)⟩)
    rw [hfib]
    apply Finset.sum_congr rfl; intro w hw
    congr 1; ext y
    have hwu : (fun j => w (idx j)) = u := (Finset.mem_filter.mp hw).2
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hyM, hall⟩
      refine ⟨⟨hyM, fun j => ?_⟩, ?_⟩
      · rw [hall (idx j), ← congrFun hwu j]
      · funext t; exact Fin.ext (hall t)
    · intro ⟨⟨hyM, _⟩, hfun⟩
      exact ⟨hyM, fun t => congrArg Fin.val (congrFun hfun t)⟩
  have hcast : (∑ w ∈ Finset.univ.filter (fun (w : Fin L → Fin 10) => (fun j => w (idx j)) = u),
      (((Finset.range M).filter fun y => ∀ t : Fin L, D (y + t.val) = (w t).val).card : ℝ)) =
      (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + (idx j).val) = (u j).val).card : ℝ) := by
    exact_mod_cast hnat
  refine Eq.trans ?_ hcast
  refine Finset.sum_congr (by ext w; simp) (fun w _ => ?_)
  congr 1

/-- For injective `idx : Fin h → Fin L`, the pushforward of `unifLaw` on `Fin L → Fin 10`
is `unifLaw` on `Fin h → Fin 10`. -/
theorem pushforward_unifLaw_coord {h L : ℕ} {idx : Fin h → Fin L} (hinj : Function.Injective idx) :
    pushforwardLaw (fun (w : Fin L → Fin 10) (j : Fin h) => w (idx j))
      (unifLaw : (Fin L → Fin 10) → ℝ) = (unifLaw : (Fin h → Fin 10) → ℝ) := by
  funext u
  unfold pushforwardLaw unifLaw
  rw [Finset.sum_const, nsmul_eq_mul]
  let img : Finset (Fin L) := Finset.univ.image idx
  have himg_card : img.card = h := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : h ≤ L := by
    have := Finset.card_le_univ img; rw [himg_card, Fintype.card_fin] at this; exact this
  let rem : Finset (Fin L) := Finset.univ \ img
  have hrem_card : rem.card = L - h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ img)
    rw [Finset.card_univ, Fintype.card_fin, himg_card] at h1
    change rem.card + h = L at h1; omega
  let W := Finset.univ.filter fun (w : Fin L → Fin 10) => (fun j => w (idx j)) = u
  have hW_card : W.card = 10 ^ (L - h) := by
    have h1 : W.card ≤ (Finset.univ : Finset (↥rem → Fin 10)).card := by
      apply Finset.card_le_card_of_injOn (fun (w : Fin L → Fin 10) (t : ↥rem) => w t.val)
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ h1 w₂ h2 heq
        have hw1 := (Finset.mem_filter.mp h1).2
        have hw2 := (Finset.mem_filter.mp h2).2
        funext t
        by_cases ht : t ∈ img
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
          exact (congrFun hw1 j).trans (congrFun hw2 j).symm
        · exact congrFun heq ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
    have h2 : (Finset.univ : Finset (↥rem → Fin 10)).card ≤ W.card := by
      let ext (v : ↥rem → Fin 10) : Fin L → Fin 10 := fun t =>
        if ht : t ∈ img then u (Classical.choose (Finset.mem_image.mp ht))
        else v ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
      apply Finset.card_le_card_of_injOn ext
      · intro v _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext j
        have hj : idx j ∈ img := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        dsimp only [ext]; rw [dif_pos hj]
        have hspec := (Classical.choose_spec (Finset.mem_image.mp hj)).2
        rw [hinj hspec]
      · intro v₁ _ v₂ _ heq
        funext t
        have hnt : t.val ∉ img := (Finset.mem_sdiff.mp t.property).2
        have ht := congrFun heq t.val
        dsimp only [ext] at ht
        rw [dif_neg hnt, dif_neg hnt] at ht
        exact ht
    have hcard_rem : (Finset.univ : Finset (↥rem → Fin 10)).card = 10 ^ (L - h) := by
      simp [Fintype.card_fin, hrem_card]
    omega
  have hcard_eq : ∀ {inst : DecidablePred fun x : Fin L → Fin 10 => (fun (w : Fin L → Fin 10) j => w (idx j)) x = u},
      (@Finset.filter _ (fun x : Fin L → Fin 10 => (fun (w : Fin L → Fin 10) j => w (idx j)) x = u) inst Finset.univ).card = W.card := by
    intro inst
    exact Finset.card_bij (fun a _ => a) (fun a ha => by simpa [W] using ha)
      (fun _ _ _ _ h => h) (fun b hb => ⟨b, by simpa [W] using hb, rfl⟩)
  rw [hcard_eq, hW_card]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (10 : ℝ) ^ L = (10 : ℝ) ^ (L - h) * (10 : ℝ) ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  field_simp

/-- Master coordinate-projection KL bound: for ANY `M ≥ 2`, `1 ≤ L`, and ANY injective
`idx : Fin h → Fin L`, `klDiv (coordEmpLaw M idx) unifLaw ≤ 25000 * L^2 / log₂ M`. -/
theorem coord_kl_bound {M h L : ℕ} (hM : 2 ≤ M) (hL : 1 ≤ L)
    {idx : Fin h → Fin L} (hinj : Function.Injective idx) :
    klDiv (coordEmpLaw M idx) unifLaw ≤ 25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  let π : (Fin L → Fin 10) → (Fin h → Fin 10) := fun w j => w (idx j)
  have h1 : klDiv (pushforwardLaw π (empLaw M L)) (pushforwardLaw π unifLaw) ≤
      klDiv (empLaw M L) unifLaw :=
    klDiv_pushforward_le π (empLaw M L) unifLaw (empLaw_nonneg M L)
      (fun _ => by unfold unifLaw; positivity)
  rw [pushforward_empLaw_eq_coordEmpLaw, pushforward_unifLaw_coord hinj] at h1
  exact h1.trans (kl_bound hM hL)

/-! ## 3. Arithmetic-Progression Base-10 Normality -/

/-- Coordinate selector for arithmetic progression `0, a, 2a, ..., (h - 1) * a`. -/
def apIdx (a h : ℕ) : Fin h → Fin ((h - 1) * a + 1) :=
  fun j => ⟨j.val * a, by
    have hj : j.val ≤ h - 1 := by omega
    have hmul : j.val * a ≤ (h - 1) * a := Nat.mul_le_mul_right a hj
    omega⟩

theorem apIdx_injective {a : ℕ} (ha : 1 ≤ a) (h : ℕ) : Function.Injective (apIdx a h) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp only [apIdx] at hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) hv)

/-- Empirical law of arithmetic-progression `h`-tuples `(D y, D (y + a), ..., D (y + (h-1)*a))`. -/
def apEmpLaw (M a h : ℕ) : (Fin h → Fin 10) → ℝ := coordEmpLaw M (apIdx a h)

/-- Explicit KL divergence bound for arithmetic-progression `h`-tuples of step `a ≥ 1`. -/
theorem ap_kl_bound {M a h : ℕ} (hM : 2 ≤ M) (ha : 1 ≤ a) (_hh : 1 ≤ h) :
    klDiv (apEmpLaw M a h) unifLaw ≤
      25000 * (((h - 1) * a + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
  coord_kl_bound hM (by omega) (apIdx_injective ha h)

/-- Unconditional arithmetic-progression base-10 normality on the greedy digit stream `D`:
for EVERY step `a ≥ 1`, block length `h ≥ 1`, and word `u : Fin h → Fin 10`,
`#{y < M | ∀ j < h, D (y + j * a) = u j} / M → 1 / 10^h` as `M → ∞`. -/
theorem ap_base10_normality {a h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    Filter.Tendsto (fun M : ℕ => apEmpLaw M a h u) Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) := by
  let L := (h - 1) * a + 1
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have heq : (fun M : ℕ => Real.logb 2 (M : ℝ)) = fun M : ℕ => Real.log (M : ℝ) * (Real.log 2)⁻¹ := by
      funext M; rw [Real.logb, div_eq_mul_inv]
    rw [heq]
    exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1
  have herr_tend : Filter.Tendsto
      (fun M : ℕ => 2 * Real.sqrt ((25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ => (25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog).div_const 2
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Real.sqrt_zero] using h2.const_mul 2
  have hunif : (unifLaw u : ℝ) = 1 / (10 : ℝ) ^ h := by
    unfold unifLaw; simp [Fintype.card_fin]
  rw [← hunif]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp herr_tend) ε hε
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMN0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
  have hdiff : |apEmpLaw M a h u - unifLaw u| ≤ 2 * tvDist (apEmpLaw M a h) unifLaw := by
    unfold tvDist
    have hsingle : |apEmpLaw M a h u - unifLaw u| ≤
        ∑ w : Fin h → Fin 10, |apEmpLaw M a h w - unifLaw w| :=
      Finset.single_le_sum (f := fun w => |apEmpLaw M a h w - unifLaw w|)
        (fun w _ => abs_nonneg _) (Finset.mem_univ u)
    linarith
  have hpinsk : tvDist (apEmpLaw M a h) unifLaw ≤ Real.sqrt (klDiv (apEmpLaw M a h) unifLaw / 2) :=
    pinsker_ineq _ _ (coordEmpLaw_nonneg M _) (fun _ => by unfold unifLaw; positivity)
      (sum_coordEmpLaw (by omega) _) (by unfold unifLaw; simp)
  have hkl := ap_kl_bound hM2 ha hh
  have hsqrt : Real.sqrt (klDiv (apEmpLaw M a h) unifLaw / 2) ≤
      Real.sqrt ((25000 * (L : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsmall := hN₀ M hMN0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq]
  linarith

/-! ## 4. Pairwise Block Mixing, Mutual Information Decay, and Observable Covariance -/

/-- Coordinate selector for two disjoint length-`h` blocks at lag `Δ ≥ h`:
`[0..h)` and `[Δ..Δ+h)` inside `[0..Δ+h)`. -/
def twoBlockIdx {h Δ : ℕ} (hΔ : h ≤ Δ) : Fin (2 * h) → Fin (Δ + h) :=
  fun j => if j.val < h then ⟨j.val, by omega⟩ else ⟨Δ + (j.val - h), by omega⟩

theorem twoBlockIdx_injective {h Δ : ℕ} (hΔ : h ≤ Δ) : Function.Injective (twoBlockIdx hΔ) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp only [twoBlockIdx] at hv
  by_cases h1 : j₁.val < h
  · by_cases h2 : j₂.val < h
    · rw [if_pos h1, if_pos h2] at hv; exact Fin.ext hv
    · rw [if_pos h1, if_neg h2] at hv; dsimp only at hv; omega
  · by_cases h2 : j₂.val < h
    · rw [if_neg h1, if_pos h2] at hv; dsimp only at hv; omega
    · rw [if_neg h1, if_neg h2] at hv; dsimp only at hv; exact Fin.ext (by omega)

/-- Equivalence between `Fin (2 * h) → Fin 10` and pairs `(Fin h → Fin 10) × (Fin h → Fin 10)`. -/
def splitBlockEquiv (h : ℕ) : (Fin (2 * h) → Fin 10) ≃ (Fin h → Fin 10) × (Fin h → Fin 10) where
  toFun w := (fun j => w ⟨j.val, by omega⟩, fun j => w ⟨h + j.val, by omega⟩)
  invFun p j := if hj : j.val < h then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - h, by omega⟩
  left_inv w := by
    funext j; dsimp only; split_ifs with hj
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    apply Prod.ext
    · funext j; simp [j.isLt]
    · funext j
      have hnot : ¬(h + j.val < h) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- Joint empirical law of `(D[y..y+h), D[y+Δ..y+Δ+h))` over `y ∈ [0, M)`. -/
def jointBlockLaw (M h Δ : ℕ) (p : (Fin h → Fin 10) × (Fin h → Fin 10)) : ℝ :=
  (((Finset.range M).filter fun y =>
    (∀ j : Fin h, D (y + j.val) = (p.1 j).val) ∧
    (∀ j : Fin h, D (y + Δ + j.val) = (p.2 j).val)).card : ℝ) / (M : ℝ)

theorem jointBlockLaw_eq_coord {M h Δ : ℕ} (hΔ : h ≤ Δ)
    (p : (Fin h → Fin 10) × (Fin h → Fin 10)) :
    jointBlockLaw M h Δ p = coordEmpLaw M (twoBlockIdx hΔ) ((splitBlockEquiv h).symm p) := by
  unfold jointBlockLaw coordEmpLaw
  congr 3; ext y
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _; constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j.val < h
    · simp only [twoBlockIdx, splitBlockEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceIte, ↓reduceDIte]
      exact h1 ⟨j.val, hj⟩
    · simp only [twoBlockIdx, splitBlockEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceIte, ↓reduceDIte]
      have := h2 ⟨j.val - h, by omega⟩
      rwa [Nat.add_assoc] at this
  · intro hall
    constructor
    · intro j
      have := hall ⟨j.val, by omega⟩
      simpa [twoBlockIdx, splitBlockEquiv, Equiv.coe_fn_symm_mk, j.isLt] using this
    · intro j
      have := hall ⟨h + j.val, by omega⟩
      have hnot : ¬(h + j.val < h) := by omega
      simp only [twoBlockIdx, splitBlockEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceIte, ↓reduceDIte] at this
      have hsub : (⟨h + j.val - h, by omega⟩ : Fin h) = j := Fin.ext (by dsimp only; omega)
      rw [hsub] at this
      rwa [show h + j.val - h = j.val by omega, ← Nat.add_assoc] at this

/-- Explicit KL divergence bound for joint empirical law of `(D[y..y+h), D[y+Δ..y+Δ+h))`. -/
theorem joint_block_kl_bound {M h Δ : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hΔ : h ≤ Δ) :
    klDiv (jointBlockLaw M h Δ) unifLaw ≤ 25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  have heq : klDiv (jointBlockLaw M h Δ) unifLaw =
      klDiv (coordEmpLaw M (twoBlockIdx hΔ)) unifLaw := by
    unfold klDiv
    rw [← Equiv.sum_comp (splitBlockEquiv h)]
    apply Finset.sum_congr rfl; intro w _
    rw [jointBlockLaw_eq_coord hΔ, Equiv.symm_apply_apply]
    have hu : (unifLaw ((splitBlockEquiv h) w) : ℝ) = unifLaw w := by
      unfold unifLaw
      have hc : Fintype.card ((Fin h → Fin 10) × (Fin h → Fin 10)) =
          Fintype.card (Fin (2 * h) → Fin 10) := (Fintype.card_congr (splitBlockEquiv h)).symm
      rw [hc]
    rw [hu]
  rw [heq]
  exact coord_kl_bound hM (by omega) (twoBlockIdx_injective hΔ)

/-- Empirical Shannon mutual information `I_M(X_0; X_Δ) = D_KL(P_{X_0, X_Δ} ‖ P_{X_0} ⊗ P_{X_Δ})`
between `D[y..y+h)` and `D[y+Δ..y+Δ+h)` on `y ∈ [0, M)`. -/
def mutualInfo (M h Δ : ℕ) : ℝ :=
  let P := jointBlockLaw M h Δ
  let PX := fun u => ∑ v : Fin h → Fin 10, P (u, v)
  let PY := fun v => ∑ u : Fin h → Fin 10, P (u, v)
  klDiv P (fun p => PX p.1 * PY p.2)

/-- Exact nonnegativity and explicit `O((Δ + h)^2 / log₂ M)` upper bound on empirical
Shannon mutual information between `D[y..y+h)` and `D[y+Δ..y+Δ+h)`. -/
theorem mutual_info_bound {M h Δ : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hΔ : h ≤ Δ) :
    0 ≤ mutualInfo M h Δ ∧
    mutualInfo M h Δ ≤ 25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  let P := jointBlockLaw M h Δ
  let PX : (Fin h → Fin 10) → ℝ := fun u => ∑ v : Fin h → Fin 10, P (u, v)
  let PY : (Fin h → Fin 10) → ℝ := fun v => ∑ u : Fin h → Fin 10, P (u, v)
  have hP_nn : ∀ p, 0 ≤ P p := fun p => by
    rw [show P p = coordEmpLaw M (twoBlockIdx hΔ) ((splitBlockEquiv h).symm p) from
      jointBlockLaw_eq_coord hΔ p]
    exact coordEmpLaw_nonneg M _ _
  have hsumP : ∑ p, P p = 1 := by
    have heq : ∑ p, P p = ∑ w : Fin (2 * h) → Fin 10, coordEmpLaw M (twoBlockIdx hΔ) w := by
      rw [← Equiv.sum_comp (splitBlockEquiv h)]
      apply Finset.sum_congr rfl; intro w _
      change jointBlockLaw M h Δ ((splitBlockEquiv h) w) = _
      rw [jointBlockLaw_eq_coord hΔ, Equiv.symm_apply_apply]
    rw [heq]; exact sum_coordEmpLaw (by omega) _
  have hPX_nn : ∀ u, 0 ≤ PX u := fun u => Finset.sum_nonneg fun v _ => hP_nn (u, v)
  have hPY_nn : ∀ v, 0 ≤ PY v := fun v => Finset.sum_nonneg fun u _ => hP_nn (u, v)
  have hsumPX : ∑ u, PX u = 1 := by
    dsimp [PX]; rw [← Fintype.sum_prod_type']; exact hsumP
  have hsumPY : ∑ v, PY v = 1 := by
    dsimp [PY]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact hsumP
  have hsumProd : ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10), PX p.1 * PY p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin h → Fin 10, ∑ v : Fin h → Fin 10, PX u * PY v = PX u := fun u => by
      rw [← Finset.mul_sum, hsumPY, mul_one]
    rw [Finset.sum_congr rfl (fun u _ => hinner u), hsumPX]
  have hsupp : ∀ p, 0 < P p → 0 < PX p.1 * PY p.2 := by
    intro ⟨u, v⟩ hp
    have hx : 0 < PX u := lt_of_lt_of_le hp (Finset.single_le_sum (fun v' _ => hP_nn (u, v')) (Finset.mem_univ v))
    have hy : 0 < PY v := lt_of_lt_of_le hp (Finset.single_le_sum (fun u' _ => hP_nn (u', v)) (Finset.mem_univ u))
    exact mul_pos hx hy
  constructor
  · exact gibbs_ineq P (fun p => PX p.1 * PY p.2) hP_nn (fun p => mul_nonneg (hPX_nn p.1) (hPY_nn p.2))
      hsumP hsumProd hsupp
  · -- Identity: `klDiv P unifLaw = mutualInfo M h Δ + klDiv PX unifLaw + klDiv PY unifLaw`.
    have hid : klDiv P unifLaw = mutualInfo M h Δ + klDiv PX unifLaw + klDiv PY unifLaw := by
      have hunif_prod : ∀ p : (Fin h → Fin 10) × (Fin h → Fin 10),
          (unifLaw p : ℝ) = (unifLaw p.1 : ℝ) * (unifLaw p.2 : ℝ) := fun p => by
        unfold unifLaw; rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
      have hterm : ∀ p : (Fin h → Fin 10) × (Fin h → Fin 10),
          klTerm (P p) (unifLaw p) =
            klTerm (P p) (PX p.1 * PY p.2) +
            (if P p = 0 then 0 else P p * Real.log (PX p.1 / unifLaw p.1)) +
            (if P p = 0 then 0 else P p * Real.log (PY p.2 / unifLaw p.2)) := by
        intro p
        by_cases hp0 : P p = 0
        · simp [klTerm, hp0]
        · have hp_pos : 0 < P p := lt_of_le_of_ne (hP_nn p) (Ne.symm hp0)
          have hxy := hsupp p hp_pos
          have hx_pos : 0 < PX p.1 :=
            lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun v' _ => hP_nn (p.1, v')) (Finset.mem_univ p.2))
          have hy_pos : 0 < PY p.2 :=
            lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun u' _ => hP_nn (u', p.2)) (Finset.mem_univ p.1))
          have hux : 0 < (unifLaw p.1 : ℝ) := by unfold unifLaw; positivity
          have huy : 0 < (unifLaw p.2 : ℝ) := by unfold unifLaw; positivity
          simp only [klTerm, hp0, ↓reduceIte, hunif_prod]
          have harg : P p / (unifLaw p.1 * unifLaw p.2) =
              (P p / (PX p.1 * PY p.2)) * (PX p.1 / unifLaw p.1) * (PY p.2 / unifLaw p.2) := by
            field_simp [hx_pos.ne', hy_pos.ne', hux.ne', huy.ne']
          rw [harg, Real.log_mul (mul_pos (div_pos hp_pos hxy) (div_pos hx_pos hux)).ne' (div_pos hy_pos huy).ne',
            Real.log_mul (div_pos hp_pos hxy).ne' (div_pos hx_pos hux).ne']
          ring
      have hsumX : ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10),
          (if P p = 0 then 0 else P p * Real.log (PX p.1 / unifLaw p.1)) = klDiv PX unifLaw := by
        rw [Fintype.sum_prod_type]
        unfold klDiv
        apply Finset.sum_congr rfl; intro u _
        by_cases hxu : PX u = 0
        · unfold klTerm; rw [if_pos hxu]
          apply Finset.sum_eq_zero; intro v _
          have hp0 : P (u, v) = 0 := by
            have hle := Finset.single_le_sum (fun v' _ => hP_nn (u, v')) (Finset.mem_univ v)
            change P (u, v) ≤ PX u at hle; linarith [hP_nn (u, v)]
          simp [hp0]
        · unfold klTerm; rw [if_neg hxu]
          have hterm_v : ∀ v, (if P (u, v) = 0 then 0 else P (u, v) * Real.log (PX u / unifLaw u)) =
              P (u, v) * Real.log (PX u / unifLaw u) := fun v => by
            split_ifs with h <;> simp [h]
          rw [Finset.sum_congr rfl (fun v _ => hterm_v v), ← Finset.sum_mul]
      have hsumY : ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10),
          (if P p = 0 then 0 else P p * Real.log (PY p.2 / unifLaw p.2)) = klDiv PY unifLaw := by
        rw [Fintype.sum_prod_type_right]
        unfold klDiv
        apply Finset.sum_congr rfl; intro v _
        by_cases hyv : PY v = 0
        · unfold klTerm; rw [if_pos hyv]
          apply Finset.sum_eq_zero; intro u _
          have hp0 : P (u, v) = 0 := by
            have hle := Finset.single_le_sum (fun u' _ => hP_nn (u', v)) (Finset.mem_univ u)
            change P (u, v) ≤ PY v at hle; linarith [hP_nn (u, v)]
          simp [hp0]
        · unfold klTerm; rw [if_neg hyv]
          have hterm_u : ∀ u, (if P (u, v) = 0 then 0 else P (u, v) * Real.log (PY v / unifLaw v)) =
              P (u, v) * Real.log (PY v / unifLaw v) := fun u => by
            split_ifs with h <;> simp [h]
          rw [Finset.sum_congr rfl (fun u _ => hterm_u u), ← Finset.sum_mul]
      calc klDiv P unifLaw
          = ∑ p, (klTerm (P p) (PX p.1 * PY p.2) +
              (if P p = 0 then 0 else P p * Real.log (PX p.1 / unifLaw p.1)) +
              (if P p = 0 then 0 else P p * Real.log (PY p.2 / unifLaw p.2))) :=
            Finset.sum_congr rfl fun p _ => hterm p
        _ = (∑ p, klTerm (P p) (PX p.1 * PY p.2)) +
            (∑ p, if P p = 0 then 0 else P p * Real.log (PX p.1 / unifLaw p.1)) +
            (∑ p, if P p = 0 then 0 else P p * Real.log (PY p.2 / unifLaw p.2)) := by
            simp only [Finset.sum_add_distrib]
        _ = mutualInfo M h Δ + klDiv PX unifLaw + klDiv PY unifLaw := by
            rw [hsumX, hsumY]; rfl
    have hklX : 0 ≤ klDiv PX unifLaw :=
      gibbs_ineq PX unifLaw hPX_nn (fun _ => by unfold unifLaw; positivity) hsumPX
        (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have hklY : 0 ≤ klDiv PY unifLaw :=
      gibbs_ineq PY unifLaw hPY_nn (fun _ => by unfold unifLaw; positivity) hsumPY
        (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    linarith [joint_block_kl_bound hM hh hΔ]

/-- Unconditional pairwise block mixing: for EVERY `h ≥ 1`, lag `Δ ≥ h`, and words
`u, v : Fin h → Fin 10`, `jointBlockLaw M h Δ (u, v) → 1 / 10^(2h)` as `M → ∞`. -/
theorem block_mixing {h Δ : ℕ} (hh : 1 ≤ h) (hΔ : h ≤ Δ) (u v : Fin h → Fin 10) :
    Filter.Tendsto (fun M : ℕ => jointBlockLaw M h Δ (u, v)) Filter.atTop
      (nhds (1 / (10 : ℝ) ^ (2 * h))) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have heq : (fun M : ℕ => Real.logb 2 (M : ℝ)) = fun M : ℕ => Real.log (M : ℝ) * (Real.log 2)⁻¹ := by
      funext M; rw [Real.logb, div_eq_mul_inv]
    rw [heq]
    exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1
  have herr_tend : Filter.Tendsto
      (fun M : ℕ => 2 * Real.sqrt ((25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun M : ℕ => (25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog).div_const 2
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Real.sqrt_zero] using h2.const_mul 2
  have hunif : (unifLaw (u, v) : ℝ) = 1 / (10 : ℝ) ^ (2 * h) := by
    unfold unifLaw
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, show h + h = 2 * h by omega]
  rw [← hunif, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp herr_tend) ε hε
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMN0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
  have hP_nn : ∀ p, 0 ≤ jointBlockLaw M h Δ p := fun p => by
    rw [jointBlockLaw_eq_coord hΔ]; exact coordEmpLaw_nonneg M _ _
  have hsumP : ∑ p, jointBlockLaw M h Δ p = 1 := by
    have heq : ∑ p, jointBlockLaw M h Δ p =
        ∑ w : Fin (2 * h) → Fin 10, coordEmpLaw M (twoBlockIdx hΔ) w := by
      rw [← Equiv.sum_comp (splitBlockEquiv h)]
      apply Finset.sum_congr rfl; intro w _
      rw [jointBlockLaw_eq_coord hΔ, Equiv.symm_apply_apply]
    rw [heq]; exact sum_coordEmpLaw (by omega) _
  have hdiff : |jointBlockLaw M h Δ (u, v) - unifLaw (u, v)| ≤
      2 * tvDist (jointBlockLaw M h Δ) unifLaw := by
    unfold tvDist
    have hsingle := Finset.single_le_sum (f := fun p => |jointBlockLaw M h Δ p - unifLaw p|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ (u, v))
    linarith
  have hpinsk := pinsker_ineq (jointBlockLaw M h Δ) unifLaw hP_nn
    (fun _ => by unfold unifLaw; positivity) hsumP (by unfold unifLaw; simp; field_simp)
  have hkl := joint_block_kl_bound hM2 hh hΔ
  have hsqrt : Real.sqrt (klDiv (jointBlockLaw M h Δ) unifLaw / 2) ≤
      Real.sqrt ((25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsmall := hN₀ M hMN0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq]
  linarith

/-- Quantitative correlation/mixing decay for arbitrary bounded observables `f, g`:
`|E_M[f(X_0) g(X_Δ)] - E_unif[f] * E_unif[g]| ≤ 2 * A * B * √(12500 * (Δ + h)^2 / log₂ M)`. -/
theorem observable_mixing_bound {M h Δ : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hΔ : h ≤ Δ)
    (f g : (Fin h → Fin 10) → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ u, |f u| ≤ A) (hg : ∀ v, |g v| ≤ B) :
    |(∑ p : (Fin h → Fin 10) × (Fin h → Fin 10), jointBlockLaw M h Δ p * (f p.1 * g p.2)) -
      (∑ u, unifLaw u * f u) * (∑ v, unifLaw v * g v)| ≤
      2 * A * B * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hunif_exp : (∑ u, unifLaw u * f u) * (∑ v, unifLaw v * g v) =
      ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10), unifLaw p * (f p.1 * g p.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    have hu : (unifLaw (u, v) : ℝ) = unifLaw u * unifLaw v := by
      unfold unifLaw; rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
    rw [hu]; ring
  rw [hunif_exp, ← Finset.sum_sub_distrib]
  have h1 : |∑ p : (Fin h → Fin 10) × (Fin h → Fin 10),
      (jointBlockLaw M h Δ p * (f p.1 * g p.2) - unifLaw p * (f p.1 * g p.2))| ≤
      ∑ p, |jointBlockLaw M h Δ p - unifLaw p| * (A * B) := by
    calc |∑ p, (jointBlockLaw M h Δ p * (f p.1 * g p.2) - unifLaw p * (f p.1 * g p.2))|
        ≤ ∑ p, |jointBlockLaw M h Δ p * (f p.1 * g p.2) - unifLaw p * (f p.1 * g p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, |jointBlockLaw M h Δ p - unifLaw p| * (A * B) := by
          apply Finset.sum_le_sum; intro p _
          rw [← sub_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hf p.1) (hg p.2) (abs_nonneg _) hA) (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  have hP_nn : ∀ p, 0 ≤ jointBlockLaw M h Δ p := fun p => by
    rw [jointBlockLaw_eq_coord hΔ]; exact coordEmpLaw_nonneg M _ _
  have hsumP : ∑ p, jointBlockLaw M h Δ p = 1 := by
    have heq : ∑ p, jointBlockLaw M h Δ p =
        ∑ w : Fin (2 * h) → Fin 10, coordEmpLaw M (twoBlockIdx hΔ) w := by
      rw [← Equiv.sum_comp (splitBlockEquiv h)]
      apply Finset.sum_congr rfl; intro w _
      rw [jointBlockLaw_eq_coord hΔ, Equiv.symm_apply_apply]
    rw [heq]; exact sum_coordEmpLaw (by omega) _
  have htv_eq : ∑ p, |jointBlockLaw M h Δ p - unifLaw p| = 2 * tvDist (jointBlockLaw M h Δ) unifLaw := by
    unfold tvDist; ring
  have hpinsk := pinsker_ineq (jointBlockLaw M h Δ) unifLaw hP_nn
    (fun _ => by unfold unifLaw; positivity) hsumP (by unfold unifLaw; simp; field_simp)
  have hkl := joint_block_kl_bound hM hh hΔ
  have hdiv : klDiv (jointBlockLaw M h Δ) unifLaw / 2 ≤
      12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    have h2 : (25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    linarith
  have hsqrt : Real.sqrt (klDiv (jointBlockLaw M h Δ) unifLaw / 2) ≤
      Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) :=
    Real.sqrt_le_sqrt hdiv
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  calc |∑ p, (jointBlockLaw M h Δ p * (f p.1 * g p.2) - unifLaw p * (f p.1 * g p.2))|
      ≤ (∑ p, |jointBlockLaw M h Δ p - unifLaw p|) * (A * B) := h1
    _ = 2 * tvDist (jointBlockLaw M h Δ) unifLaw * (A * B) := by rw [htv_eq]
    _ ≤ 2 * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) * (A * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpinsk.trans hsqrt) (by norm_num)) hAB
    _ = 2 * A * B * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring

end
end Suffix303
#print axioms Suffix303.klDiv_pushforward_le
#print axioms Suffix303.coord_kl_bound
#print axioms Suffix303.ap_kl_bound
#print axioms Suffix303.ap_base10_normality
#print axioms Suffix303.joint_block_kl_bound
#print axioms Suffix303.mutual_info_bound
#print axioms Suffix303.block_mixing
#print axioms Suffix303.observable_mixing_bound
