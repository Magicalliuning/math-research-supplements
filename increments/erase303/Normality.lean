import WindowCounts
/-!
# Unconditional base-10 simple normality and block concentration on A303462

Liuning Peng (Magicalliuning), with Antigravity (continuing from OpenAI Codex).
Combines `free_fiber_bound` from `WindowCounts.lean` with an exact exponential
Markov inequality on disjoint `k`-blocks and the self-similarity identity
`D (2 * t) = D t`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Filter Topology
namespace Suffix303
noncomputable section
open scoped Classical

/-- Count of occurrences of `u : Fin k → Fin 10` at block starts in `T`. -/
def blockHit {n k : ℕ} (u : Fin k → Fin 10) (T : Finset (Fin n))
    (_hfit : ∀ r ∈ T, r.val + k ≤ n) (g : Fin n → Fin 10) : ℕ :=
  (T.filter fun r =>
    ∀ j : Fin k, ∃ h : r.val + j.val < n, g ⟨r.val + j.val, h⟩ = u j).card

theorem blockHit_mgf {n k : ℕ} (u : Fin k → Fin 10) (T : Finset (Fin n))
    (hfit : ∀ r ∈ T, r.val + k ≤ n)
    (hdisj : ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → r₁.val + k ≤ r₂.val ∨ r₂.val + k ≤ r₁.val)
    (t : ℝ) :
    ∑ g : Fin n → Fin 10, Real.exp (t * (blockHit u T hfit g : ℝ)) =
      (10 : ℝ) ^ (n - k * T.card) * (((10 : ℝ) ^ k - 1) + Real.exp t) ^ T.card := by
  let block (r : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun i => r.val ≤ i.val ∧ i.val < r.val + k
  let used : Finset (Fin n) := T.biUnion block
  have hpw : (T : Set (Fin n)).PairwiseDisjoint block := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (block r₁) (block r₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have a := (Finset.mem_filter.mp hi₁).2
    have b := (Finset.mem_filter.mp hi₂).2
    rcases hdisj r₁ hr₁ r₂ hr₂ hne with h | h <;> omega
  have hcard_block (r : Fin n) (hr : r ∈ T) : (block r).card = k := by
    have hf := hfit r hr
    have h := Finset.card_le_card_of_injOn (fun i : Fin n => i.val - r.val)
      (s := block r) (t := Finset.range k)
      (fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun i₁ hi₁ i₂ hi₂ he => by
        have a := (Finset.mem_filter.mp hi₁).2
        have b := (Finset.mem_filter.mp hi₂).2
        dsimp only at he
        exact Fin.ext (by omega))
    have h' := Finset.card_le_card_of_injOn (fun j : ℕ => if hj : j < k then (⟨r.val + j, by omega⟩ : Fin n) else r)
      (s := Finset.range k) (t := block r)
      (fun j hj => by
        have hjk : j < k := Finset.mem_range.mp hj
        simp only [hjk, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ he => by
        have h1 : j₁ < k := Finset.mem_range.mp hj₁
        have h2 : j₂ < k := Finset.mem_range.mp hj₂
        simp only [h1, h2, ↓reduceDIte] at he
        have := congrArg Fin.val he; dsimp only at this; omega)
    simp only [Finset.card_range] at h h'
    omega
  have hused_card : used.card = k * T.card := by
    rw [Finset.card_biUnion hpw]
    calc
      ∑ r ∈ T, (block r).card = ∑ _r ∈ T, k := Finset.sum_congr rfl hcard_block
      _ = k * T.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrem_card : Fintype.card {i : Fin n // i ∉ used} = n - k * T.card := by
    have := Fintype.card_subtype_compl (fun i : Fin n => i ∈ used)
    rw [Fintype.card_coe, Fintype.card_fin] at this
    omega
  let e : (Fin n → Fin 10) ≃ ((r : ↥T) → (Fin k → Fin 10)) × ({i : Fin n // i ∉ used} → Fin 10) :=
    { toFun := fun g =>
        (fun r j => g ⟨r.val.val + j.val, lt_of_lt_of_le (by omega) (hfit r.val r.property)⟩,
         fun i => g i.val)
      invFun := fun p i =>
        if hi : ∃ r : ↥T, i ∈ block r.val then
          p.1 (Classical.choose hi)
            ⟨i.val - (Classical.choose hi).val.val, by
              have := (Finset.mem_filter.mp (Classical.choose_spec hi)).2; omega⟩
        else
          p.2 ⟨i, fun hu => by
            obtain ⟨r, hr, hmem⟩ := Finset.mem_biUnion.mp hu
            exact hi ⟨⟨r, hr⟩, hmem⟩⟩
      left_inv := fun g => by
        funext i
        dsimp only
        split
        · rename_i hi
          have hb := (Classical.choose_spec hi)
          have hbd := (Finset.mem_filter.mp hb).2
          congr 1; apply Fin.ext; dsimp only; omega
        · rfl
      right_inv := fun p => by
        apply Prod.ext
        · funext r j
          dsimp only
          have hmem : (⟨r.val.val + j.val, lt_of_lt_of_le (by omega) (hfit r.val r.property)⟩ : Fin n) ∈ block r.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
          have hex : ∃ r' : ↥T, (⟨r.val.val + j.val, lt_of_lt_of_le (by omega) (hfit r.val r.property)⟩ : Fin n) ∈ block r'.val :=
            ⟨r, hmem⟩
          rw [dif_pos hex]
          let rc := Classical.choose hex
          have hsame : rc = r := by
            by_contra hne
            have hne' : rc.val ≠ r.val := fun h => hne (Subtype.ext h)
            have hd := hpw rc.property r.property hne'
            exact Finset.disjoint_left.mp hd (Classical.choose_spec hex) hmem
          have hj : (⟨(r.val.val + j.val) - rc.val.val, by
              have hval_eq : rc.val.val = r.val.val := congrArg (fun z : ↥T => z.val.val) hsame
              omega⟩ : Fin k) = j := by
            apply Fin.ext; dsimp only
            have hval_eq : rc.val.val = r.val.val := congrArg (fun z : ↥T => z.val.val) hsame
            omega
          change p.1 rc ⟨(r.val.val + j.val) - rc.val.val, _⟩ = p.1 r j
          rw [hj]
          exact congrArg (fun z : ↥T => p.1 z j) hsame
        · funext i
          dsimp only
          have hno : ¬ ∃ r : ↥T, i.val ∈ block r.val := fun ⟨r, hr⟩ =>
            i.property (Finset.mem_biUnion.mpr ⟨r.val, r.property, hr⟩)
          rw [dif_neg hno] }
  have hcnt (p : ((r : ↥T) → (Fin k → Fin 10)) × ({i : Fin n // i ∉ used} → Fin 10)) :
      (blockHit u T hfit (e.symm p) : ℝ) = ∑ r : ↥T, if p.1 r = u then (1 : ℝ) else 0 := by
    have hnat : blockHit u T hfit (e.symm p) =
        ∑ r : ↥T, if p.1 r = u then 1 else 0 := by
      unfold blockHit
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_coe_sort T]
      have hsum : ∑ r : ↥T, (if ∀ j : Fin k, ∃ h : r.val.val + j.val < n,
            e.symm p ⟨r.val.val + j.val, h⟩ = u j then 1 else 0) =
          ∑ r : ↥T, if p.1 r = u then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        have hiff : (∀ j : Fin k, ∃ h : r.val.val + j.val < n,
            e.symm p ⟨r.val.val + j.val, h⟩ = u j) ↔ p.1 r = u := by
          constructor
          · intro H
            funext j
            obtain ⟨h, heq⟩ := H j
            have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply p)) r
            have h2 := congrFun h1 j
            exact h2.symm.trans heq
          · intro H j
            have hlt : r.val.val + j.val < n := lt_of_lt_of_le (by omega) (hfit r.val r.property)
            refine ⟨hlt, ?_⟩
            have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply p)) r
            have h2 := congrFun h1 j
            exact h2.trans (congrFun H j)
        simp [hiff]
      exact hsum
    exact_mod_cast hnat
  calc
    ∑ g : Fin n → Fin 10, Real.exp (t * (blockHit u T hfit g : ℝ))
        = ∑ p, Real.exp (t * (blockHit u T hfit (e.symm p) : ℝ)) :=
          Fintype.sum_equiv e _ _ (fun g => by simp [e.symm_apply_apply])
    _ = ∑ p : ((r : ↥T) → (Fin k → Fin 10)) × ({i : Fin n // i ∉ used} → Fin 10),
          ∏ r : ↥T, Real.exp (t * if p.1 r = u then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hcnt p, Finset.mul_sum, Real.exp_sum]
    _ = (∑ _b : {i : Fin n // i ∉ used} → Fin 10, (1 : ℝ)) *
        (∑ a : (r : ↥T) → (Fin k → Fin 10), ∏ r : ↥T, Real.exp (t * if a r = u then (1 : ℝ) else 0)) := by
          rw [Fintype.sum_prod_type_right, Finset.sum_mul]
          simp only [one_mul]
    _ = (10 : ℝ) ^ (n - k * T.card) *
        ∏ _r : ↥T, ∑ c : Fin k → Fin 10, Real.exp (t * if c = u then (1 : ℝ) else 0) := by
          congr 1
          · simp [Finset.sum_const, hrem_card]
          · exact (Fintype.prod_sum (fun _r c => Real.exp (t * if c = u then (1 : ℝ) else 0))).symm
    _ = (10 : ℝ) ^ (n - k * T.card) * (((10 : ℝ) ^ k - 1) + Real.exp t) ^ T.card := by
          congr 1
          have hsingle : ∑ c : Fin k → Fin 10, Real.exp (t * if c = u then (1 : ℝ) else 0) =
              ((10 : ℝ) ^ k - 1) + Real.exp t := by
            have h1 : ∀ c : Fin k → Fin 10, Real.exp (t * if c = u then (1 : ℝ) else 0) =
                (if c = u then Real.exp t - 1 else 0) + 1 := by
              intro c; split <;> simp
            simp_rw [h1]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u (fun _ => Real.exp t - 1)]
            simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
              Nat.cast_ofNat]
            ring
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          congr 1

/-- Exponential Markov concentration bound for disjoint `k`-blocks, uniform in `n` and `T`. -/
theorem exp_markov_disjoint {k : ℕ} (u : Fin k → Fin 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (T : Finset (Fin n)) (hfit : ∀ r ∈ T, r.val + k ≤ n),
        (∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → r₁.val + k ≤ r₂.val ∨ r₂.val + k ≤ r₁.val) →
        ((Finset.univ.filter fun g : Fin n → Fin 10 =>
          ε * (n : ℝ) ≤ |(blockHit u T hfit g : ℝ) - (T.card : ℝ) / (10 : ℝ) ^ k|).card : ℝ) ≤
          2 * (10 : ℝ) ^ n * ρ ^ n := by
  let q : ℝ := (10 : ℝ) ^ k
  have hq : 0 < q := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
  have hex_pos : ∃ t : ℝ, 0 < t ∧ (q - 1 + Real.exp t) ≤ q * Real.exp (t * (1 / q + ε / 2)) := by
    let φ : ℝ → ℝ := fun t => (q - 1 + Real.exp t) - q * Real.exp (t * (1 / q + ε / 2))
    have h0 : φ 0 = 0 := by simp [φ]
    have hd : HasDerivAt φ (-q * (ε / 2)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q - 1 + Real.exp t) (Real.exp 0) 0 := by
        simpa using (Real.hasDerivAt_exp 0).const_add (q - 1)
      have h2 : HasDerivAt (fun t : ℝ => q * Real.exp (t * (1 / q + ε / 2)))
          (q * (Real.exp (0 * (1 / q + ε / 2)) * (1 * (1 / q + ε / 2)))) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (1 / q + ε / 2)).exp.const_mul q
      have hsub := h1.sub h2
      have hder : Real.exp 0 - q * (Real.exp (0 * (1 / q + ε / 2)) * (1 * (1 / q + ε / 2))) =
          -q * (ε / 2) := by
        rw [zero_mul, Real.exp_zero, one_mul, one_mul]
        field_simp
        ring
      rwa [hder] at hsub
    have hneg : -q * (ε / 2) < 0 := by nlinarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, φ t < 0 := by
      have hslope := hd.tendsto_slope_zero_right
      filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht0
      simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
      have hpos : 0 < t := ht0
      have hmul := mul_lt_mul_of_pos_left ht hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_zero] at hmul
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htp, htl⟩ := (hpos_ev.and hev).exists
    exact ⟨t, htp, by dsimp [φ] at htl; linarith⟩
  have hex_neg : ∃ t : ℝ, 0 < t ∧ (q - 1 + Real.exp (-t)) ≤ q * Real.exp (t * (-1 / q + ε / 2)) := by
    let ψ : ℝ → ℝ := fun t => (q - 1 + Real.exp (-t)) - q * Real.exp (t * (-1 / q + ε / 2))
    have h0 : ψ 0 = 0 := by simp [ψ]
    have hd : HasDerivAt ψ (-q * (ε / 2)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q - 1 + Real.exp (-t)) (Real.exp (-0) * (-1)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp).const_add (q - 1)
      have h2 : HasDerivAt (fun t : ℝ => q * Real.exp (t * (-1 / q + ε / 2)))
          (q * (Real.exp (0 * (-1 / q + ε / 2)) * (1 * (-1 / q + ε / 2)))) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (-1 / q + ε / 2)).exp.const_mul q
      have hsub := h1.sub h2
      have hder : Real.exp (-0) * (-1) - q * (Real.exp (0 * (-1 / q + ε / 2)) * (1 * (-1 / q + ε / 2))) =
          -q * (ε / 2) := by
        rw [neg_zero, zero_mul, Real.exp_zero, one_mul, one_mul]
        field_simp
        ring
      rwa [hder] at hsub
    have hneg : -q * (ε / 2) < 0 := by nlinarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ψ t < 0 := by
      have hslope := hd.tendsto_slope_zero_right
      filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht0
      simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
      have hpos : 0 < t := ht0
      have hmul := mul_lt_mul_of_pos_left ht hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_zero] at hmul
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htp, htl⟩ := (hpos_ev.and hev).exists
    exact ⟨t, htp, by dsimp [ψ] at htl; linarith⟩
  obtain ⟨t₁, ht₁, hbd₁⟩ := hex_pos
  obtain ⟨t₂, ht₂, hbd₂⟩ := hex_neg
  let ρ₁ := Real.exp (-t₁ * ε / 2)
  let ρ₂ := Real.exp (-t₂ * ε / 2)
  let ρ := max ρ₁ ρ₂
  refine ⟨ρ, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), ?_, ?_⟩
  · exact max_lt (Real.exp_lt_one_iff.mpr (by nlinarith)) (Real.exp_lt_one_iff.mpr (by nlinarith))
  intro n T hfit hdisj
  have hTn : T.card ≤ n := by
    have := Finset.card_le_univ T
    simpa only [Fintype.card_fin] using this
  have hkn : k * T.card ≤ n := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · let block (r : Fin n) : Finset (Fin n) :=
        Finset.univ.filter fun i => r.val ≤ i.val ∧ i.val < r.val + k
      have hpw : (T : Set (Fin n)).PairwiseDisjoint block := by
        intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint (block r₁) (block r₂)
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        have a := (Finset.mem_filter.mp hi₁).2
        have b := (Finset.mem_filter.mp hi₂).2
        rcases hdisj r₁ hr₁ r₂ hr₂ hne with h | h <;> omega
      have hcb (r : Fin n) (hr : r ∈ T) : (block r).card = k := by
        have hf := hfit r hr
        have h1 := Finset.card_le_card_of_injOn (fun i : Fin n => i.val - r.val)
          (s := block r) (t := Finset.range k)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by dsimp only; omega))
          (fun i₁ hi₁ i₂ hi₂ he => by
            have a := (Finset.mem_filter.mp hi₁).2; have b := (Finset.mem_filter.mp hi₂).2
            dsimp only at he
            exact Fin.ext (by omega))
        have h2 := Finset.card_le_card_of_injOn (fun j : ℕ => if hj : j < k then (⟨r.val + j, by omega⟩ : Fin n) else r)
          (s := Finset.range k) (t := block r)
          (fun j hj => by
            have hjk : j < k := Finset.mem_range.mp hj
            simp only [hjk, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ he => by
            have h1' : j₁ < k := Finset.mem_range.mp hj₁
            have h2' : j₂ < k := Finset.mem_range.mp hj₂
            simp only [h1', h2', ↓reduceDIte] at he
            have := congrArg Fin.val he; dsimp only at this; omega)
        simp only [Finset.card_range] at h1 h2; omega
      have hu : (T.biUnion block).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (T.biUnion block)
      rw [Finset.card_biUnion hpw] at hu
      have hsum : ∑ r ∈ T, (block r).card = k * T.card := by
        rw [Finset.sum_congr rfl hcb]; simp [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
  have h10split : (10 : ℝ) ^ (n - k * T.card) * q ^ T.card = (10 : ℝ) ^ n := by
    dsimp [q]
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hkn]
  have hup : ((Finset.univ.filter fun g : Fin n → Fin 10 =>
      (T.card : ℝ) / q + ε * (n : ℝ) ≤ (blockHit u T hfit g : ℝ)).card : ℝ) ≤
      (10 : ℝ) ^ n * ρ₁ ^ n := by
    let U := Finset.univ.filter fun g : Fin n → Fin 10 =>
      (T.card : ℝ) / q + ε * (n : ℝ) ≤ (blockHit u T hfit g : ℝ)
    have hmarkov : (U.card : ℝ) * Real.exp (t₁ * ((T.card : ℝ) / q + ε * (n : ℝ))) ≤
        ∑ g : Fin n → Fin 10, Real.exp (t₁ * (blockHit u T hfit g : ℝ)) := by
      calc
        (U.card : ℝ) * Real.exp (t₁ * ((T.card : ℝ) / q + ε * (n : ℝ)))
            = ∑ _g ∈ U, Real.exp (t₁ * ((T.card : ℝ) / q + ε * (n : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ U, Real.exp (t₁ * (blockHit u T hfit g : ℝ)) :=
              Finset.sum_le_sum fun g hg =>
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hg).2 ht₁.le)
        _ ≤ ∑ g : Fin n → Fin 10, Real.exp (t₁ * (blockHit u T hfit g : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)
    rw [blockHit_mgf u T hfit hdisj t₁] at hmarkov
    have hpow : (q - 1 + Real.exp t₁) ^ T.card ≤
        q ^ T.card * Real.exp (t₁ * (1 / q + ε / 2)) ^ T.card := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [Real.exp_pos t₁]) hbd₁ T.card
    have hmgf_le : (10 : ℝ) ^ (n - k * T.card) * (q - 1 + Real.exp t₁) ^ T.card ≤
        (10 : ℝ) ^ n * Real.exp ((T.card : ℝ) * (t₁ * (1 / q + ε / 2))) := by
      calc
        _ ≤ (10 : ℝ) ^ (n - k * T.card) * (q ^ T.card * Real.exp (t₁ * (1 / q + ε / 2)) ^ T.card) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((10 : ℝ) ^ (n - k * T.card) * q ^ T.card) * Real.exp ((T.card : ℝ) * (t₁ * (1 / q + ε / 2))) := by
          rw [← Real.exp_nat_mul]; ring
        _ = _ := by rw [h10split]
    have hcomp : Real.exp ((T.card : ℝ) * (t₁ * (1 / q + ε / 2))) ≤
        Real.exp (t₁ * ((T.card : ℝ) / q + ε * (n : ℝ))) * ρ₁ ^ n := by
      rw [show ρ₁ ^ n = Real.exp ((n : ℝ) * (-t₁ * ε / 2)) by rw [← Real.exp_nat_mul],
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hTnR : (T.card : ℝ) ≤ n := by exact_mod_cast hTn
      have : (T.card : ℝ) * (t₁ * (ε / 2)) ≤ (n : ℝ) * (t₁ * (ε / 2)) :=
        mul_le_mul_of_nonneg_right hTnR (by positivity)
      ring_nf at this ⊢
      linarith
    have htot := hmarkov.trans (hmgf_le.trans (mul_le_mul_of_nonneg_left hcomp (by positivity)))
    exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos (t₁ * ((T.card : ℝ) / q + ε * (n : ℝ))))
  have hlo : ((Finset.univ.filter fun g : Fin n → Fin 10 =>
      (blockHit u T hfit g : ℝ) ≤ (T.card : ℝ) / q - ε * (n : ℝ)).card : ℝ) ≤
      (10 : ℝ) ^ n * ρ₂ ^ n := by
    let L := Finset.univ.filter fun g : Fin n → Fin 10 =>
      (blockHit u T hfit g : ℝ) ≤ (T.card : ℝ) / q - ε * (n : ℝ)
    have hmarkov : (L.card : ℝ) * Real.exp (-t₂ * ((T.card : ℝ) / q - ε * (n : ℝ))) ≤
        ∑ g : Fin n → Fin 10, Real.exp (-t₂ * (blockHit u T hfit g : ℝ)) := by
      calc
        (L.card : ℝ) * Real.exp (-t₂ * ((T.card : ℝ) / q - ε * (n : ℝ)))
            = ∑ _g ∈ L, Real.exp (-t₂ * ((T.card : ℝ) / q - ε * (n : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ L, Real.exp (-t₂ * (blockHit u T hfit g : ℝ)) :=
              Finset.sum_le_sum fun g hg =>
                Real.exp_le_exp.mpr (by have := (Finset.mem_filter.mp hg).2; nlinarith)
        _ ≤ ∑ g : Fin n → Fin 10, Real.exp (-t₂ * (blockHit u T hfit g : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)
    rw [blockHit_mgf u T hfit hdisj (-t₂)] at hmarkov
    have hpow : (q - 1 + Real.exp (-t₂)) ^ T.card ≤
        q ^ T.card * Real.exp (t₂ * (-1 / q + ε / 2)) ^ T.card := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [Real.exp_pos (-t₂)]) hbd₂ T.card
    have hmgf_le : (10 : ℝ) ^ (n - k * T.card) * (q - 1 + Real.exp (-t₂)) ^ T.card ≤
        (10 : ℝ) ^ n * Real.exp ((T.card : ℝ) * (t₂ * (-1 / q + ε / 2))) := by
      calc
        _ ≤ (10 : ℝ) ^ (n - k * T.card) * (q ^ T.card * Real.exp (t₂ * (-1 / q + ε / 2)) ^ T.card) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((10 : ℝ) ^ (n - k * T.card) * q ^ T.card) * Real.exp ((T.card : ℝ) * (t₂ * (-1 / q + ε / 2))) := by
          rw [← Real.exp_nat_mul]; ring
        _ = _ := by rw [h10split]
    have hcomp : Real.exp ((T.card : ℝ) * (t₂ * (-1 / q + ε / 2))) ≤
        Real.exp (-t₂ * ((T.card : ℝ) / q - ε * (n : ℝ))) * ρ₂ ^ n := by
      rw [show ρ₂ ^ n = Real.exp ((n : ℝ) * (-t₂ * ε / 2)) by rw [← Real.exp_nat_mul],
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hTnR : (T.card : ℝ) ≤ n := by exact_mod_cast hTn
      have : (T.card : ℝ) * (t₂ * (ε / 2)) ≤ (n : ℝ) * (t₂ * (ε / 2)) :=
        mul_le_mul_of_nonneg_right hTnR (by positivity)
      ring_nf at this ⊢
      linarith
    have htot := hmarkov.trans (hmgf_le.trans (mul_le_mul_of_nonneg_left hcomp (by positivity)))
    exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos (-t₂ * ((T.card : ℝ) / q - ε * (n : ℝ))))
  let U := Finset.univ.filter fun g : Fin n → Fin 10 =>
    (T.card : ℝ) / q + ε * (n : ℝ) ≤ (blockHit u T hfit g : ℝ)
  let L := Finset.univ.filter fun g : Fin n → Fin 10 =>
    (blockHit u T hfit g : ℝ) ≤ (T.card : ℝ) / q - ε * (n : ℝ)
  have hsub : (Finset.univ.filter fun g : Fin n → Fin 10 =>
      ε * (n : ℝ) ≤ |(blockHit u T hfit g : ℝ) - (T.card : ℝ) / q|) ⊆ U ∪ L := by
    intro g hg
    have hab := (Finset.mem_filter.mp hg).2
    rcases le_abs.mp hab with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hcard : ((Finset.univ.filter fun g : Fin n → Fin 10 =>
      ε * (n : ℝ) ≤ |(blockHit u T hfit g : ℝ) - (T.card : ℝ) / q|).card : ℝ) ≤
      (U.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le U L)
  have hp1 : ρ₁ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) n
  have hp2 : ρ₂ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 10 by norm_num) n]

/-- Single-digit count in the first `M` digits of the A303462 digit stream. -/
def digitCount (d : Fin 10) (M : ℕ) : ℕ :=
  ((Finset.range M).filter fun i => D i = d.val).card

/-- Single-digit count at odd indices `< M`. -/
def oddDigitCount (d : Fin 10) (M : ℕ) : ℕ :=
  ((Finset.range (M / 2)).filter fun t => D (2 * t + 1) = d.val).card

theorem digitCount_split (d : Fin 10) (M : ℕ) :
    digitCount d M = oddDigitCount d M + digitCount d ((M + 1) / 2) := by
  let E := (Finset.range M).filter fun i => D i = d.val ∧ i % 2 = 0
  let O := (Finset.range M).filter fun i => D i = d.val ∧ i % 2 = 1
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have a := (Finset.mem_filter.mp hi₁).2.2
    have b := (Finset.mem_filter.mp hi₂).2.2
    omega
  have hunion : ((Finset.range M).filter fun i => D i = d.val) = E ∪ O := by
    ext i
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hr, hd⟩
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · exact Or.inl ⟨hr, hd, h0⟩
      · exact Or.inr ⟨hr, hd, h1⟩
    · rintro (⟨hr, hd, _⟩ | ⟨hr, hd, _⟩) <;> exact ⟨hr, hd⟩
  have hE : E.card = digitCount d ((M + 1) / 2) := by
    apply Finset.card_bij (fun i _ => i / 2)
    · intro i hi
      obtain ⟨hr, hd, he⟩ := Finset.mem_filter.mp hi
      have hM := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [← copied (i / 2), show 2 * (i / 2) = i by omega, hd]
    · intro i₁ hi₁ i₂ hi₂ he
      have a := (Finset.mem_filter.mp hi₁).2.2
      have b := (Finset.mem_filter.mp hi₂).2.2
      omega
    · intro t ht
      obtain ⟨hr, hd⟩ := Finset.mem_filter.mp ht
      have hM := Finset.mem_range.mp hr
      refine ⟨2 * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, by omega⟩, by omega⟩
      rw [copied t, hd]
  have hO : O.card = oddDigitCount d M := by
    apply Finset.card_bij (fun i _ => i / 2)
    · intro i hi
      obtain ⟨hr, hd, ho⟩ := Finset.mem_filter.mp hi
      have hM := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [show 2 * (i / 2) + 1 = i by omega]
    · intro i₁ hi₁ i₂ hi₂ he
      have a := (Finset.mem_filter.mp hi₁).2.2
      have b := (Finset.mem_filter.mp hi₂).2.2
      omega
    · intro t ht
      obtain ⟨hr, hd⟩ := Finset.mem_filter.mp ht
      have hM := Finset.mem_range.mp hr
      exact ⟨2 * t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd, by omega⟩, by omega⟩
  unfold digitCount
  rw [hunion, Finset.card_union_of_disjoint hdisj, hE, hO, add_comm]
  rfl

/-- Count of occurrences of digit `d` in `g : Fin n → Fin 10`. -/
def freeDigitHit {n : ℕ} (d : Fin 10) (g : Fin n → Fin 10) : ℕ :=
  (Finset.univ.filter fun j : Fin n => g j = d).card

theorem freeDigitHit_eq_blockHit {n : ℕ} (d : Fin 10) (g : Fin n → Fin 10) :
    freeDigitHit d g = blockHit (fun _ : Fin 1 => d) Finset.univ
      (fun r _ => Nat.succ_le_of_lt r.isLt) g := by
  unfold freeDigitHit blockHit
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j; fin_cases j; exact ⟨r.isLt, by simpa using h⟩
  · intro h; obtain ⟨_, he⟩ := h ⟨0, by decide⟩; simpa using he

/-- Helper: `10^a ≤ 2^(4*a)`. -/
private theorem ten_pow_le_two_pow_four (a : ℕ) : 10 ^ a ≤ 2 ^ (4 * a) := by
  rw [show 2 ^ (4 * a) = (2 ^ 4) ^ a by rw [← pow_mul], show (2 : ℕ) ^ 4 = 16 by decide]
  exact Nat.pow_le_pow_left (by decide) a

/-- Helper: asymptotic odd-digit density `1/10` at all sufficiently large cutoffs `M`. -/
theorem oddDigitCount_close (d : Fin 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M ≥ M₀,
      |(oddDigitCount d M : ℝ) - ((M / 2 : ℕ) : ℝ) / 10| ≤ ε * ((M / 2 : ℕ) : ℝ) := by
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨ρ, ρpos, ρlt, hmarkov⟩ := exp_markov_disjoint (k := 1) (fun _ => d) hε4
  have hbad_small : ∀ᶠ s : ℕ in atTop,
      (440 : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) < ε / 8 := by
    have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ρ ^ n) atTop (nhds 0) := by
      have hinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨ρpos, ρlt⟩
      simpa only [inv_pow, inv_inv, div_eq_mul_inv] using
        tendsto_pow_const_div_const_pow_of_one_lt 3 hinv
    have hsqrt : Tendsto (fun s : ℕ => Nat.sqrt s + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨K * K, fun s hs => by have := Nat.le_sqrt.mpr hs; omega⟩
    have hev := (hdec.comp hsqrt).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (8 * 440 * 4)))
    filter_upwards [hev, eventually_ge_atTop 16] with s hs hs16
    have hs_le : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
      exact_mod_cast (show s ≤ (Nat.sqrt s + 1) ^ 2 by nlinarith)
    have h2s : 2 * (s : ℝ) + 9 ≤ 4 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ s := by exact_mod_cast hs16
      linarith
    have h1 := mul_le_mul_of_nonneg_right h2s (by positivity : 0 ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1))
    have h2 : ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 3 * ρ ^ (Nat.sqrt s + 1) < ε / (8 * 440 * 4) := hs
    nlinarith
  have hinv_sqrt : ∀ᶠ s : ℕ in atTop,
      (1 : ℝ) / ((Nat.sqrt s + 2 : ℕ) : ℝ) < ε / 16 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (16 / ε)
    refine eventually_atTop.mpr ⟨K * K, fun s hs => ?_⟩
    have hsq : K ≤ Nat.sqrt s := Nat.le_sqrt.mpr hs
    have hgt : 16 / ε < ((Nat.sqrt s + 2 : ℕ) : ℝ) := by
      have : (K : ℝ) ≤ Nat.sqrt s := by exact_mod_cast hsq
      push_cast; linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (div_lt_iff₀ hε).mp hgt |> fun h => by linarith
  have hshort_ev : ∀ᶠ s : ℕ in atTop,
      (((2 * (Nat.sqrt s + 2) + 2) * 10 ^ (2 * (Nat.sqrt s + 2) + 2) : ℕ) : ℝ) <
        (ε / 32) * (2 : ℝ) ^ s := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun s : ℕ => s / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨2 * K, fun s hs => by omega⟩
    have hev := (hdec.comp h2).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 256))
    have hdom : ∀ᶠ s : ℕ in atTop, 8 * (2 * (Nat.sqrt s + 2) + 2) ≤ s := by
      filter_upwards [eventually_ge_atTop (10000 : ℕ)] with s hs
      have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      have hge : 100 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
      nlinarith
    filter_upwards [hev, hdom, eventually_ge_atTop 100] with s hs_ev hs_dom hs100
    have h10 : 10 ^ (2 * (Nat.sqrt s + 2) + 2) ≤ 2 ^ (s / 2) :=
      (ten_pow_le_two_pow_four _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2sp : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ s := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hlin : ((2 * (Nat.sqrt s + 2) + 2 : ℕ) : ℝ) ≤ 8 * ((s / 2 : ℕ) : ℝ) := by
      have : 2 * (Nat.sqrt s + 2) + 2 ≤ 8 * (s / 2) := by omega
      exact_mod_cast this
    have hd : ((s / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s / 2) < ε / 256 := by
      simpa [pow_one] using hs_ev
    rw [div_lt_iff₀ (by positivity)] at hd
    have h10r : (10 ^ (2 * (Nat.sqrt s + 2) + 2) : ℝ) ≤ (2 : ℝ) ^ (s / 2) := by exact_mod_cast h10
    push_cast
    calc
      (2 * ((Nat.sqrt s : ℝ) + 2) + 2) * (10 : ℝ) ^ (2 * (Nat.sqrt s + 2) + 2)
          ≤ (8 * ((s / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (s / 2) :=
            mul_le_mul (by push_cast at hlin; linarith) h10r (by positivity) (by positivity)
      _ = 8 * (((s / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (s / 2)) := by ring
      _ < 8 * (((ε / 256) * (2 : ℝ) ^ (s / 2)) * (2 : ℝ) ^ (s / 2)) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (s / 2) := by positivity
            exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd hpos) (by norm_num)
      _ = (ε / 32) * ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2)) := by ring
      _ ≤ (ε / 32) * (2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left h2sp (by positivity)
  have hN_ev : ∀ᶠ s : ℕ in atTop,
      ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ) < (ε / 64) * (2 : ℝ) ^ s ∧
      ((Nat.sqrt s + 4 : ℕ) : ℝ) / ((s / 8 : ℕ) : ℝ) < ε / 64 := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun s : ℕ => s / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨2 * K, fun s hs => by omega⟩
    have hev1 := (hdec.comp h2).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 256))
    obtain ⟨K, hK⟩ := exists_nat_gt (2560 / ε)
    filter_upwards [hev1, eventually_ge_atTop (max (K * K) 100)] with s hs1 hsK
    have hs100 : 100 ≤ s := le_trans (le_max_right _ _) hsK
    have hsqK : K ≤ Nat.sqrt s := Nat.le_sqrt.mpr (le_trans (le_max_left _ _) hsK)
    constructor
    · have h10 : 10 ^ (s / 8) ≤ 2 ^ (s / 2) :=
        (ten_pow_le_two_pow_four (s / 8)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h2sp : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ s := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hlin : ((Nat.sqrt s + 4 : ℕ) : ℝ) ≤ 4 * ((s / 2 : ℕ) : ℝ) := by
        have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
        have hge : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        have hmul : 10 * Nat.sqrt s ≤ s := (Nat.mul_le_mul_right _ hge).trans hsq
        have : Nat.sqrt s + 4 ≤ 4 * (s / 2) := by omega
        exact_mod_cast this
      have hd : ((s / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s / 2) < ε / 256 := by simpa [pow_one] using hs1
      rw [div_lt_iff₀ (by positivity)] at hd
      have h10r : (10 ^ (s / 8) : ℝ) ≤ (2 : ℝ) ^ (s / 2) := by exact_mod_cast h10
      calc
        ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ)
            ≤ (4 * ((s / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (s / 2) :=
              mul_le_mul hlin h10r (by positivity) (by positivity)
        _ = 4 * (((s / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (s / 2)) := by ring
        _ < 4 * (((ε / 256) * (2 : ℝ) ^ (s / 2)) * (2 : ℝ) ^ (s / 2)) := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ (s / 2) := by positivity
              exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd hpos) (by norm_num)
        _ = (ε / 64) * ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2)) := by ring
        _ ≤ (ε / 64) * (2 : ℝ) ^ s :=
              mul_le_mul_of_nonneg_left h2sp (by positivity)
    · have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      have hs8 : (Nat.sqrt s * Nat.sqrt s) / 16 ≤ s / 8 := by omega
      have hnum : ((Nat.sqrt s + 4 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt s : ℝ) := by
        have hge : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast (show Nat.sqrt s + 4 ≤ 2 * Nat.sqrt s by omega)
      have hden : (Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20 ≤ ((s / 8 : ℕ) : ℝ) := by
        have : Nat.sqrt s * Nat.sqrt s ≤ 20 * (s / 8) := by omega
        have : (Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) ≤ 20 * ((s / 8 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hsq_pos : (0 : ℝ) < Nat.sqrt s := by
        have : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast (show 0 < Nat.sqrt s by omega)
      have hgt : 2560 / ε < (Nat.sqrt s : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hsqK)
      have hfrac : 2 * (Nat.sqrt s : ℝ) / ((Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20) < ε / 64 := by
        have heq : 2 * (Nat.sqrt s : ℝ) / ((Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20) = 40 / (Nat.sqrt s : ℝ) := by
          field_simp; ring
        rw [heq]
        rw [div_lt_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 64)]
        have := (div_lt_iff₀ hε).mp hgt
        linarith
      refine lt_of_le_of_lt ?_ hfrac
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have htail_ev : ∀ᶠ s : ℕ in atTop,
      ((2 * s + 10 : ℕ) : ℝ) < (ε / 32) * (2 : ℝ) ^ s := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have hev := hdec.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 128))
    filter_upwards [hev, eventually_ge_atTop 10] with s hs hs10
    have hd : (s : ℝ) / (2 : ℝ) ^ s < ε / 128 := by simpa [pow_one] using hs
    rw [div_lt_iff₀ (by positivity)] at hd
    have : ((2 * s + 10 : ℕ) : ℝ) ≤ 4 * (s : ℝ) := by
      have : 2 * s + 10 ≤ 4 * s := by omega
      exact_mod_cast this
    linarith
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hbad_small.and (hinv_sqrt.and (hshort_ev.and (hN_ev.and (htail_ev.and (eventually_ge_atTop 100))))))
  refine ⟨2 ^ S₀, by
    have : 2 ^ 2 ≤ 2 ^ S₀ := by
      have := (hS₀ S₀ le_rfl).2.2.2.2.2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega, ?_⟩
  intro M hM
  have h2S_ge : 4 ≤ 2 ^ S₀ := le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by have := (hS₀ S₀ le_rfl).2.2.2.2.2; omega))
  let s := Nat.log 2 M
  have hS₀s : S₀ ≤ s := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hM
  have h2s_le : 2 ^ s ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) M
  obtain ⟨hbad_s, hinv_s, hshort_s, ⟨hN1_s, hN2_s⟩, htail_s, hs100⟩ := hS₀ s hS₀s
  let v := Nat.sqrt s + 2
  have vpos : 0 < v := by dsimp [v]; omega
  let N := Nat.findGreatest (fun k => cut k ≤ M) M
  have hcutN : cut N ≤ M :=
    Nat.findGreatest_spec (P := fun k => cut k ≤ M) (Nat.zero_le M) (by rw [cut0]; exact Nat.zero_le M)
  have hcutN1 : M < cut (N + 1) := by
    by_contra! h
    have e : N + 1 ≤ M := (longer_tape _).trans h
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest e h)
  have hw_le (p : ℕ) (hp : p ≤ N) : (W p).length ≤ 2 * s + 9 := by
    have ple : p ≤ 2 ^ (s + 1) := hp.trans ((longer_tape N).trans (hcutN.trans hM_lt.le))
    have := width_by_index ple
    omega
  have htail_len : M - cut N ≤ 2 * s + 9 := by
    have := add N
    have := hw_le N le_rfl
    omega
  -- Define bad free windows of length `v - 1`
  let Bad (_u : Fin v → ℕ) (g : Fin (v - 1) → Fin 10) : Prop :=
    (ε / 4) * ((v - 1 : ℕ) : ℝ) ≤ |(freeDigitHit d g : ℝ) - ((v - 1 : ℕ) : ℝ) / 10|
  let Mbad : ℕ := ⌊2 * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1)⌋₊
  have hMbad_le (u : Fin v → ℕ) : (Finset.univ.filter (fun g => Bad u g)).card ≤ Mbad := by
    have hm := hmarkov (v - 1) Finset.univ (fun r _ => Nat.succ_le_of_lt r.isLt)
      (fun r₁ _ r₂ _ hne => by
        have := Fin.val_ne_of_ne hne; omega)
    have hcard_eq : (Finset.univ.filter fun g : Fin (v - 1) → Fin 10 => Bad u g).card =
        (Finset.univ.filter fun g : Fin (v - 1) → Fin 10 =>
          (ε / 4) * ((v - 1 : ℕ) : ℝ) ≤
            |(blockHit (fun _ : Fin 1 => d) Finset.univ (fun r _ => Nat.succ_le_of_lt r.isLt) g : ℝ) -
              ((Finset.univ : Finset (Fin (v - 1))).card : ℝ) / (10 : ℝ) ^ 1|).card := by
      congr 1; ext g
      simp only [Bad, freeDigitHit_eq_blockHit, Finset.card_univ, Fintype.card_fin, pow_one]
    rw [hcard_eq]
    exact Nat.le_floor hm
  -- Collect good tiled windows `(p, m)` with `p < N`, `o = m * (2 * v)`.
  let winIdx : Finset (ℕ × ℕ) :=
    (Finset.range N).biUnion fun p =>
      (Finset.range (((W p).length - 2) / (2 * v))).image fun m => (p, m)
  let isGoodWin (x : ℕ × ℕ) : Prop :=
    ¬ Bad (forcedWindow x.1 (x.2 * (2 * v)) v) (freeDigits x.1 (x.2 * (2 * v)) v)
  let goodWins : Finset (ℕ × ℕ) := winIdx.filter isGoodWin
  let badWins : Finset (ℕ × ℕ) := winIdx.filter fun x => ¬ isGoodWin x
  -- Position of the `j`-th mutable free digit of window `(p, m)`.
  let slot (x : ℕ × ℕ) (j : Fin (v - 1)) : ℕ :=
    cut x.1 + x.2 * (2 * v) + 2 * (j.val + 1) + (1 - (cut x.1 + x.2 * (2 * v)) % 2)
  have hwin_room {x} (hx : x ∈ winIdx) :
      x.1 < N ∧ x.2 * (2 * v) + 2 * v + 2 ≤ (W x.1).length := by
    simp only [winIdx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨p, hp, m, hm, rfl⟩ := hx
    refine ⟨hp, ?_⟩
    have hmul : (m + 1) * (2 * v) ≤ (W p).length - 2 :=
      (Nat.mul_le_mul_right (2 * v) hm).trans (Nat.div_mul_le_self _ _)
    have hge : 2 ≤ (W p).length := by
      by_contra! hlt
      have : ((W p).length - 2) / (2 * v) = 0 := by
        rw [show (W p).length - 2 = 0 by omega, Nat.zero_div]
      omega
    rw [add_mul, one_mul] at hmul
    dsimp only
    omega
  have hslot_spec {x} (hx : x ∈ winIdx) (j : Fin (v - 1)) :
      slot x j % 2 = 1 ∧
      cut x.1 + x.2 * (2 * v) ≤ slot x j ∧
      slot x j < cut x.1 + x.2 * (2 * v) + 2 * v ∧
      slot x j < cut (x.1 + 1) ∧
      slot x j < M ∧
      D (slot x j) = (freeDigits x.1 (x.2 * (2 * v)) v j).val := by
    obtain ⟨hp, hr⟩ := hwin_room hx
    have hlo : cut x.1 + x.2 * (2 * v) ≤ slot x j := by dsimp [slot]; omega
    have hhi : slot x j < cut x.1 + x.2 * (2 * v) + 2 * v := by dsimp [slot]; omega
    have hc1 : slot x j < cut (x.1 + 1) := by rw [add]; omega
    have hM' : slot x j < M := hc1.trans_le ((mono.monotone hp).trans hcutN)
    have hmod : slot x j % 2 = 1 := by dsimp [slot]; omega
    have hd : D (slot x j) = (freeDigits x.1 (x.2 * (2 * v)) v j).val := by
      unfold freeDigits
      have hsub : slot x j = cut x.1 + (x.2 * (2 * v) + 2 * (j.val + 1) +
          (1 - (cut x.1 + x.2 * (2 * v)) % 2)) := by dsimp [slot]; omega
      rw [hsub, digit x.1 _ (by omega)]
    exact ⟨hmod, hlo, hhi, hc1, hM', hd⟩
  have hslot_inj : Set.InjOn (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2)
      ((winIdx ×ˢ Finset.univ : Finset ((ℕ × ℕ) × Fin (v - 1))) : Set _) := by
    rintro ⟨⟨p₁, m₁⟩, j₁⟩ h₁ ⟨⟨p₂, m₂⟩, j₂⟩ h₂ heq
    have hw₁ : (p₁, m₁) ∈ winIdx := (Finset.mem_product.mp h₁).1
    have hw₂ : (p₂, m₂) ∈ winIdx := (Finset.mem_product.mp h₂).1
    have s₁ := hslot_spec hw₁ j₁
    have s₂ := hslot_spec hw₂ j₂
    dsimp only at s₁ s₂ heq
    have hp_eq : p₁ = p₂ := by
      rcases lt_trichotomy p₁ p₂ with hlt | he | hlt
      · have := mono.monotone (show p₁ + 1 ≤ p₂ from hlt); omega
      · exact he
      · have := mono.monotone (show p₂ + 1 ≤ p₁ from hlt); omega
    subst hp_eq
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (m₁ + 1) * (2 * v) ≤ m₂ * (2 * v) := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at hmul
        omega
      · have hmul : (m₂ + 1) * (2 * v) ≤ m₁ * (2 * v) := Nat.mul_le_mul_right _ hgt
        rw [add_mul, one_mul] at hmul
        omega
    subst hm_eq
    have hj_eq : j₁ = j₂ := by
      apply Fin.ext; dsimp only [slot] at heq; omega
    subst hj_eq; rfl
  -- Map slots to odd-index positions `t < M / 2` via `slot / 2`.
  let tPos (x : ℕ × ℕ) (j : Fin (v - 1)) : ℕ := slot x j / 2
  let winSet (x : ℕ × ℕ) : Finset ℕ := Finset.univ.image (tPos x)
  have hwinSet_pw : (winIdx : Set (ℕ × ℕ)).PairwiseDisjoint winSet := by
    intro x₁ hx₁ x₂ hx₂ hne
    change Disjoint (winSet x₁) (winSet x₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp ht₁
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp ht₂
    have s₁ := hslot_spec hx₁ j₁
    have s₂ := hslot_spec hx₂ j₂
    have hm1 := s₁.1
    have hm2 := s₂.1
    have hs_eq : slot x₁ j₁ = slot x₂ j₂ := by dsimp only [tPos] at hj₁ hj₂; omega
    have hpair := hslot_inj
      (Finset.mem_product.mpr ⟨hx₁, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hx₂, Finset.mem_univ _⟩)
      (show (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x₁, j₁) =
        (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x₂, j₂) from hs_eq)
    exact hne (congrArg Prod.fst hpair)
  have hwinSet_card {x} (hx : x ∈ winIdx) : (winSet x).card = v - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro j₁ _ j₂ _ he
      have s₁ := hslot_spec hx j₁
      have s₂ := hslot_spec hx j₂
      have hm1 := s₁.1
      have hm2 := s₂.1
      have hs_eq : slot x j₁ = slot x j₂ := by dsimp only [tPos] at he; omega
      have hpair := hslot_inj
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
        (show (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x, j₁) =
          (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x, j₂) from hs_eq)
      exact congrArg Prod.snd hpair
  have hwinSet_hit {x} (hx : x ∈ winIdx) :
      ((winSet x).filter fun t => D (2 * t + 1) = d.val).card =
        freeDigitHit d (freeDigits x.1 (x.2 * (2 * v)) v) := by
    unfold freeDigitHit
    apply Finset.card_bij (fun t ht =>
      Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ht).1))
    · intro t ht
      have hmem := (Finset.mem_filter.mp ht).1
      have hd := (Finset.mem_filter.mp ht).2
      let j := Classical.choose (Finset.mem_image.mp hmem)
      have hj : tPos x j = t := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      have s := hslot_spec hx j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      have : 2 * t + 1 = slot x j := by dsimp [tPos] at hj; omega
      rw [← s.2.2.2.2.2, ← this, hd]
    · intro t₁ ht₁ t₂ ht₂ he
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ht₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ht₂).1)).2
      rw [← h1, ← h2, he]
    · intro j hj
      have hd := (Finset.mem_filter.mp hj).2
      have s := hslot_spec hx j
      have ht_mem : tPos x j ∈ (winSet x).filter fun t => D (2 * t + 1) = d.val := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [show 2 * tPos x j + 1 = slot x j by dsimp [tPos]; omega, s.2.2.2.2.2, hd]
      refine ⟨tPos x j, ht_mem, ?_⟩
      let j' := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ht_mem).1)
      have hspec : tPos x j' = tPos x j :=
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ht_mem).1)).2
      have s' := hslot_spec hx j'
      have hs_eq : slot x j' = slot x j := by
        have h1 := s.1; have h2 := s'.1
        dsimp only [tPos] at hspec; omega
      exact congrArg Prod.snd (hslot_inj
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ j'⟩)
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ j⟩)
        (show (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x, j') =
          (fun p : (ℕ × ℕ) × Fin (v - 1) => slot p.1 p.2) (x, j) from hs_eq))
  let covered : Finset ℕ := goodWins.biUnion winSet
  have hcov_sub : covered ⊆ Finset.range (M / 2) := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxt
    have s := hslot_spec (Finset.mem_filter.mp hx).1 j
    exact Finset.mem_range.mpr (by dsimp [tPos] at hj; omega)
  have hcov_card : covered.card = goodWins.card * (v - 1) := by
    rw [Finset.card_biUnion (hwinSet_pw.subset (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    rw [Finset.sum_congr rfl (fun x hx => hwinSet_card (Finset.mem_filter.mp hx).1)]
    rw [Finset.sum_const, smul_eq_mul]
  have hcov_err : |(((covered.filter fun t => D (2 * t + 1) = d.val).card : ℕ) : ℝ) -
      (covered.card : ℝ) / 10| ≤ (ε / 4) * ((M / 2 : ℕ) : ℝ) := by
    have hdisj_f : (goodWins : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun x => (winSet x).filter fun t => D (2 * t + 1) = d.val) :=
      (hwinSet_pw.subset (by intro x hx; exact (Finset.mem_filter.mp hx).1)).mono
        (fun _ => Finset.filter_subset _ _)
    have hsum_eq : (covered.filter fun t => D (2 * t + 1) = d.val).card =
        ∑ x ∈ goodWins, freeDigitHit d (freeDigits x.1 (x.2 * (2 * v)) v) := by
      have hbi : covered.filter (fun t => D (2 * t + 1) = d.val) =
          goodWins.biUnion (fun x => (winSet x).filter fun t => D (2 * t + 1) = d.val) := by
        ext t
        constructor
        · intro ht
          obtain ⟨hb, hd⟩ := Finset.mem_filter.mp ht
          obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp hb
          exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hxt, hd⟩⟩
        · intro ht
          obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
          obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hxt
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩, hd⟩
      rw [hbi, Finset.card_biUnion hdisj_f]
      exact Finset.sum_congr rfl (fun x hx => hwinSet_hit (Finset.mem_filter.mp hx).1)
    have hsum_r : ((covered.filter fun t => D (2 * t + 1) = d.val).card : ℝ) - (covered.card : ℝ) / 10 =
        ∑ x ∈ goodWins, ((freeDigitHit d (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) - ((v - 1 : ℕ) : ℝ) / 10) := by
      rw [hsum_eq, hcov_card]
      push_cast
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_r]
    calc
      |∑ x ∈ goodWins, ((freeDigitHit d (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) - ((v - 1 : ℕ) : ℝ) / 10)|
          ≤ ∑ x ∈ goodWins, |(freeDigitHit d (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) - ((v - 1 : ℕ) : ℝ) / 10| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ goodWins, (ε / 4) * ((v - 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            have hg : isGoodWin x := (Finset.mem_filter.mp hx).2
            dsimp [isGoodWin, Bad] at hg
            linarith [not_le.mp hg]
      _ = (ε / 4) * (covered.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcov_card]; push_cast; ring
      _ ≤ (ε / 4) * ((M / 2 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast (Finset.card_le_card hcov_sub).trans_eq (Finset.card_range _)
  -- Bound the number of uncovered odd positions `M / 2 - covered.card`.
  have hwin_total_le : winIdx.card * (v - 1) ≤ M / 2 := by
    have hbi := Finset.card_biUnion hwinSet_pw
    have hsub : winIdx.biUnion winSet ⊆ Finset.range (M / 2) := by
      intro t ht
      obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxt
      have s := hslot_spec hx j
      exact Finset.mem_range.mpr (by dsimp [tPos] at hj; omega)
    have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    rw [hbi, Finset.sum_congr rfl (fun x hx => hwinSet_card hx)] at h1
    simpa [Finset.sum_const, smul_eq_mul] using h1
  have hgap_all : M / 2 - winIdx.card * (v - 1) ≤
      (2 * s + 9) + (2 * v + 2) * 10 ^ (2 * v + 2) +
      M / (2 * v) + (v + 2) * N := by
    have hsum_len : ∑ p ∈ Finset.range N, (W p).length = cut N := by
      clear hM hcutN1 htail_len
      induction N with
      | zero => simp [cut0]
      | succ k ih => rw [Finset.sum_range_succ, ih, add]
    have hper_p (p : ℕ) : (W p).length ≤
        2 * (((W p).length - 2) / (2 * v)) * (v - 1) +
        (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
        2 * (((W p).length - 2) / (2 * v)) +
        2 * (v + 2) := by
      let q := ((W p).length - 2) / (2 * v)
      by_cases hsh : (W p).length < 2 * v + 2
      · rw [if_pos hsh]; omega
      · rw [if_neg hsh]
        have hlt : (W p).length - 2 < 2 * v * (q + 1) := Nat.lt_mul_div_succ _ (by omega)
        have : 2 * q * (v - 1) + 2 * q = 2 * v * q := by
          have : 1 ≤ v := vpos
          calc
            2 * q * (v - 1) + 2 * q = 2 * q * ((v - 1) + 1) := by ring
            _ = 2 * v * q := by rw [Nat.sub_add_cancel this]; ring
        rw [mul_add, mul_one] at hlt
        dsimp only [q] at hlt this ⊢
        omega
    have hsum_q : ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) ≤ M / (2 * v) := by
      have h1 : (∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v)) * (2 * v) ≤ M := by
        rw [Finset.sum_mul]
        calc
          ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) * (2 * v)
              ≤ ∑ p ∈ Finset.range N, (W p).length :=
                Finset.sum_le_sum (fun p _ => (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
          _ = cut N := hsum_len
          _ ≤ M := hcutN
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hwin_card : winIdx.card = ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) := by
      have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint
          (fun p => (Finset.range (((W p).length - 2) / (2 * v))).image fun m => (p, m)) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h₁ h₂
        obtain ⟨_, _, e₁⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, _, e₂⟩ := Finset.mem_image.mp h₂
        exact hne (congrArg Prod.fst (e₁.trans e₂.symm))
      rw [show winIdx = _ from rfl, Finset.card_biUnion hpw]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), Finset.card_range]
    have hshort_sum : ∑ p ∈ Finset.range N, (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) ≤
        (2 * v + 2) * 10 ^ (2 * v + 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (short_terms_card N (2 * v + 2))
    have hcut_le : cut N ≤ 2 * (winIdx.card * (v - 1)) +
        (2 * v + 2) * 10 ^ (2 * v + 2) + 2 * (M / (2 * v)) + 2 * ((v + 2) * N) := by
      calc
        cut N = ∑ p ∈ Finset.range N, (W p).length := hsum_len.symm
        _ ≤ ∑ p ∈ Finset.range N,
            (2 * (((W p).length - 2) / (2 * v)) * (v - 1) +
            (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
            2 * (((W p).length - 2) / (2 * v)) + 2 * (v + 2)) :=
              Finset.sum_le_sum (fun p _ => hper_p p)
        _ = 2 * (winIdx.card * (v - 1)) +
            ∑ p ∈ Finset.range N, (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
            2 * ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) + 2 * ((v + 2) * N) := by
              rw [hwin_card]
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
              rw [show ∑ p ∈ Finset.range N, 2 * (((W p).length - 2) / (2 * v)) * (v - 1) =
                  2 * ((∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v)) * (v - 1)) by
                    rw [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring]
              rw [← Finset.mul_sum]
              ring
        _ ≤ _ := by omega
    have : M ≤ cut N + (2 * s + 9) := by omega
    omega
  -- Bound bad windows using `free_fiber_bound`.
  have hbad_card : (badWins.card : ℝ) * ((v - 1 : ℕ) : ℝ) ≤
      (440 : ℝ) * (2 * (s : ℝ) + 9) * ((v - 1 : ℕ) : ℝ) * ρ ^ (v - 1) * (N : ℝ) := by
    let off := Finset.range (2 * s + 9)
    let piece (o : ℕ) := (Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)
    have hsub : badWins ⊆ (off.biUnion fun o => (piece o).image fun p => (p, o / (2 * v))) := by
      intro x hx
      have hxw := (Finset.mem_filter.mp hx).1
      have hnb : Bad (forcedWindow x.1 (x.2 * (2 * v)) v) (freeDigits x.1 (x.2 * (2 * v)) v) := by
        simpa [isGoodWin] using (Finset.mem_filter.mp hx).2
      obtain ⟨hp, hr⟩ := hwin_room hxw
      have hw := hw_le x.1 hp.le
      have ho : x.2 * (2 * v) < 2 * s + 9 := by omega
      exact Finset.mem_biUnion.mpr ⟨x.2 * (2 * v), Finset.mem_range.mpr ho,
        Finset.mem_image.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hr, hnb⟩,
          by simp [Nat.mul_div_cancel _ (show 0 < 2 * v by omega)]⟩⟩
    have hnat : badWins.card * 10 ^ (v - 1) ≤ (2 * s + 9) * (220 * N * Mbad) := by
      calc
        badWins.card * 10 ^ (v - 1)
            ≤ (off.biUnion fun o => (piece o).image fun p => (p, o / (2 * v))).card * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ o ∈ off, ((piece o).image fun p => (p, o / (2 * v))).card) * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ ≤ (∑ o ∈ off, (piece o).card) * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        _ = ∑ o ∈ off, (piece o).card * 10 ^ (v - 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ _o ∈ off, (220 * N * Mbad) :=
              Finset.sum_le_sum fun o _ => free_fiber_bound vpos Bad hMbad_le
        _ = (2 * s + 9) * (220 * N * Mbad) := by simp [off, Finset.sum_const, smul_eq_mul]
    have hreal : (badWins.card : ℝ) * (10 : ℝ) ^ (v - 1) ≤
        ((2 * s + 9 : ℕ) : ℝ) * (220 * (N : ℝ) * (Mbad : ℝ)) := by exact_mod_cast hnat
    have hMfloor : (Mbad : ℝ) ≤ 2 * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1) :=
      Nat.floor_le (by positivity)
    have hmul := hreal.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hMfloor (by positivity)) (by positivity))
    have hcancel : (badWins.card : ℝ) ≤
        (440 : ℝ) * (2 * (s : ℝ) + 9) * ρ ^ (v - 1) * (N : ℝ) := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (10 : ℝ) ^ (v - 1))
      push_cast at hmul
      linarith
    have := mul_le_mul_of_nonneg_right hcancel (by positivity : (0 : ℝ) ≤ ((v - 1 : ℕ) : ℝ))
    linarith
  -- Bound `N` relative to `M`.
  have hN_bound : (N : ℝ) ≤ (M : ℝ) / ((s / 8 : ℕ) : ℝ) + (10 ^ (s / 8) : ℝ) := by
    let Sh := (Finset.range N).filter fun p => (W p).length < s / 8
    have hsh_le : Sh.card ≤ 10 ^ (s / 8) := short_terms_card N (s / 8)
    have hbig : (N - Sh.card) * (s / 8) ≤ cut N := by
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range N) : Sh ⊆ Finset.range N)
      rw [Finset.card_range] at hsub
      change (Finset.range N \ Sh).card + Sh.card = N at hsub
      have hsum_len : ∑ p ∈ Finset.range N, (W p).length = cut N := by
        clear hM hcutN1 htail_len
        induction N with
        | zero => simp [cut0]
        | succ k ih => rw [Finset.sum_range_succ, ih, add]
      calc
        (N - Sh.card) * (s / 8) = ((Finset.range N) \ Sh).card * (s / 8) := by
          rw [show N - Sh.card = ((Finset.range N) \ Sh).card by omega]
        _ = ∑ _p ∈ (Finset.range N) \ Sh, (s / 8) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ (Finset.range N) \ Sh, (W p).length :=
              Finset.sum_le_sum fun p hp => by
                have h1 := (Finset.mem_sdiff.mp hp).1
                have h2 := (Finset.mem_sdiff.mp hp).2
                simp only [Sh, Finset.mem_filter, h1, true_and, not_lt] at h2
                exact h2
        _ ≤ ∑ p ∈ Finset.range N, (W p).length :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = cut N := hsum_len
    have hnat_r : ((N - Sh.card : ℕ) : ℝ) * ((s / 8 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hbig.trans hcutN
    have hs8_pos : (0 : ℝ) < ((s / 8 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s / 8 by omega)
    have hsub_r : (N : ℝ) - (Sh.card : ℝ) ≤ (M : ℝ) / ((s / 8 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hs8_pos]
      have hle : Sh.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
      rw [← Nat.cast_sub hle]
      exact hnat_r
    have hshr : (Sh.card : ℝ) ≤ (10 ^ (s / 8) : ℝ) := by exact_mod_cast hsh_le
    linarith only [hsub_r, hshr]
  -- Combine all uncovered counts.
  have hM_half : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by
    have : M ≤ 3 * (M / 2) := by omega
    exact_mod_cast this
  have h2s_M : (2 : ℝ) ^ s ≤ (M : ℝ) := by exact_mod_cast h2s_le
  have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (longer_tape N).trans hcutN
  have huncov : ((M / 2 - covered.card : ℕ) : ℝ) ≤ (3 * ε / 4) * ((M / 2 : ℕ) : ℝ) := by
    have hsplit : winIdx.card = goodWins.card + badWins.card := by
      exact (Finset.card_filter_add_card_filter_not isGoodWin).symm
    have hcov_le : covered.card ≤ M / 2 :=
      (Finset.card_le_card hcov_sub).trans_eq (Finset.card_range _)
    have hdiff : ((M / 2 - covered.card : ℕ) : ℝ) =
        ((M / 2 - winIdx.card * (v - 1) : ℕ) : ℝ) + (badWins.card : ℝ) * ((v - 1 : ℕ) : ℝ) := by
      have h1 : covered.card = goodWins.card * (v - 1) := hcov_card
      have h2 : winIdx.card * (v - 1) = covered.card + badWins.card * (v - 1) := by
        rw [hsplit, add_mul, h1]
      have h3 : winIdx.card * (v - 1) ≤ M / 2 := hwin_total_le
      have h4 : (M / 2 - covered.card) = (M / 2 - winIdx.card * (v - 1)) + badWins.card * (v - 1) := by omega
      exact_mod_cast h4
    rw [hdiff]
    have hgap_r : ((M / 2 - winIdx.card * (v - 1) : ℕ) : ℝ) ≤
        ((2 * s + 9 : ℕ) : ℝ) + ((2 * v + 2) * 10 ^ (2 * v + 2) : ℕ) +
        (M : ℝ) / ((2 * v : ℕ) : ℝ) + ((v + 2 : ℕ) : ℝ) * (N : ℝ) := by
      have h1 : ((M / 2 - winIdx.card * (v - 1) : ℕ) : ℝ) ≤
          (((2 * s + 9) + (2 * v + 2) * 10 ^ (2 * v + 2) + M / (2 * v) + (v + 2) * N : ℕ) : ℝ) := by
        exact_mod_cast hgap_all
      push_cast at h1 ⊢
      have hdiv : ((M / (2 * v) : ℕ) : ℝ) ≤ (M : ℝ) / ((2 * v : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at hdiv
      linarith only [h1, hdiv]
    have h1 : ((2 * s + 9 : ℕ) : ℝ) ≤ (ε / 32) * (M : ℝ) := by
      have hle : ((2 * s + 9 : ℕ) : ℝ) ≤ ((2 * s + 10 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s + 9 ≤ 2 * s + 10 by omega)
      have hmul : (ε / 32) * (2 : ℝ) ^ s ≤ (ε / 32) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left h2s_M (by positivity)
      linarith only [hle, htail_s, hmul]
    have h2 : (((2 * v + 2) * 10 ^ (2 * v + 2) : ℕ) : ℝ) ≤ (ε / 32) * (M : ℝ) := by
      have hmul : (ε / 32) * (2 : ℝ) ^ s ≤ (ε / 32) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left h2s_M (by positivity)
      exact hshort_s.le.trans hmul
    have h3 : (M : ℝ) / ((2 * v : ℕ) : ℝ) ≤ (ε / 32) * (M : ℝ) := by
      have heq : (M : ℝ) / ((2 * v : ℕ) : ℝ) = (1 / (v : ℝ)) * ((M : ℝ) / 2) := by
        push_cast; field_simp
      rw [heq]
      have hle : (1 / (v : ℝ)) * ((M : ℝ) / 2) ≤ (ε / 16) * ((M : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hinv_s.le (by positivity)
      linarith only [hle]
    have h4 : ((v + 2 : ℕ) : ℝ) * (N : ℝ) ≤ (ε / 32) * (M : ℝ) := by
      have hv4 : ((v + 2 : ℕ) : ℝ) = ((Nat.sqrt s + 4 : ℕ) : ℝ) := rfl
      rw [hv4]
      have hm := mul_le_mul_of_nonneg_left hN_bound (by positivity : (0 : ℝ) ≤ ((Nat.sqrt s + 4 : ℕ) : ℝ))
      rw [mul_add, ← mul_div_assoc] at hm
      have hpart1 : ((Nat.sqrt s + 4 : ℕ) : ℝ) * (M : ℝ) / ((s / 8 : ℕ) : ℝ) ≤ (ε / 64) * (M : ℝ) := by
        rw [show ((Nat.sqrt s + 4 : ℕ) : ℝ) * (M : ℝ) / ((s / 8 : ℕ) : ℝ) =
          (((Nat.sqrt s + 4 : ℕ) : ℝ) / ((s / 8 : ℕ) : ℝ)) * (M : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hN2_s.le (by positivity)
      have hpart2 : ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ) ≤ (ε / 64) * (M : ℝ) :=
        hN1_s.le.trans (mul_le_mul_of_nonneg_left h2s_M (by positivity))
      linarith only [hm, hpart1, hpart2]
    have h5 : (badWins.card : ℝ) * ((v - 1 : ℕ) : ℝ) ≤ (ε / 8) * ((M / 2 : ℕ) : ℝ) := by
      have hvp : v - 1 = Nat.sqrt s + 1 := rfl
      rw [hvp] at hbad_card ⊢
      have hstep : (440 : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) *
          ρ ^ (Nat.sqrt s + 1) * (N : ℝ) ≤ (ε / 8) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hbad_s.le (by positivity)
      have hN_half : (N : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by
        have hM_big : 6000 ≤ M := le_trans
          (le_trans (by decide : 6000 ≤ 2 ^ 100) (Nat.pow_le_pow_right (by decide) hs100)) h2s_le
        have : N ≤ M / 2 := by
          have : 3 * N ≤ cut N + 3000 := by
            let Sh3 := (Finset.range N).filter fun p => (W p).length < 3
            have hsh3 : Sh3.card ≤ 1000 := by simpa using short_terms_card N 3
            have hsum_len : ∑ p ∈ Finset.range N, (W p).length = cut N := by
              clear hM hcutN1 htail_len
              induction N with
              | zero => simp [cut0]
              | succ k ih => rw [Finset.sum_range_succ, ih, add]
            have hb : (N - Sh3.card) * 3 ≤ cut N := by
              have hsub := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range N) : Sh3 ⊆ Finset.range N)
              rw [Finset.card_range] at hsub
              change (Finset.range N \ Sh3).card + Sh3.card = N at hsub
              calc
                (N - Sh3.card) * 3 = ((Finset.range N) \ Sh3).card * 3 := by
                  rw [show N - Sh3.card = ((Finset.range N) \ Sh3).card by omega]
                _ = ∑ _p ∈ (Finset.range N) \ Sh3, 3 := by simp [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ p ∈ (Finset.range N) \ Sh3, (W p).length :=
                      Finset.sum_le_sum fun p hp => by
                        have h1 := (Finset.mem_sdiff.mp hp).1
                        have h2 := (Finset.mem_sdiff.mp hp).2
                        simp only [Sh3, Finset.mem_filter, h1, true_and, not_lt] at h2; exact h2
                _ ≤ ∑ p ∈ Finset.range N, (W p).length := Finset.sum_le_sum_of_subset Finset.sdiff_subset
                _ = cut N := hsum_len
            omega
          omega
        exact_mod_cast this
      have hstep2 : (ε / 8) * (N : ℝ) ≤ (ε / 8) * ((M / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hN_half (by positivity)
      linarith only [hbad_card, hstep, hstep2]
    have hsum4 : (4 : ℝ) * (ε / 32) * (M : ℝ) ≤ (3 * ε / 8) * ((M / 2 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hM_half (by positivity : (0 : ℝ) ≤ ε / 8)
      linarith only [hm]
    linarith only [hgap_r, h1, h2, h3, h4, h5, hsum4]
  -- Compare `oddDigitCount d M` with covered hits.
  have hhit_le : (covered.filter fun t => D (2 * t + 1) = d.val).card ≤ oddDigitCount d M :=
    Finset.card_le_card (Finset.filter_subset_filter _ hcov_sub)
  have hhit_ge : oddDigitCount d M ≤
      (covered.filter fun t => D (2 * t + 1) = d.val).card + (M / 2 - covered.card) := by
    have hsplit_all : ((Finset.range (M / 2)).filter fun t => D (2 * t + 1) = d.val) ⊆
        (covered.filter fun t => D (2 * t + 1) = d.val) ∪ ((Finset.range (M / 2)) \ covered) := by
      intro t ht
      obtain ⟨hr, hd⟩ := Finset.mem_filter.mp ht
      by_cases hc : t ∈ covered
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hc⟩)
    have h1 := (Finset.card_le_card hsplit_all).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_sdiff_add_card_eq_card hcov_sub
    rw [Finset.card_range] at h2
    unfold oddDigitCount
    omega
  have hhit_le_r : ((covered.filter fun t => D (2 * t + 1) = d.val).card : ℝ) ≤
      (oddDigitCount d M : ℝ) := by exact_mod_cast hhit_le
  have hhit_ge_r : (oddDigitCount d M : ℝ) ≤
      ((covered.filter fun t => D (2 * t + 1) = d.val).card : ℝ) +
      ((M / 2 - covered.card : ℕ) : ℝ) := by exact_mod_cast hhit_ge
  have hcov_le_r : (covered.card : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov_sub).trans_eq (Finset.card_range _)
  have hcov_diff_r : ((M / 2 : ℕ) : ℝ) - (covered.card : ℝ) = ((M / 2 - covered.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub ((Finset.card_le_card hcov_sub).trans_eq (Finset.card_range _))]
  have ⟨hlo_c, hhi_c⟩ := abs_le.mp hcov_err
  rw [abs_le]
  constructor <;> linarith

/-- Unconditional base-10 simple normality of the true greedy digit stream of OEIS A303462. -/
theorem simple_normality (d : Fin 10) :
    Tendsto (fun M : ℕ => (digitCount d M : ℝ) / (M : ℝ)) atTop (nhds (1 / 10)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀, hodd⟩ := oddDigitCount_close d (show 0 < ε / 2 by linarith)
  have hind : ∀ M : ℕ, |(digitCount d M : ℝ) - (M : ℝ) / 10| ≤ (ε / 2) * (M : ℝ) + (M₀ : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      by_cases hlt : M < M₀
      · have h0 : (digitCount d M : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range M)
        have hlt_r : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hlt.le
        rw [abs_le]
        constructor <;> nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ digitCount d M),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ M)]
      · have hge : M₀ ≤ M := by omega
        have hsp := digitCount_split d M
        have hsp_r : (digitCount d M : ℝ) =
            (oddDigitCount d M : ℝ) + (digitCount d ((M + 1) / 2) : ℝ) := by exact_mod_cast hsp
        have hM_sp : ((M / 2 : ℕ) : ℝ) + (((M + 1) / 2 : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast (show M / 2 + (M + 1) / 2 = M by omega)
        have h1 := hodd M hge
        have h2 := ih ((M + 1) / 2) (by omega)
        have htri := abs_add_le
          ((oddDigitCount d M : ℝ) - ((M / 2 : ℕ) : ℝ) / 10)
          ((digitCount d ((M + 1) / 2) : ℝ) - (((M + 1) / 2 : ℕ) : ℝ) / 10)
        have heq : (digitCount d M : ℝ) - (M : ℝ) / 10 =
            ((oddDigitCount d M : ℝ) - ((M / 2 : ℕ) : ℝ) / 10) +
            ((digitCount d ((M + 1) / 2) : ℝ) - (((M + 1) / 2 : ℕ) : ℝ) / 10) := by
          linarith
        rw [heq]
        have hsum_eps : ε / 2 * ((M / 2 : ℕ) : ℝ) + ε / 2 * (((M + 1) / 2 : ℕ) : ℝ) =
            ε / 2 * (M : ℝ) := by
          rw [← mul_add, hM_sp]
        linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (M₀ : ℝ) / ε)
  refine ⟨max K 1, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right K 1) hM))
  have hMK : 2 * (M₀ : ℝ) / ε < (M : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hM)
  have hM0_lt : (M₀ : ℝ) < (ε / 2) * (M : ℝ) := by
    have := (div_lt_iff₀ hε).mp hMK
    linarith
  rw [Real.dist_eq, show (digitCount d M : ℝ) / (M : ℝ) - 1 / 10 =
      ((digitCount d M : ℝ) - (M : ℝ) / 10) / (M : ℝ) by field_simp,
    abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]
  linarith [hind M]

end
end Suffix303
#print axioms Suffix303.exp_markov_disjoint
#print axioms Suffix303.oddDigitCount_close
#print axioms Suffix303.simple_normality
