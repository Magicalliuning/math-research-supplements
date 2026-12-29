import TVNormality
/-!
# Quantitative lower bound `|A(n)| ≫ 10^n / n` on OEIS A303462

Formalizes the second half of @Ho2ru's A303462 board note 2663323 using `tv_bound`
from `TVNormality.lean` and `Suffix303.lift` from `Lift.lean`:
* `attainedCount n`: number of distinct attained values `1 ≤ m < 10^n` of A303462.
* `dense_image_bound`: for every `n ≥ 11`,
  `9 * 10 ^ n ≤ 580000 * n * attainedCount n`
  (improving `Size.lean`'s `10^(2q) / (300 q^2)` by a full factor of `n`).
* `dense_image_all`: for every `n ≥ 1`, `10 ^ n ≤ 10 ^ 10 * n * attainedCount n`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Number of positive integers `< 10 ^ n` attained by OEIS A303462. -/
def attainedCount (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun m => 1 ≤ m ∧ ∃ i, 1 ≤ i ∧ a i = m).card

/-- The set of length-`k` projected-start words occurring at terms of length `> n`. -/
def longHeads (n k : ℕ) : Finset (Fin k → Fin 10) :=
  Finset.univ.filter fun u =>
    ∃ m : ℕ, n < (W m).length ∧ ∀ j : Fin k, D (headAt m + j.val) = (u j).val

/-! ## Charging `longHeads` to attained integers `< 10 ^ n` -/

theorem longHeads_le_attained {n : ℕ} (hn : 4 ≤ n) :
    let k := (n + 1) / 2
    9 * 10 ^ (k - 2) * (longHeads n k).card ≤ 20 * attainedCount n := by
  intro k
  let Aset := (Finset.range (10 ^ n)).filter fun m => 1 ≤ m ∧ ∃ i, 1 ≤ i ∧ a i = m
  -- For each `u ∈ longHeads n k`, pick `m` with `(W m).length > n` and parity `par ∈ {0, 1}`.
  have hex_m (u : Fin k → Fin 10) (hu : u ∈ longHeads n k) :
      ∃ m : ℕ, n < (W m).length ∧ ∀ j : Fin k, D (headAt m + j.val) = (u j).val :=
    (Finset.mem_filter.mp hu).2
  -- For each `u ∈ longHeads n k`, produce `≥ 9 * 10 ^ (k - 2)` distinct attained values `< 10 ^ n`
  -- matching `u` at either parity `par ∈ {0, 1}` (at width `r ∈ {n - 1, n}`).
  let chargeSet (u : Fin k → Fin 10) : Finset ℕ :=
    Aset.filter fun x =>
      ((word x).length = n - 1 ∨ (word x).length = n) ∧
      ∃ par : Fin 2, ∀ j : Fin k, par.val + 2 * j.val < (word x).length →
        (word x).getD (par.val + 2 * j.val) 0 = (u j).val
  have hcharge_ge (u : Fin k → Fin 10) (hu : u ∈ longHeads n k) :
      9 * 10 ^ (k - 2) ≤ (chargeSet u).card := by
    obtain ⟨m, hmlen, hmu⟩ := hex_m u hu
    let par := cut m % 2
    let r := if (par + n) % 2 = 1 then n else n - 1
    have hr_odd : (cut m + r) % 2 = 1 := by dsimp [r, par]; split <;> omega
    have hr_lt : r < (W m).length := by dsimp [r]; split <;> omega
    have hr_le : r ≤ n := by dsimp [r]; split <;> omega
    have hr_ge : n - 1 ≤ r := by dsimp [r]; split <;> omega
    have hf'_ge : k - 1 ≤ (r + par) / 2 := by
      dsimp [r, k, par]; split <;> omega
    have hpar_lt : par < 2 := Nat.mod_lt _ (by decide)
    have hf'_pos : 1 ≤ (r + par) / 2 := by omega
    let assign (d : Fin 9) (g : Fin (k - 2) → Fin 10) (j : ℕ) : ℕ :=
      if (cut m + j) % 2 = 0 then (W m).getD j 0
      else if j / 2 = 0 then d.val + 1
      else if h : j / 2 - 1 < k - 2 then (g ⟨j / 2 - 1, h⟩).val
      else 1
    have ex (z : Fin 9 × (Fin (k - 2) → Fin 10)) :
        ∃ x ∈ chargeSet u,
          (word x).getD (freePos par 0) 0 = z.1.val + 1 ∧
          ∀ q : Fin (k - 2), (word x).getD (freePos par (q.val + 1)) 0 = (z.2 q).val := by
      have hsup : Supports 0 (assign z.1 z.2) := by
        constructor
        · intro j; unfold assign
          split; · exact word_bound _ _
          split; · omega
          split; · exact Fin.isLt _
          · decide
        · intro _; dsimp only [assign]; split
          · exact lead (step m).1.1
          · omega
      obtain ⟨x, hxpos, lx, wx⟩ := large_word (assign z.1 z.2) hsup (r - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at lx wx
      have hfits : Fits (stream m) x := by
        apply compatible (lx.trans_lt hr_lt)
        · rw [lx]; intro j hj he; rw [wx j hj]; dsimp only [assign]; rw [if_pos he]
        · rw [lx]; intro he; omega
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp
        (earlier hxpos hfits (shorter (lx.trans_lt hr_lt)))
      have hm_eq : a (i + 1) = x := by
        have eq := terms_getD_eq_a (n := i + 1) (N := m) (by omega) (by rw [terms_length] at hi; omega)
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
        exact eq.symm
      have hx_lt : x < 10 ^ n := by
        have h1 : x < 10 ^ (word x).length := by
          simpa [word, List.length_reverse] using
            Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hpar_mod : par % 2 = par := Nat.mod_eq_of_lt hpar_lt
      refine ⟨x, ?_, ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hxpos, i + 1, by omega, hm_eq⟩,
           by dsimp [r] at lx; split at lx <;> [exact .inr lx; exact .inl lx],
           ⟨par, hpar_lt⟩, ?_⟩
        intro j hjl
        have hlt_r : par + 2 * j.val < r := by omega
        have hev : (cut m + (par + 2 * j.val)) % 2 = 0 := by dsimp [par]; omega
        rw [wx _ hlt_r]; dsimp only [assign]; rw [if_pos hev, ← digit m (par + 2 * j.val) (by omega)]
        have h2hd : 2 * (headAt m + j.val) = cut m + (par + 2 * j.val) := by
          unfold headAt; dsimp [par]; omega
        rw [← h2hd, copied]
        exact hmu j
      · have hp0_lt : freePos par 0 < r := freePos_lt (by rw [hpar_mod]; omega)
        have hp0_odd : (cut m + freePos par 0) % 2 ≠ 0 := by
          have hp_eq : cut m % 2 = par := rfl
          have := freePos_parity par 0; omega
        rw [wx _ hp0_lt]; dsimp only [assign]; rw [if_neg hp0_odd, if_pos (by unfold freePos; omega)]
      · intro q
        have hql : freePos par (q.val + 1) < r :=
          freePos_lt (by rw [hpar_mod]; have := q.isLt; omega)
        have hqo : (cut m + freePos par (q.val + 1)) % 2 ≠ 0 := by
          have hp_eq : cut m % 2 = par := rfl
          have := freePos_parity par (q.val + 1); omega
        have hd_ne : freePos par (q.val + 1) / 2 ≠ 0 := by unfold freePos; omega
        have hd : freePos par (q.val + 1) / 2 - 1 = q.val := by unfold freePos; omega
        rw [wx _ hql]; dsimp only [assign]; rw [if_neg hqo, if_neg hd_ne]
        simp only [hd, dif_pos q.isLt]
    let pick (z : Fin 9 × (Fin (k - 2) → Fin 10)) : ℕ := Classical.choose (ex z)
    have hspec (z) := Classical.choose_spec (ex z)
    have hcard : (Finset.univ : Finset (Fin 9 × (Fin (k - 2) → Fin 10))).card ≤
        (chargeSet u).card := by
      apply Finset.card_le_card_of_injOn pick
      · intro z _; exact (hspec z).1
      · intro z₁ _ z₂ _ heq
        have h1 := hspec z₁; have h2 := hspec z₂
        dsimp only [pick] at heq
        rw [heq] at h1
        apply Prod.ext
        · apply Fin.ext; have := h1.2.1.symm.trans h2.2.1; omega
        · funext q; apply Fin.ext; exact (h1.2.2 q).symm.trans (h2.2.2 q)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hcard
  -- Each `x ∈ Aset` belongs to `chargeSet u` for at most `20` prefixes `u ∈ longHeads n k`.
  have hper_x (x : ℕ) : ((longHeads n k).filter fun u => x ∈ chargeSet u).card ≤ 20 := by
    let F := (longHeads n k).filter fun u => x ∈ chargeSet u
    have hcard : F.card ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 10))).card := by
      apply Finset.card_le_card_of_injOn (fun u =>
        if hx : x ∈ chargeSet u then
          let par := Classical.choose (Finset.mem_filter.mp hx).2.2
          (par, u ⟨k - 1, by dsimp [k]; omega⟩)
        else (0, 0))
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        have hx1 : x ∈ chargeSet u₁ := (Finset.mem_filter.mp hu₁).2
        have hx2 : x ∈ chargeSet u₂ := (Finset.mem_filter.mp hu₂).2
        simp only [dif_pos hx1, dif_pos hx2] at heq
        have hpar_eq := (Prod.mk.inj heq).1
        have hlast_eq := (Prod.mk.inj heq).2
        let par := Classical.choose (Finset.mem_filter.mp hx1).2.2
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hx1).2.2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hx2).2.2
        have hlen := (Finset.mem_filter.mp hx1).2.1
        rw [← hpar_eq] at hs2
        funext j
        by_cases hj : par.val + 2 * j.val < (word x).length
        · exact Fin.ext ((hs1 j hj).symm.trans (hs2 j hj))
        · have hj_last : j.val = k - 1 := by
            have := j.isLt; have := par.isLt; dsimp [k] at *; omega
          have : j = ⟨k - 1, by dsimp [k]; omega⟩ := Fin.ext hj_last
          rw [this]; exact hlast_eq
    simpa [Finset.card_product] using hcard
  have hsum1 : 9 * 10 ^ (k - 2) * (longHeads n k).card ≤
      ∑ u ∈ longHeads n k, (chargeSet u).card := by
    rw [show 9 * 10 ^ (k - 2) * (longHeads n k).card =
      ∑ _u ∈ longHeads n k, 9 * 10 ^ (k - 2) by simp [mul_comm]]
    exact Finset.sum_le_sum hcharge_ge
  have hsum2 : ∑ u ∈ longHeads n k, (chargeSet u).card ≤ 20 * Aset.card := by
    calc
      ∑ u ∈ longHeads n k, (chargeSet u).card
        = ∑ u ∈ longHeads n k, ∑ x ∈ Aset, (if x ∈ chargeSet u then 1 else 0) :=
          Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      _ = ∑ x ∈ Aset, ((longHeads n k).filter fun u => x ∈ chargeSet u).card := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _x ∈ Aset, 20 := Finset.sum_le_sum fun x _ => hper_x x
      _ = 20 * Aset.card := by simp [mul_comm]
  exact hsum1.trans hsum2

/-! ## Lower bound on `|longHeads n k|` via `tv_bound` and iterated lifting -/

/-- Periodic ray `W_j(t) = w[2^(-j) * t mod p]` for odd `p = 4 * n + 1`. -/
def wRay {p : ℕ} (w : Fin p → Fin 10) (j t : ℕ) : ℕ :=
  if hp : 0 < p then
    let inv2 := (p + 1) / 2
    (w ⟨(inv2 ^ j * t) % p, Nat.mod_lt _ hp⟩).val
  else 0

private theorem wRay_lt {p : ℕ} (w : Fin p → Fin 10) (j t : ℕ) : wRay w j t < 10 := by
  unfold wRay
  by_cases hp : 0 < p
  · rw [dif_pos hp]; exact Fin.isLt _
  · rw [dif_neg hp]; decide

theorem wRay_double {p : ℕ} (hp : p % 2 = 1) (w : Fin p → Fin 10) (j t : ℕ) :
    wRay w (j + 1) (2 * t) = wRay w j t := by
  unfold wRay
  rw [dif_pos (by omega), dif_pos (by omega)]
  dsimp only
  congr 2; apply Fin.ext
  have h2 : 2 * ((p + 1) / 2) % p = 1 % p := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    rw [this, Nat.add_mod_left]
  calc
    ((p + 1) / 2) ^ (j + 1) * (2 * t) % p
      = (((p + 1) / 2) ^ j * t) * (2 * ((p + 1) / 2)) % p := by rw [pow_succ]; ring_nf
    _ = ((((p + 1) / 2) ^ j * t) % p * (2 * ((p + 1) / 2) % p)) % p := Nat.mul_mod _ _ _
    _ = ((((p + 1) / 2) ^ j * t) % p * (1 % p)) % p := by rw [h2]
    _ = ((p + 1) / 2) ^ j * t % p := by rw [← Nat.mul_mod, mul_one]

private theorem wRay_idx_inj {p : ℕ} (hp : p % 2 = 1) (j s : ℕ) :
    Set.InjOn (fun t : ℕ => ((p + 1) / 2) ^ j * (s + t) % p) (Finset.range p) := by
  have hcop : Nat.Coprime ((p + 1) / 2) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hd : Nat.gcd ((p + 1) / 2) p ∣ 1 := by
      have hd1 : Nat.gcd ((p + 1) / 2) p ∣ 2 * ((p + 1) / 2) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      rw [h2] at hd1
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hd1
    exact Nat.eq_one_of_dvd_one hd
  have hcopj : Nat.Coprime (((p + 1) / 2) ^ j) p := hcop.pow_left j
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 := Finset.mem_range.mp ht₁
  have h2 := Finset.mem_range.mp ht₂
  have hmod : ((p + 1) / 2) ^ j * (s + t₁) ≡ ((p + 1) / 2) ^ j * (s + t₂) [MOD p] := heq
  have hcancel : s + t₁ ≡ s + t₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcopj.symm hmod
  have htmod : t₁ % p = t₂ % p := Nat.ModEq.add_left_cancel' s hcancel
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at htmod
  exact htmod

theorem longHeads_lower_bound {n : ℕ} (hn : 11 ≤ n) :
    let k := (n + 1) / 2
    let p := 4 * n + 1
    10 ^ k ≤ 58 * p * (longHeads n k).card := by
  intro k p
  let J := 28
  let M := 2 ^ (2 ^ 26 * p)
  have hp_odd : p % 2 = 1 := by dsimp [p]; omega
  have hp_pos : 0 < p := by dsimp [p]; omega
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ 26 * p) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hsmall
  -- Step 1: By `tv_bound`, at least `(3/4) * 10^p` words `w : Fin p → Fin 10` occur in `D[0, M)`.
  have htv : tv M p ≤ 1 / 8 := by
    have hb := tv_bound hM_ge2 (by omega : 1 ≤ p)
    have hlogM : Real.logb 2 (M : ℝ) = (2 ^ 26 : ℝ) * (p : ℝ) := by
      dsimp [M]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        mul_one, Nat.cast_mul]
      norm_num
    rw [hlogM] at hb
    have hdiv : (p : ℝ) / ((2 ^ 26 : ℝ) * (p : ℝ)) = 1 / (2 ^ 13 : ℝ) ^ 2 := by
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      rw [mul_comm, div_mul_eq_div_div, div_self hp0]; norm_num
    rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by norm_num)] at hb
    norm_num at hb ⊢
    linarith
  let occW : Finset (Fin p → Fin 10) := Finset.univ.filter fun w =>
    ∃ x < M, ∀ t : Fin p, D (x + t.val) = (w t).val
  have hmiss_card : (occWᶜ).card * 4 ≤ 10 ^ p := by
    have hsum_miss : ∑ w ∈ occWᶜ, |empLaw M p w - unifLaw w| =
        ((occWᶜ).card : ℝ) / (10 : ℝ) ^ p := by
      have heq : ∀ w ∈ occWᶜ, |empLaw M p w - unifLaw w| = 1 / (10 : ℝ) ^ p := by
        intro w hw
        have hno : ¬∃ x < M, ∀ t : Fin p, D (x + t.val) = (w t).val := by
          simpa [occW] using hw
        have he0 : empLaw M p w = 0 := by
          unfold empLaw
          have hemp : (Finset.range M).filter (fun y => ∀ t : Fin p, D (y + t.val) = (w t).val) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem; intro y hy
            have hm := Finset.mem_filter.mp hy
            exact hno ⟨y, Finset.mem_range.mp hm.1, hm.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [he0, zero_sub, abs_neg]
        unfold unifLaw
        simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ p)]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]; ring
    have hle : ((occWᶜ).card : ℝ) / (10 : ℝ) ^ p ≤ 2 * tv M p := by
      rw [← hsum_miss]; unfold tv tvDist
      linarith [Finset.sum_le_univ_sum_of_nonneg (s := occWᶜ)
        (f := fun w : Fin p → Fin 10 => |empLaw M p w - unifLaw w|)
        (fun w => abs_nonneg _)]
    have hle' : ((occWᶜ).card : ℝ) * 4 ≤ (10 : ℝ) ^ p := by
      have hp10 : (0 : ℝ) < (10 : ℝ) ^ p := by positivity
      have h14 : ((occWᶜ).card : ℝ) / (10 : ℝ) ^ p ≤ 1 / 4 := hle.trans (by linarith)
      have := (div_le_iff₀ hp10).mp h14
      linarith
    exact_mod_cast hle'
  -- Step 2: Bad₁ = words with some length-k factor of `W_j` (`j ≤ J`) in `longHeads n k`.
  let bad1 : Finset (Fin p → Fin 10) := Finset.univ.filter fun w =>
    ∃ j < J + 1, ∃ s < p, (fun t : Fin k => ⟨wRay w j (s + t.val), wRay_lt w j _⟩) ∈ longHeads n k
  have hbad1_card : bad1.card * 2 < 10 ^ p := by
    have hcover : bad1 ⊆ ((Finset.range (J + 1)) ×ˢ (Finset.range p) ×ˢ (longHeads n k)).biUnion
        fun jsu => Finset.univ.filter fun w : Fin p → Fin 10 =>
          ∀ t : Fin k, wRay w jsu.1 (jsu.2.1 + t.val) = (jsu.2.2 t).val := by
      intro w hw
      obtain ⟨j, hj, s, hs, hu⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_biUnion.mpr ⟨(j, s, fun t => ⟨wRay w j (s + t.val), by
        unfold wRay; exact Fin.isLt _⟩),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs, hu⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
    have hfib_bd (jsu : ℕ × ℕ × (Fin k → Fin 10)) :
        (Finset.univ.filter fun w : Fin p → Fin 10 =>
          ∀ t : Fin k, wRay w jsu.1 (jsu.2.1 + t.val) = (jsu.2.2 t).val).card ≤ 10 ^ (p - k) := by
      let idxSet : Finset (Fin p) := (Finset.univ : Finset (Fin k)).image fun t =>
        ⟨((p + 1) / 2) ^ jsu.1 * (jsu.2.1 + t.val) % p, Nat.mod_lt _ hp_pos⟩
      have hidx_card : idxSet.card = k := by
        rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq => by
          have hv := congrArg Fin.val heq
          have hinj := wRay_idx_inj hp_odd jsu.1 jsu.2.1
          exact Fin.ext (hinj (Finset.mem_range.mpr (by have := t₁.isLt; dsimp [k, p] at *; omega))
            (Finset.mem_range.mpr (by have := t₂.isLt; dsimp [k, p] at *; omega)) hv))]
        simp
      let rem : Finset (Fin p) := Finset.univ \ idxSet
      have hrem_card : rem.card = p - k := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ idxSet)
        rw [Finset.card_univ, Fintype.card_fin, hidx_card] at this
        change rem.card + k = p at this; omega
      have hcard := Finset.card_le_card_of_injOn (fun (w : Fin p → Fin 10) (i : ↥rem) => w i.val)
        (s := Finset.univ.filter fun w : Fin p → Fin 10 =>
          ∀ t : Fin k, wRay w jsu.1 (jsu.2.1 + t.val) = (jsu.2.2 t).val)
        (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
        (fun w₁ h1 w₂ h2 heq => by
          have hf1 := (Finset.mem_filter.mp h1).2
          have hf2 := (Finset.mem_filter.mp h2).2
          funext i
          by_cases hi : i ∈ idxSet
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
            exact Fin.ext ((hf1 t).trans (hf2 t).symm)
          · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hrem_card] using hcard
    have hbd : bad1.card ≤ (J + 1) * p * (longHeads n k).card * 10 ^ (p - k) := by
      calc
        bad1.card ≤ _ := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        _ ≤ ∑ _jsu ∈ (Finset.range (J + 1)) ×ˢ (Finset.range p) ×ˢ (longHeads n k), 10 ^ (p - k) :=
            Finset.sum_le_sum fun jsu _ => hfib_bd jsu
        _ = (J + 1) * p * (longHeads n k).card * 10 ^ (p - k) := by
            simp [Finset.card_product, mul_assoc]
    have hkp : k ≤ p := by dsimp [k, p]; omega
    calc
      bad1.card * 2 ≤ (2 * (J + 1) * p * (longHeads n k).card) * 10 ^ (p - k) := by
        calc bad1.card * 2 ≤ (J + 1) * p * (longHeads n k).card * 10 ^ (p - k) * 2 :=
              Nat.mul_le_mul_right 2 hbd
          _ = (2 * (J + 1) * p * (longHeads n k).card) * 10 ^ (p - k) := by ring
      _ < 10 ^ k * 10 ^ (p - k) := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          simpa [J] using hsmall
      _ = 10 ^ p := by rw [← pow_add, Nat.add_sub_of_le hkp]
  -- Step 3: Bad₂ = words with some length-p factor of `W_j` covering `headAt m` for `(W m).length ≤ n`.
  let shortCov : Finset (Fin p → Fin 10) := Finset.univ.filter fun v =>
    ∃ m : ℕ, (W m).length ≤ n ∧ ∃ s < p, s ≤ headAt m ∧
      ∀ t : Fin p, D (headAt m - s + t.val) = (v t).val
  have hshort_card : shortCov.card ≤ p * 10 ^ n := by
    let dom := (Finset.range (10 ^ n)) ×ˢ (Finset.range p)
    have hcover : shortCov ⊆ dom.image fun xs =>
        if h : ∃ m : ℕ, a (m + 1) = xs.1 ∧ xs.2 ≤ headAt m then
          let m := Classical.choose h
          fun t : Fin p => ⟨D (headAt m - xs.2 + t.val), bounded _⟩
        else fun _ => 0 := by
      intro v hv
      obtain ⟨m, hmlen, s, hs, hsh, hvm⟩ := (Finset.mem_filter.mp hv).2
      have hlt : a (m + 1) < 10 ^ n := by
        have h1 : a (m + 1) < 10 ^ (W m).length := by
          simpa [W, word, List.length_reverse] using
            Nat.lt_base_pow_length_digits (b := 10) (m := a (m + 1)) (by decide)
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) hmlen)
      refine Finset.mem_image.mpr ⟨(a (m + 1), s),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr hs⟩, ?_⟩
      have hex : ∃ m' : ℕ, a (m' + 1) = a (m + 1) ∧ s ≤ headAt m' := ⟨m, rfl, hsh⟩
      rw [dif_pos hex]
      have hsame : Classical.choose hex = m :=
        same_word_index (by simp [W, (Classical.choose_spec hex).1])
      rw [hsame]; funext t; exact Fin.ext (hvm t)
    exact (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (by
      simp [dom, Finset.card_product, mul_comm]))
  let bad2 : Finset (Fin p → Fin 10) := Finset.univ.filter fun w =>
    ∃ j < J + 1, ∃ s < p, (fun t : Fin p => ⟨wRay w j (s + t.val), by
      unfold wRay; exact Fin.isLt _⟩) ∈ shortCov
  have hbad2_card : bad2.card * 4 < 10 ^ p := by
    have hcover : bad2 ⊆ ((Finset.range (J + 1)) ×ˢ (Finset.range p) ×ˢ shortCov).biUnion
        fun jsv => Finset.univ.filter fun w : Fin p → Fin 10 =>
          ∀ t : Fin p, wRay w jsv.1 (jsv.2.1 + t.val) = (jsv.2.2 t).val := by
      intro w hw
      obtain ⟨j, hj, s, hs, hv⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_biUnion.mpr ⟨(j, s, fun t => ⟨wRay w j (s + t.val), by
        unfold wRay; exact Fin.isLt _⟩),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs, hv⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
    have hfib_le1 (jsv : ℕ × ℕ × (Fin p → Fin 10)) :
        (Finset.univ.filter fun w : Fin p → Fin 10 =>
          ∀ t : Fin p, wRay w jsv.1 (jsv.2.1 + t.val) = (jsv.2.2 t).val).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro w₁ h1 w₂ h2
      have hf1 := (Finset.mem_filter.mp h1).2
      have hf2 := (Finset.mem_filter.mp h2).2
      let f (t : Fin p) : Fin p := ⟨((p + 1) / 2) ^ jsv.1 * (jsv.2.1 + t.val) % p, Nat.mod_lt _ hp_pos⟩
      have hfinj : Function.Injective f := fun t₁ t₂ heq =>
        Fin.ext (wRay_idx_inj hp_odd jsv.1 jsv.2.1
          (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) (congrArg Fin.val heq))
      have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
      funext i
      obtain ⟨t, rfl⟩ := hfsurj i
      exact Fin.ext ((hf1 t).trans (hf2 t).symm)
    have hbd : bad2.card ≤ (J + 1) * p ^ 2 * 10 ^ n := by
      calc
        bad2.card ≤ _ := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        _ ≤ ∑ _jsv ∈ (Finset.range (J + 1)) ×ˢ (Finset.range p) ×ˢ shortCov, 1 :=
            Finset.sum_le_sum fun jsv _ => hfib_le1 jsv
        _ = (J + 1) * p * shortCov.card := by simp [Finset.card_product, mul_assoc]
        _ ≤ (J + 1) * p * (p * 10 ^ n) := Nat.mul_le_mul_left _ hshort_card
        _ = (J + 1) * p ^ 2 * 10 ^ n := by ring
    have hconst : 4 * (J + 1) * p ^ 2 < 10 ^ (3 * n + 1) := by
      have hp_le : p ≤ 5 * n := by dsimp [p]; omega
      have h1 : 4 * (J + 1) * p ^ 2 ≤ 2900 * n ^ 2 := by
        dsimp [J]
        have hp2 : p ^ 2 ≤ (5 * n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        calc 4 * (28 + 1) * p ^ 2 = 116 * p ^ 2 := by ring
          _ ≤ 116 * (5 * n) ^ 2 := Nat.mul_le_mul_left 116 hp2
          _ = 2900 * n ^ 2 := by ring
      have h2_gen : ∀ m, 11 ≤ m → 2900 * m ^ 2 < 10 ^ (3 * m + 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hsq : (m + 1) ^ 2 ≤ 1000 * m ^ 2 := by
            have h2m : m + 1 ≤ 2 * m := by omega
            calc (m + 1) ^ 2 = (m + 1) * (m + 1) := sq _
              _ ≤ (2 * m) * (2 * m) := Nat.mul_le_mul h2m h2m
              _ = 4 * m ^ 2 := by ring
              _ ≤ 1000 * m ^ 2 := Nat.mul_le_mul_right _ (by decide)
          calc 2900 * (m + 1) ^ 2 ≤ 2900 * (1000 * m ^ 2) := Nat.mul_le_mul_left 2900 hsq
            _ = 1000 * (2900 * m ^ 2) := by ring
            _ < 1000 * 10 ^ (3 * m + 1) := mul_lt_mul_of_pos_left ih (by decide)
            _ = 10 ^ (3 * m + 1) * 10 ^ 3 := by ring
            _ = 10 ^ (3 * (m + 1) + 1) := by rw [← pow_add, show 3 * m + 1 + 3 = 3 * (m + 1) + 1 by omega]
      exact lt_of_le_of_lt h1 (h2_gen n hn)
    calc
      bad2.card * 4 ≤ ((J + 1) * p ^ 2 * 10 ^ n) * 4 := Nat.mul_le_mul_right 4 hbd
      _ = (4 * (J + 1) * p ^ 2) * 10 ^ n := by ring
      _ < 10 ^ (3 * n + 1) * 10 ^ n := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 10 ^ p := by rw [← pow_add]; congr 1; dsimp [p]; omega
  -- Step 4: Pick a surviving word `w ∈ occW \ (bad1 ∪ bad2)`.
  have hsurv : (occW \ (bad1 ∪ bad2)).Nonempty := by
    by_contra! hemp
    have hsub : Finset.univ ⊆ occWᶜ ∪ bad1 ∪ bad2 := by
      intro w _
      by_cases ho : w ∈ occW
      · have hmem : w ∈ bad1 ∪ bad2 := by
          by_contra hno
          have hm : w ∈ occW \ (bad1 ∪ bad2) := Finset.mem_sdiff.mpr ⟨ho, hno⟩
          rw [hemp] at hm; exact Finset.notMem_empty w hm
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [ho]))
    have htot : 10 ^ p ≤ occWᶜ.card + bad1.card + bad2.card := by
      have hc := Finset.card_le_card hsub
      have h1 := Finset.card_union_le (occWᶜ ∪ bad1) bad2
      have h2 := Finset.card_union_le occWᶜ bad1
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hc
      omega
    omega
  obtain ⟨w, hw⟩ := hsurv
  have hw_occ := (Finset.mem_sdiff.mp hw).1
  have hw_not := (Finset.mem_sdiff.mp hw).2
  have hw_b1 : w ∉ bad1 := fun h => hw_not (Finset.mem_union_left _ h)
  have hw_b2 : w ∉ bad2 := fun h => hw_not (Finset.mem_union_right _ h)
  -- Step 5: Iterated lifting `j = 0 .. J`.
  let rSeq (j : ℕ) : ℕ := 2 ^ j * (p - 2 * k - 3) + 2 * k + 3
  have hr_ge_p (j : ℕ) : p ≤ rSeq j := by
    dsimp [rSeq]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 * k + 3 ≤ p := by dsimp [k, p]; omega
    calc p = 1 * (p - 2 * k - 3) + 2 * k + 3 := by omega
      _ ≤ 2 ^ j * (p - 2 * k - 3) + 2 * k + 3 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _) _
  have hr_step (j : ℕ) : rSeq (j + 1) = 2 * rSeq j - 2 * k - 3 := by
    have hmul : 2 ^ (j + 1) * (p - 2 * k - 3) = 2 * (2 ^ j * (p - 2 * k - 3)) := by
      rw [pow_succ]; ring
    dsimp [rSeq]; rw [hmul]; omega
  have hlift_ind (j : ℕ) (hj : j ≤ J) :
      ∃ x s : ℕ, x + rSeq j ≤ 2 ^ j * (M + p) ∧
        ∀ t < rSeq j, D (x + t) = wRay w j (s + t) := by
    induction j with
    | zero =>
      obtain ⟨x₀, hx₀M, hx₀⟩ := (Finset.mem_filter.mp hw_occ).2
      refine ⟨x₀, 0, by dsimp [rSeq]; omega, fun t ht => ?_⟩
      have htp : t < p := by dsimp [rSeq] at ht; omega
      have h := hx₀ ⟨t, htp⟩
      dsimp [wRay]
      rw [dif_pos hp_pos]
      simp only [one_mul, zero_add, Nat.mod_eq_of_lt htp]
      exact h
    | succ j ih =>
      obtain ⟨xj, sj, hxj_bd, hxj_eq⟩ := ih (by omega)
      have hrj_p : p ≤ rSeq j := hr_ge_p j
      obtain ⟨q, hqlo, hqhi⟩ := locate (2 * xj)
      have hq_head_le : headAt q ≤ xj := by unfold headAt; omega
      have hq1_head_gt : xj < headAt (q + 1) := by unfold headAt; omega
      -- Show `xj + rSeq j - k < headAt (q + 1)` using `¬bad1` and `¬bad2`.
      have hq1_far : xj + rSeq j - k < headAt (q + 1) := by
        by_contra! hnear
        let y := headAt (q + 1)
        by_cases hlen_gt : n < (W (q + 1)).length
        · apply hw_b1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, by omega, (sj + (y - xj)) % p,
            Nat.mod_lt _ hp_pos, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q + 1, hlen_gt, fun t => ?_⟩
          have ht_eq := hxj_eq (y - xj + t.val) (by have := t.isLt; omega)
          rw [show xj + (y - xj + t.val) = y + t.val by omega] at ht_eq
          rw [ht_eq]; dsimp [wRay]; rw [dif_pos hp_pos, dif_pos hp_pos]; congr 2; apply Fin.ext; dsimp only
          have hmod_eq : (sj + (y - xj + t.val)) % p = ((sj + (y - xj)) % p + t.val) % p := by
            rw [Nat.add_mod ((sj + (y - xj)) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
        · push Not at hlen_gt
          apply hw_b2
          let off := if y - xj < p then y - xj else p - 1
          let start := y - off
          have hstart_ge : xj ≤ start := by dsimp [start, off]; split <;> omega
          have hend_le : start + p ≤ xj + rSeq j := by dsimp [start, off]; split <;> omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, by omega, (sj + (start - xj)) % p,
            Nat.mod_lt _ hp_pos, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q + 1, hlen_gt, off,
            by dsimp [off]; split <;> omega,
            by dsimp [off]; split <;> omega, fun t => ?_⟩
          have ht_eq := hxj_eq (start - xj + t.val) (by have := t.isLt; omega)
          rw [show xj + (start - xj + t.val) = start + t.val by omega] at ht_eq
          change D (start + t.val) = _
          rw [ht_eq]; dsimp [wRay]; rw [dif_pos hp_pos, dif_pos hp_pos]; congr 2; apply Fin.ext; dsimp only
          have hmod_eq : (sj + (start - xj + t.val)) % p = ((sj + (start - xj)) % p + t.val) % p := by
            rw [Nat.add_mod ((sj + (start - xj)) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
      let z := xj + 1
      let m := rSeq j - k - 2
      have hleft : cut q + 1 < 2 * z := by dsimp [z]; omega
      have hright : 2 * (z + m) + 1 < cut (q + 1) := by
        unfold headAt at hq1_far; dsimp [z, m]; omega
      let g (t : ℕ) := wRay w (j + 1) (2 * (sj + 1) + t + p - 1)
      have hg : ∀ t, g t < 10 := fun t => wRay_lt w _ _
      obtain ⟨i, hiq, o, ho_len, _, hwi⟩ := lift hleft hright g hg
      have hcut_i : cut (i + 1) ≤ cut q := mono.monotone (show i + 1 ≤ q by omega)
      rw [add] at hcut_i
      have hr_next : rSeq (j + 1) = 2 * m + 1 := by
        rw [hr_step j]; dsimp [m]; omega
      refine ⟨cut i + o + 1, 2 * (sj + 1), ?_, ?_⟩
      · have hpow2 : 2 * (2 ^ j * (M + p)) = 2 ^ (j + 1) * (M + p) := by rw [← mul_assoc, ← pow_succ']
        omega
      · intro t ht
        rw [hr_next] at ht
        have hw_t := hwi (t + 1) (by omega)
        rw [show cut i + o + 1 + t = cut i + (o + (t + 1)) by omega,
          digit i (o + (t + 1)) (by omega), hw_t]
        by_cases hev : (t + 1) % 2 = 0
        · rw [if_pos hev]; dsimp [g, wRay]; rw [dif_pos hp_pos, dif_pos hp_pos]; congr 2; apply Fin.ext; dsimp only
          have hmod_eq : (2 * (sj + 1) + (t + 1) + p - 1) % p = (2 * (sj + 1) + t) % p := by
            rw [show 2 * (sj + 1) + (t + 1) + p - 1 = 2 * (sj + 1) + t + p by omega, Nat.add_mod_right]
          rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
        · rw [if_neg hev]
          have hd_eq := hxj_eq (1 + (t + 1) / 2) (by omega)
          rw [show z + (t + 1) / 2 = xj + (1 + (t + 1) / 2) by dsimp [z]; omega, hd_eq,
            ← wRay_double hp_odd w j (sj + (1 + (t + 1) / 2))]
          congr 1; omega
  -- Step 6: Contradiction with `term_len_le_two_log10` at `j = J = 28`.
  obtain ⟨xJ, sJ, hxJ_bd, hxJ_eq⟩ := hlift_ind J le_rfl
  obtain ⟨iJ, hiJ_lo, hiJ_hi⟩ := locate (xJ + rSeq J - 1)
  -- Actually we want a single term from step `J - 1 → J`!
  -- Apply the step inside `hlift_ind` directly to get `i` with `rSeq J ≤ (W i).length` and `cut i ≤ 2^J * (M + p)`.
  obtain ⟨xJ1, sJ1, hxJ1_bd, hxJ1_eq⟩ := hlift_ind (J - 1) (by omega)
  have hrJ1_p : p ≤ rSeq (J - 1) := hr_ge_p (J - 1)
  obtain ⟨q, hqlo, hqhi⟩ := locate (2 * xJ1)
  have hq1_head_gt : xJ1 < headAt (q + 1) := by unfold headAt; omega
  have hq1_far : xJ1 + rSeq (J - 1) - k < headAt (q + 1) := by
    by_contra! hnear
    let y := headAt (q + 1)
    by_cases hlen_gt : n < (W (q + 1)).length
    · apply hw_b1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, J - 1, by omega, (sJ1 + (y - xJ1)) % p,
        Nat.mod_lt _ hp_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q + 1, hlen_gt, fun t => ?_⟩⟩
      have ht_eq := hxJ1_eq (y - xJ1 + t.val) (by have := t.isLt; omega)
      rw [show xJ1 + (y - xJ1 + t.val) = y + t.val by omega] at ht_eq
      rw [ht_eq]; dsimp [wRay]; rw [dif_pos hp_pos, dif_pos hp_pos]; congr 2; apply Fin.ext; dsimp only
      have hmod_eq : (sJ1 + (y - xJ1 + t.val)) % p = ((sJ1 + (y - xJ1)) % p + t.val) % p := by
        rw [Nat.add_mod ((sJ1 + (y - xJ1)) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
    · push Not at hlen_gt
      apply hw_b2
      let off := if y - xJ1 < p then y - xJ1 else p - 1
      let start := y - off
      have hstart_ge : xJ1 ≤ start := by dsimp [start, off]; split <;> omega
      have hend_le : start + p ≤ xJ1 + rSeq (J - 1) := by dsimp [start, off]; split <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, J - 1, by omega, (sJ1 + (start - xJ1)) % p,
        Nat.mod_lt _ hp_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q + 1, hlen_gt, off,
          by dsimp [off]; split <;> omega, by dsimp [off]; split <;> omega, fun t => ?_⟩⟩
      have ht_eq := hxJ1_eq (start - xJ1 + t.val) (by have := t.isLt; omega)
      rw [show xJ1 + (start - xJ1 + t.val) = start + t.val by omega] at ht_eq
      change D (start + t.val) = _
      rw [ht_eq]; dsimp [wRay]; rw [dif_pos hp_pos, dif_pos hp_pos]; congr 2; apply Fin.ext; dsimp only
      have hmod_eq : (sJ1 + (start - xJ1 + t.val)) % p = ((sJ1 + (start - xJ1)) % p + t.val) % p := by
        rw [Nat.add_mod ((sJ1 + (start - xJ1)) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
  let z := xJ1 + 1
  let m := rSeq (J - 1) - k - 2
  obtain ⟨i, hiq, o, ho_len, _, _⟩ := lift (by dsimp [z]; omega : cut q + 1 < 2 * z)
    (by unfold headAt at hq1_far; dsimp [z, m]; omega : 2 * (z + m) + 1 < cut (q + 1))
    (fun _ => 0) (fun _ => by decide)
  have hi_lt : i < 2 ^ J * (M + p) := by
    have h1 : i < cut q := lt_of_lt_of_le hiq (longer_tape q)
    have h2 : cut q ≤ 2 * xJ1 := hqlo
    have h3 : 2 * xJ1 ≤ 2 * (2 ^ (J - 1) * (M + p)) := by omega
    have h4 : 2 * (2 ^ (J - 1) * (M + p)) = 2 ^ J * (M + p) := by
      rw [← mul_assoc, ← pow_succ', show J - 1 + 1 = J by omega]
    omega
  have hi_len_ge : rSeq J ≤ (W i).length := by
    have hJ : J = (J - 1) + 1 := rfl
    have : rSeq J = 2 * m + 1 := by rw [hJ, hr_step (J - 1)]; dsimp [m]; omega
    omega
  have hi_len_le : (W i).length ≤ 2 * Nat.log 10 (i + 1) + 5 :=
    term_len_le_two_log10 (by omega : 0 < i + 1) |> fun _ =>
      term_len_le_two_log10_of_lt (p := i) (N := i + 1) (by omega)
  have hlog_bd : 2 * Nat.log 10 (i + 1) + 5 ≤ 2 ^ 26 * p + 35 := by
    have hMp : i + 1 ≤ 2 ^ (J + 1) * M := by
      have hp_le_M : p ≤ M := by
        dsimp [M]
        calc p ≤ 2 ^ p := (Nat.lt_two_pow_self (n := p)).le
          _ ≤ 2 ^ (2 ^ 26 * p) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ J * (M + p) ≤ 2 ^ (J + 1) * M := by
        calc 2 ^ J * (M + p) ≤ 2 ^ J * (M + M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hp_le_M _)
          _ = 2 ^ J * (2 * M) := by rw [two_mul]
          _ = 2 ^ (J + 1) * M := by rw [← mul_assoc, ← pow_succ]
      omega
    have hpow10 : 10 ^ Nat.log 10 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 10 (by omega)
    have h8 : 8 ^ Nat.log 10 (i + 1) ≤ 2 ^ (J + 1 + 2 ^ 26 * p) := by
      calc 8 ^ Nat.log 10 (i + 1) ≤ 10 ^ Nat.log 10 (i + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ i + 1 := hpow10
        _ ≤ 2 ^ (J + 1) * M := hMp
        _ = 2 ^ (J + 1 + 2 ^ 26 * p) := by dsimp [M]; rw [← pow_add]
    have h3 : 3 * Nat.log 10 (i + 1) ≤ J + 1 + 2 ^ 26 * p := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul] at h8
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h8
    dsimp [J] at h3
    omega
  have hrJ_big : 2 ^ 26 * p + 35 < rSeq J := by
    dsimp [rSeq, J, k, p]
    omega
  omega

/-- Main theorem of @Ho2ru note 2663323: `|A(n)| ≫ 10^n / n` for all `n ≥ 11`. -/
theorem dense_image_bound {n : ℕ} (hn : 11 ≤ n) :
    9 * 10 ^ n ≤ 580000 * n * attainedCount n := by
  let k := (n + 1) / 2
  let p := 4 * n + 1
  have h1 := longHeads_le_attained (by omega : 4 ≤ n)
  have h2 := longHeads_lower_bound hn
  have h58p : 58 * p ≤ 290 * n := by dsimp [p]; omega
  have h2' : 10 ^ k ≤ 290 * n * (longHeads n k).card :=
    h2.trans (Nat.mul_le_mul_right _ h58p)
  have hpow : 10 ^ n ≤ 100 * 10 ^ (k + (k - 2)) := by
    have : n ≤ k + (k - 2) + 2 := by dsimp [k]; omega
    calc 10 ^ n ≤ 10 ^ (k + (k - 2) + 2) := Nat.pow_le_pow_right (by decide) this
      _ = 100 * 10 ^ (k + (k - 2)) := by rw [pow_add]; ring
  calc
    9 * 10 ^ n ≤ 9 * (100 * 10 ^ (k + (k - 2))) := Nat.mul_le_mul_left 9 hpow
    _ = 100 * (9 * 10 ^ (k - 2) * 10 ^ k) := by rw [pow_add]; ring
    _ ≤ 100 * (9 * 10 ^ (k - 2) * (290 * n * (longHeads n k).card)) :=
        Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ h2')
    _ = 29000 * n * (9 * 10 ^ (k - 2) * (longHeads n k).card) := by ring
    _ ≤ 29000 * n * (20 * attainedCount n) := Nat.mul_le_mul_left _ h1
    _ = 580000 * n * attainedCount n := by ring

theorem dense_image_all {n : ℕ} (hn : 1 ≤ n) :
    10 ^ n ≤ 10 ^ 10 * n * attainedCount n := by
  by_cases hbig : 11 ≤ n
  · have := dense_image_bound hbig
    nlinarith
  · have ha1 : 1 ∈ (Finset.range (10 ^ n)).filter fun m => 1 ≤ m ∧ ∃ i, 1 ≤ i ∧ a i = m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, le_rfl, ?_⟩
      · exact lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
      · -- `a 1 = 1`: `1` is fresh and fits at the empty stream!
        have h1 : Fits (stream 0) 1 := by
          have hs0 : stream 0 = [] := by simp [stream, tape, terms]
          have hw1 : word 1 = [1] := by decide
          rw [hs0]
          constructor
          · intro i hi; rw [hw1] at hi ⊢
            simp only [List.nil_append, List.length_singleton] at hi
            have : i = 0 := by omega
            subst this; rfl
          · rw [hw1]; decide
        have hle : a 1 ≤ 1 := (step 0).2 ⟨by decide, by simp [terms], h1⟩
        have hge : 1 ≤ a 1 := (step 0).1.1
        exact ⟨1, le_rfl, by omega⟩
    have hpos : 1 ≤ attainedCount n := Finset.card_pos.mpr ⟨1, ha1⟩
    have hp : 10 ^ n ≤ 10 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith

end
end Suffix303
#print axioms Suffix303.longHeads_le_attained
#print axioms Suffix303.longHeads_lower_bound
#print axioms Suffix303.dense_image_bound
#print axioms Suffix303.dense_image_all
