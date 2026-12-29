import Growth
import Repunits
/-!
# General Half-Free Exponential Families, `mod-m` Aperiodic Toeplitz Rays, and Global Alternating Pairs

Extends `Repunits.lean`, `ZeroSparse.lean`, and `AperiodicRays.lean` with three unified
unconditional appearance results on the true greedy orbit of OEIS A303462:

1. **General `Growth.Rays` half-free exponential theorem**:
   * `rays_half_free_attained`: for ANY `F : Set (ℕ → ℕ)` satisfying `Growth.Rays F` and any
     `d ≥ 1`, there exists `f ∈ F` such that EITHER:
     - every `2d`-digit integer whose odd-indexed decimal digits are `f 0, ..., f (d - 1)`
       (with all `d` even-indexed digits completely arbitrary in `{1..9} × {0..9}^(d-1)`)
       appears in OEIS A303462 (forced whenever `f 0 = 0`), OR
     - `f 0 ≠ 0` and every `(2d + 1)`-digit integer whose even-indexed decimal digits are
       `f 0, ..., f d` (with all `d` odd-indexed digits completely arbitrary in `{0..9}^d`)
       appears in OEIS A303462.
   * `rays_half_free_card`: explicit cardinality corollary giving `≥ 9 * 10^(d - 1)` distinct
     attained integers `< 10^(2d + 1)` governed by a single ray `f ∈ F`.

2. **General `m`-symbol 2-automatic Toeplitz rays (`v₂(n + 1) mod m`)**:
   * `val2Mod m n`: `v₂(n + 1) mod m` for any `m ≥ 1`.
   * `modToeplitz_rays`: for any `m ≥ 1` and any digit map `φ : Fin m → Fin 10`, the shifts
     and cyclic phase-rotations of `n ↦ φ ((val2Mod m n + shift) % m)` satisfy `Growth.Rays`.
   * `val2Mod_surjective_window`: every residue `r < m` occurs inside every window `[s, s + 2^(r+1))`
     (hence inside every window of length `2^m`).
   * `modToeplitz_no_run_four`: when `m ≥ 2` and `φ` is injective, no four consecutive positions
     are equal.
   * `modToeplitz_factor_card_le`: linear factor complexity `≤ 2 * m^2 * h` for every `h ≥ 1`.
   * `all_ten_digits_exp_aperiodic_attained`: setting `m = 10`, `φ = id`, for every `d ≥ 1`
     produces an explicit exponential family of `≥ 9 * 10^(d - 1)` attained positive integers
     whose forced half follows an aperiodic 10-symbol Toeplitz ray (containing ALL 10 decimal
     digits `{0..9}` in every length-`1024` span and no run of `4` equal digits) and whose
     free half is completely arbitrary.

3. **Global alternating pairs and 5-digit parity pigeonhole**:
   * `alternating_pair_attained`: for any two distinct nonzero digits `a, b ∈ {1..9}`, either
     the `d`-digit alternating integer `a b a b ...` appears for ALL `d ≥ 1`, OR the `d`-digit
     alternating integer `b a b a ...` appears for ALL `d ≥ 1`.
   * `five_digits_same_parity_attained`: by pigeonhole on `{1..9}`, at least 5 distinct nonzero
     digits share a single parity (all even-indexed or all odd-indexed) on which EVERY integer
     matching that digit appears unconditionally in OEIS A303462.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. General `Growth.Rays` half-free exponential appearance -/

/-- For ANY `Growth.Rays` family `F` and ANY `d ≥ 1`, there exists `f ∈ F` such that either
every `2d`-digit integer with odd-indexed digits matching `f` and arbitrary free even-indexed
digits appears in A303462 (the only possibility when `f 0 = 0`), or `f 0 ≠ 0` and every
`(2d + 1)`-digit integer with even-indexed digits matching `f` and arbitrary free odd-indexed
digits appears in A303462. -/
theorem rays_half_free_attained {F : Set (ℕ → ℕ)} (hF : Rays F) {d : ℕ} (hd : 1 ≤ d) :
    ∃ f ∈ F,
      (∀ g : Fin d → ℕ, 1 ≤ g ⟨0, by omega⟩ → (∀ j, g j < 10) →
        ∃ m : ℕ, 1 ≤ m ∧ (word m).length = 2 * d ∧
          (∀ j : Fin d, (word m).getD (2 * j.val) 0 = g j) ∧
          (∀ j : Fin d, (word m).getD (2 * j.val + 1) 0 = f j.val) ∧
          ∃ i ≥ 1, a i = m) ∨
      (f 0 ≠ 0 ∧ ∀ g : Fin d → ℕ, (∀ j, g j < 10) →
        ∃ m : ℕ, 1 ≤ m ∧ (word m).length = 2 * d + 1 ∧
          (∀ j : Fin (d + 1), (word m).getD (2 * j.val) 0 = f j.val) ∧
          (∀ j : Fin d, (word m).getD (2 * j.val + 1) 0 = g j) ∧
          ∃ i ≥ 1, a i = m) := by
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (divergent.eventually (Filter.eventually_ge_atTop (10 ^ (2 * d + 1))))
  let K₀ := max K₁ (2 * d + 3)
  obtain ⟨k, hk, f, hf, hD⟩ := projected hF K₀ (d + 2)
  have hk_cut : 2 * d + 2 < cut k := by
    have : k ≤ cut k := longer_tape k
    have : 2 * d + 3 ≤ k := le_trans (le_max_right _ _) hk
    omega
  refine ⟨f, hf, ?_⟩
  by_cases hpar : cut k % 2 = 1
  · -- Odd `cut k`: even indices of `word m` are FREE, odd indices are FORCED `= f j`,
    -- and `cut k + 2 * d` is ODD so `Erasure.next` is automatically `1 ≠ 0`!
    left
    intro g hg0 hg_lt
    let L : List ℕ := (List.range (2 * d)).map fun t =>
      if h : t / 2 < d then if t % 2 = 0 then g ⟨t / 2, h⟩ else f (t / 2) else 0
    have hL_cons : L = g ⟨0, by omega⟩ ::
        (List.range (2 * d - 1)).map (fun t =>
          if h : (t + 1) / 2 < d then
            if (t + 1) % 2 = 0 then g ⟨(t + 1) / 2, h⟩ else f ((t + 1) / 2)
          else 0) := by
      dsimp [L]
      have h2d : 2 * d = (2 * d - 1) + 1 := by omega
      conv_lhs => rw [h2d, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : 0 / 2 < d := by omega
      simp [Function.comp_def, h0]
    have hbound : ∀ x ∈ L, x < 10 := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      split
      · split
        · exact hg_lt _
        · exact hF.decimal f hf _
      · decide
    obtain ⟨m, hmp, hwm⟩ := encode (d := g ⟨0, by omega⟩)
      (r := (List.range (2 * d - 1)).map (fun t =>
        if h : (t + 1) / 2 < d then
          if (t + 1) % 2 = 0 then g ⟨(t + 1) / 2, h⟩ else f ((t + 1) / 2)
        else 0))
      (by omega) (by rw [← hL_cons]; exact hbound)
    rw [← hL_cons] at hwm
    have hmlen : (word m).length = 2 * d := by rw [hwm]; simp [L]
    have hmget : ∀ t < 2 * d, (word m).getD t 0 =
        if h : t / 2 < d then if t % 2 = 0 then g ⟨t / 2, h⟩ else f (t / 2) else 0 := by
      intro t ht
      rw [hwm, List.getD_eq_getElem _ _ (by simp [L]; exact ht)]
      simp [L]
    have hfits : Fits (stream k) m := by
      constructor
      · intro u hu
        rw [List.length_append, hmlen] at hu
        change 2 * u < cut k + 2 * d at hu
        rw [List.getD_append _ _ _ u (by change u < cut k; omega)]
        by_cases hu0 : 2 * u < cut k
        · rw [List.getD_append _ _ _ _ hu0]
          exact (good k).1.2.2 u hu0
        · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega),
            stable (by omega)]
          change (word m).getD (2 * u - cut k) 0 = D u
          have hidx_lt : 2 * u - cut k < 2 * d := by omega
          have hidx_odd : (2 * u - cut k) % 2 = 1 := by omega
          have hdiv_eq : (2 * u - cut k) / 2 = u - headAt k := by unfold headAt; omega
          have hu_ge : headAt k ≤ u := by unfold headAt; omega
          have hu_lt : u - headAt k < d := by unfold headAt; omega
          rw [hmget (2 * u - cut k) hidx_lt, dif_pos (by omega), if_neg (by omega), hdiv_eq]
          have hEq := hD (u - headAt k) (by omega)
          rw [show headAt k + (u - headAt k) = u by omega] at hEq
          exact hEq.symm
      · rw [Erasure.next]
        have hodd : ¬(0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0) := by
          rw [List.length_append, hmlen]; change ¬(0 < cut k + 2 * d ∧ (cut k + 2 * d) % 2 = 0); omega
        rw [if_neg hodd]; decide
    have hm_lt : m < a (k + 1) := by
      have hdl : (Nat.digits 10 m).length = 2 * d := by
        have := hmlen; unfold word at this; simpa using this
      have hm_2d : m < 10 ^ (2 * d) := by
        rw [← hdl]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
      have hm_pow : m < 10 ^ (2 * d + 1) :=
        hm_2d.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact lt_of_lt_of_le hm_pow (hK₁ k (le_trans (le_max_left _ _) hk))
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hmp hfits hm_lt)
    have ha_eq : a (i + 1) = m := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at hi; omega)
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    refine ⟨m, hmp, hmlen, ?_, ?_, i + 1, by omega, ha_eq⟩
    · intro j
      rw [hmget (2 * j.val) (by have := j.isLt; omega), dif_pos (by have := j.isLt; omega),
        if_pos (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · intro j
      rw [hmget (2 * j.val + 1) (by have := j.isLt; omega), dif_pos (by have := j.isLt; omega),
        if_neg (by omega)]
      congr 1; omega
  · -- Even `cut k`: `f 0 = D (headAt k) = Erasure.next (stream k) ≠ 0`, even indices of
    -- `word m` are FORCED `= f j`, odd indices are FREE, and `cut k + (2 * d + 1)` is ODD!
    right
    have hpar0 : cut k % 2 = 0 := by omega
    have hf0_ne : f 0 ≠ 0 := by
      have hnxt : Erasure.next (stream k) ≠ 0 := (good k).2
      rw [Erasure.next] at hnxt
      have hpos_ev : 0 < (stream k).length ∧ (stream k).length % 2 = 0 := by
        change 0 < cut k ∧ cut k % 2 = 0; omega
      rw [if_pos hpos_ev] at hnxt
      change (stream k).getD (cut k / 2) 0 ≠ 0 at hnxt
      rw [stable (by omega)] at hnxt
      have hhd : headAt k = cut k / 2 := by unfold headAt; omega
      have hEq := hD 0 (by omega)
      rw [Nat.add_zero, hhd] at hEq
      rw [← hEq]; exact hnxt
    refine ⟨hf0_ne, ?_⟩
    intro g hg_lt
    let L : List ℕ := (List.range (2 * d + 1)).map fun t =>
      if t % 2 = 0 then f (t / 2)
      else if h : t / 2 < d then g ⟨t / 2, h⟩ else 0
    have hL_cons : L = f 0 ::
        (List.range (2 * d)).map (fun t =>
          if (t + 1) % 2 = 0 then f ((t + 1) / 2)
          else if h : (t + 1) / 2 < d then g ⟨(t + 1) / 2, h⟩ else 0) := by
      dsimp [L]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
    have hbound : ∀ x ∈ L, x < 10 := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      split
      · exact hF.decimal f hf _
      · split
        · exact hg_lt _
        · decide
    obtain ⟨m, hmp, hwm⟩ := encode (d := f 0)
      (r := (List.range (2 * d)).map (fun t =>
        if (t + 1) % 2 = 0 then f ((t + 1) / 2)
        else if h : (t + 1) / 2 < d then g ⟨(t + 1) / 2, h⟩ else 0))
      hf0_ne (by rw [← hL_cons]; exact hbound)
    rw [← hL_cons] at hwm
    have hmlen : (word m).length = 2 * d + 1 := by rw [hwm]; simp [L]
    have hmget : ∀ t < 2 * d + 1, (word m).getD t 0 =
        if t % 2 = 0 then f (t / 2)
        else if h : t / 2 < d then g ⟨t / 2, h⟩ else 0 := by
      intro t ht
      rw [hwm, List.getD_eq_getElem _ _ (by simp [L]; omega)]
      simp [L]
    have hfits : Fits (stream k) m := by
      constructor
      · intro u hu
        rw [List.length_append, hmlen] at hu
        change 2 * u < cut k + (2 * d + 1) at hu
        rw [List.getD_append _ _ _ u (by change u < cut k; omega)]
        by_cases hu0 : 2 * u < cut k
        · rw [List.getD_append _ _ _ _ hu0]
          exact (good k).1.2.2 u hu0
        · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega),
            stable (by omega)]
          change (word m).getD (2 * u - cut k) 0 = D u
          have hidx_lt : 2 * u - cut k < 2 * d + 1 := by omega
          have hidx_ev : (2 * u - cut k) % 2 = 0 := by omega
          have hdiv_eq : (2 * u - cut k) / 2 = u - headAt k := by unfold headAt; omega
          have hu_ge : headAt k ≤ u := by unfold headAt; omega
          have hu_lt : u - headAt k < d + 2 := by unfold headAt; omega
          rw [hmget (2 * u - cut k) hidx_lt, if_pos hidx_ev, hdiv_eq]
          have hEq := hD (u - headAt k) hu_lt
          rw [show headAt k + (u - headAt k) = u by omega] at hEq
          exact hEq.symm
      · rw [Erasure.next]
        have hodd : ¬(0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0) := by
          rw [List.length_append, hmlen]
          change ¬(0 < cut k + (2 * d + 1) ∧ (cut k + (2 * d + 1)) % 2 = 0); omega
        rw [if_neg hodd]; decide
    have hm_lt : m < a (k + 1) := by
      have hdl : (Nat.digits 10 m).length = 2 * d + 1 := by
        have := hmlen; unfold word at this; simpa using this
      have hm_pow : m < 10 ^ (2 * d + 1) := by
        rw [← hdl]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
      exact lt_of_lt_of_le hm_pow (hK₁ k (le_trans (le_max_left _ _) hk))
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hmp hfits hm_lt)
    have ha_eq : a (i + 1) = m := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at hi; omega)
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    refine ⟨m, hmp, hmlen, ?_, ?_, i + 1, by omega, ha_eq⟩
    · intro j
      rw [hmget (2 * j.val) (by have := j.isLt; omega), if_pos (by omega)]
      congr 1; omega
    · intro j
      rw [hmget (2 * j.val + 1) (by have := j.isLt; omega), if_neg (by omega),
        dif_pos (by have := j.isLt; omega)]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Cardinality corollary: for ANY `Rays F` family and ANY `d ≥ 1`, there exist `f ∈ F` and
a parity `par ∈ {0, 1}` such that at least `9 * 10^(d - 1)` distinct attained positive
integers `< 10^(2d + 1)` have `(word m)[2j + par] = f j` for all `j < d`. -/
theorem rays_half_free_card {F : Set (ℕ → ℕ)} (hF : Rays F) {d : ℕ} (hd : 1 ≤ d) :
    ∃ f ∈ F, ∃ par : ℕ, par < 2 ∧
      9 * 10 ^ (d - 1) ≤
        ((Finset.range (10 ^ (2 * d + 1))).filter fun m =>
          1 ≤ m ∧ (word m).length = 2 * d + (1 - par) ∧
          (∀ j < d, (word m).getD (2 * j + par) 0 = f j) ∧
          ∃ i ≥ 1, a i = m).card := by
  obtain ⟨f, hf, hcase⟩ := rays_half_free_attained hF hd
  rcases hcase with hodd | ⟨_, heven⟩
  · refine ⟨f, hf, 1, by decide, ?_⟩
    let S := (Finset.range (10 ^ (2 * d + 1))).filter fun m =>
      1 ≤ m ∧ (word m).length = 2 * d + (1 - 1) ∧
      (∀ j < d, (word m).getD (2 * j + 1) 0 = f j) ∧
      ∃ i ≥ 1, a i = m
    let dom := Fin 9 × (Fin (d - 1) → Fin 10)
    have hex : ∀ z : dom, ∃ m ∈ S,
        (word m).getD 0 0 = z.1.val + 1 ∧
        ∀ q : Fin (d - 1), (word m).getD (2 * (q.val + 1)) 0 = (z.2 q).val := by
      intro z
      let g (j : Fin d) : ℕ :=
        if hj : j.val = 0 then z.1.val + 1
        else (z.2 ⟨j.val - 1, by have := j.isLt; omega⟩).val
      have hg0 : 1 ≤ g ⟨0, by omega⟩ := by dsimp [g]; simp
      have hglt : ∀ j, g j < 10 := fun j => by
        dsimp [g]; split
        · have := z.1.isLt; omega
        · exact Fin.isLt _
      obtain ⟨m, hmp, hmlen, hmev, hmodd, hex_i⟩ := hodd g hg0 hglt
      have hmlt : m < 10 ^ (2 * d + 1) := by
        have hdl : (Nat.digits 10 m).length = 2 * d := by
          have := hmlen; unfold word at this; simpa using this
        have hm2d : m < 10 ^ (2 * d) := by
          rw [← hdl]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
        exact hm2d.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, hmp, by omega,
        fun j hj => hmodd ⟨j, hj⟩, hex_i⟩, ?_, ?_⟩
      · have h0 := hmev ⟨0, by omega⟩; dsimp [g] at h0; simpa using h0
      · intro q
        have hq := hmev ⟨q.val + 1, by have := q.isLt; omega⟩
        dsimp [g] at hq
        exact hq
    let pick (z : dom) : ℕ := Classical.choose (hex z)
    have hspec (z : dom) := Classical.choose_spec (hex z)
    have hle : (Finset.univ : Finset dom).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn pick
      · intro z _; exact (hspec z).1
      · intro z₁ _ z₂ _ heq
        have h1 := hspec z₁; have h2 := hspec z₂
        dsimp only [pick] at heq; rw [heq] at h1
        apply Prod.ext
        · apply Fin.ext; have := h1.2.1.symm.trans h2.2.1; omega
        · funext q; apply Fin.ext; exact (h1.2.2 q).symm.trans (h2.2.2 q)
    simpa only [dom, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hle
  · refine ⟨f, hf, 0, by decide, ?_⟩
    let S := (Finset.range (10 ^ (2 * d + 1))).filter fun m =>
      1 ≤ m ∧ (word m).length = 2 * d + (1 - 0) ∧
      (∀ j < d, (word m).getD (2 * j + 0) 0 = f j) ∧
      ∃ i ≥ 1, a i = m
    let dom := Fin d → Fin 10
    have hex : ∀ z : dom, ∃ m ∈ S,
        ∀ j : Fin d, (word m).getD (2 * j.val + 1) 0 = (z j).val := by
      intro z
      obtain ⟨m, hmp, hmlen, hmev, hmodd, hex_i⟩ := heven (fun j => (z j).val) (fun j => (z j).isLt)
      have hmlt : m < 10 ^ (2 * d + 1) := by
        have hdl : (Nat.digits 10 m).length = 2 * d + 1 := by
          have := hmlen; unfold word at this; simpa using this
        rw [← hdl]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, hmp, by omega,
        fun j hj => by simpa using hmev ⟨j, by omega⟩, hex_i⟩, hmodd⟩
    let pick (z : dom) : ℕ := Classical.choose (hex z)
    have hspec (z : dom) := Classical.choose_spec (hex z)
    have hle : (Finset.univ : Finset dom).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn pick
      · intro z _; exact (hspec z).1
      · intro z₁ _ z₂ _ heq
        have h1 := hspec z₁; have h2 := hspec z₂
        dsimp only [pick] at heq; rw [heq] at h1
        funext j; apply Fin.ext; exact (h1.2 j).symm.trans (h2.2 j)
    have hcard : 10 ^ d ≤ S.card := by
      simpa only [dom, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle
    have h9 : 9 * 10 ^ (d - 1) ≤ 10 ^ d := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd_eq, pow_succ']
      omega
    exact h9.trans hcard

/-! ## 2. General `m`-symbol 2-automatic Toeplitz rays (`v₂(n + 1) mod m`) -/

/-- Exact 2-adic valuation of `n + 1`: `0` on even `n`, `1 + val2 (n / 2)` on odd `n`. -/
def val2 (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then 0 else 1 + val2 (n / 2)
termination_by n
decreasing_by omega

theorem val2_even (j : ℕ) : val2 (2 * j) = 0 := by
  rw [val2, dif_pos (by omega)]

theorem val2_odd (j : ℕ) : val2 (2 * j + 1) = 1 + val2 j := by
  rw [val2, dif_neg (by omega)]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [hdiv]

/-- `val2 (2^r * (2 * q + 1) - 1) = r` for all `r, q : ℕ`. -/
theorem val2_pow2_mul_odd (r q : ℕ) : val2 (2 ^ r * (2 * q + 1) - 1) = r := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_sub_cancel]
    exact val2_even q
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r * (2 * q + 1) := Nat.mul_pos (by positivity) (by omega)
    have hEq : 2 ^ (r + 1) * (2 * q + 1) - 1 = 2 * (2 ^ r * (2 * q + 1) - 1) + 1 := by
      rw [pow_succ', mul_assoc]; omega
    rw [hEq, val2_odd, ih]; omega

/-- `val2 n` depends only on `n % 2^k` whenever `n % 2^k ≠ 2^k - 1`. -/
theorem val2_mod_pow2 (k n : ℕ) (hne : n % 2 ^ k ≠ 2 ^ k - 1) :
    val2 n = val2 (n % 2 ^ k) := by
  induction k generalizing n with
  | zero => exfalso; exact hne (Nat.mod_one n)
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    by_cases hev : n % 2 = 0
    · have hm_ev : (n % 2 ^ (k + 1)) % 2 = 0 := by
        rw [hpow, Nat.mod_mul_right_mod]; exact hev
      conv_lhs => rw [show n = 2 * (n / 2) by omega, val2_even]
      conv_rhs => rw [show n % 2 ^ (k + 1) = 2 * ((n % 2 ^ (k + 1)) / 2) by omega, val2_even]
    · have hm_odd : (n % 2 ^ (k + 1)) % 2 = 1 := by
        rw [hpow, Nat.mod_mul_right_mod]; omega
      have hdiv_mod : (n % 2 ^ (k + 1)) / 2 = (n / 2) % 2 ^ k := by
        rw [hpow, mul_comm, Nat.mod_mul_left_div_self]
      have hne' : (n / 2) % 2 ^ k ≠ 2 ^ k - 1 := by
        intro heq
        have : n % 2 ^ (k + 1) = 2 * ((n % 2 ^ (k + 1)) / 2) + 1 := by omega
        rw [hdiv_mod, heq] at this
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
      have h1 : n = 2 * (n / 2) + 1 := by omega
      have h2 : n % 2 ^ (k + 1) = 2 * ((n / 2) % 2 ^ k) + 1 := by omega
      conv_lhs => rw [h1, val2_odd]
      conv_rhs => rw [h2, val2_odd]
      rw [ih (n / 2) hne']

/-- Every residue `r` occurs as `val2 (s + j)` inside `[s, s + 2^(r + 1))`. -/
theorem val2_surjective_window (r s : ℕ) : ∃ j < 2 ^ (r + 1), val2 (s + j) = r := by
  let M := 2 ^ (r + 1)
  have hM_pos : 0 < M := by positivity
  let rem := (2 ^ r + M - (s + 1) % M) % M
  have hrem_lt : rem < M := Nat.mod_lt _ hM_pos
  have hmod : (s + rem + 1) % M = 2 ^ r := by
    have hr_pos : 0 < 2 ^ r := by positivity
    have hr_lt : 2 ^ r < M := by dsimp [M]; rw [pow_succ']; omega
    have hsm : (s + 1) % M < M := Nat.mod_lt _ hM_pos
    have h1 : (s + 1 + rem) % M = ((s + 1) % M + rem) % M := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl M), ← Nat.add_mod]
    have h2 : ((s + 1) % M + rem) % M = 2 ^ r := by
      dsimp only [rem]
      rw [Nat.add_mod_mod,
        show (s + 1) % M + (2 ^ r + M - (s + 1) % M) = 2 ^ r + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    rw [show s + rem + 1 = s + 1 + rem by omega, h1, h2]
  let q := (s + rem + 1) / M
  have hdecomp : s + rem + 1 = 2 ^ r * (2 * q + 1) := by
    have hdiv := (Nat.div_add_mod (s + rem + 1) M).symm
    rw [hmod] at hdiv
    have hM_eq : M = 2 * 2 ^ r := by dsimp [M]; rw [pow_succ']
    dsimp only [q]
    rw [hM_eq] at hdiv ⊢
    ring_nf at hdiv ⊢; omega
  refine ⟨rem, hrem_lt, ?_⟩
  rw [show s + rem = 2 ^ r * (2 * q + 1) - 1 by omega]
  exact val2_pow2_mul_odd r q

/-- General `m`-symbol 2-automatic Toeplitz ray using digit map `φ : Fin m → Fin 10`. -/
def modToeplitzRay {m : ℕ} (hm : 0 < m) (φ : Fin m → Fin 10) (shift n : ℕ) : ℕ :=
  (φ ⟨(val2 n + shift) % m, Nat.mod_lt _ hm⟩).val

/-- Shift- and phase-closed `m`-symbol Toeplitz ray family. -/
def ModToeplitzFamily {m : ℕ} (hm : 0 < m) (φ : Fin m → Fin 10) (f : ℕ → ℕ) : Prop :=
  ∃ shift s : ℕ, shift < m ∧ f = fun j => modToeplitzRay hm φ shift (s + j)

theorem modToeplitz_rays {m : ℕ} (hm : 0 < m) (φ : Fin m → Fin 10) :
    Rays (ModToeplitzFamily hm φ) where
  nonempty := ⟨fun j => modToeplitzRay hm φ 0 (0 + j), 0, 0, hm, rfl⟩
  decimal := by
    rintro f ⟨shift, s, _, rfl⟩ j
    exact Fin.isLt _
  shift := by
    rintro f ⟨shift, s, hs, rfl⟩ r
    refine ⟨shift, s + r, hs, ?_⟩
    funext j; simp only [Nat.add_assoc]
  inflate := by
    rintro f ⟨shift, s, hs, rfl⟩
    let shift' := (shift + m - 1) % m
    refine ⟨fun j => modToeplitzRay hm φ shift' (2 * s + j),
      ⟨shift', 2 * s, Nat.mod_lt _ hm, rfl⟩, ?_⟩
    intro j
    dsimp only [modToeplitzRay]
    apply congrArg (fun x => (φ x).val)
    apply Fin.ext; dsimp only
    have hidx : 2 * s + (2 * j + 1) = 2 * (s + j) + 1 := by omega
    rw [hidx, val2_odd]
    dsimp only [shift']
    rw [Nat.add_mod_mod]
    have hadd : 1 + val2 (s + j) + (shift + m - 1) = (val2 (s + j) + shift) + m := by omega
    rw [hadd, Nat.add_mod_right]

/-- When `m ≥ 2` and `φ : Fin m → Fin 10` is injective, `modToeplitzRay hm φ shift`
never contains four consecutive equal digits. -/
theorem modToeplitz_no_run_four {m : ℕ} (hm : 2 ≤ m) {φ : Fin m → Fin 10}
    (hinj : Function.Injective φ) (shift t : ℕ) :
    ¬(modToeplitzRay (by omega) φ shift t = modToeplitzRay (by omega) φ shift (t + 1) ∧
      modToeplitzRay (by omega) φ shift t = modToeplitzRay (by omega) φ shift (t + 2) ∧
      modToeplitzRay (by omega) φ shift t = modToeplitzRay (by omega) φ shift (t + 3)) := by
  intro ⟨h1, h2, h3⟩
  have hval4 : ∀ j : ℕ, val2 (4 * j + 1) = 1 := fun j => by
    rw [show 4 * j + 1 = 2 * (2 * j) + 1 by omega, val2_odd, val2_even]
  have hdiff : ∃ r₁ r₂ : ℕ, r₁ < 4 ∧ r₂ < 4 ∧
      val2 (t + r₁) = 0 ∧ val2 (t + r₂) = 1 := by
    have hm4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hm4 with h | h | h | h
    · exact ⟨0, 1, by omega, by omega, by rw [show t + 0 = 2 * (t / 2) by omega, val2_even],
        by rw [show t + 1 = 4 * (t / 4) + 1 by omega, hval4]⟩
    · exact ⟨1, 0, by omega, by omega, by rw [show t + 1 = 2 * (t / 2 + 1) by omega, val2_even],
        by rw [show t + 0 = 4 * (t / 4) + 1 by omega, hval4]⟩
    · exact ⟨0, 3, by omega, by omega, by rw [show t + 0 = 2 * (t / 2) by omega, val2_even],
        by rw [show t + 3 = 4 * (t / 4 + 1) + 1 by omega, hval4]⟩
    · exact ⟨1, 2, by omega, by omega, by rw [show t + 1 = 2 * (t / 2 + 1) by omega, val2_even],
        by rw [show t + 2 = 4 * (t / 4 + 1) + 1 by omega, hval4]⟩
  obtain ⟨r₁, r₂, hr₁, hr₂, hv0, hv1⟩ := hdiff
  have heq_r : ∀ r < 4, modToeplitzRay (by omega) φ shift (t + r) =
      modToeplitzRay (by omega) φ shift t := by
    intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  have hsame : modToeplitzRay (by omega) φ shift (t + r₁) =
      modToeplitzRay (by omega) φ shift (t + r₂) :=
    (heq_r r₁ hr₁).trans (heq_r r₂ hr₂).symm
  unfold modToeplitzRay at hsame
  simp only [hv0, hv1] at hsame
  have hfin : (⟨(0 + shift) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
      ⟨(1 + shift) % m, Nat.mod_lt _ (by omega)⟩ :=
    hinj (Fin.ext hsame)
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  let r := shift % m
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hmod1 : (1 + shift) % m = (1 + r) % m := (Nat.add_mod_mod 1 shift m).symm
  rw [Nat.zero_add, hmod1] at hval
  change r = (1 + r) % m at hval
  by_cases hlast : 1 + r < m
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · rw [show 1 + r = m by omega, Nat.mod_self] at hval; omega

/-- Linear factor complexity of `ModToeplitzFamily hm φ`: for every `h ≥ 1`, at most
`2 * m^2 * h` distinct length-`h` blocks occur across all shifts `s` and phase shifts `< m`. -/
theorem modToeplitz_factor_card_le {m h : ℕ} (hm : 0 < m) (φ : Fin m → Fin 10) (hh : 1 ≤ h) :
    let factors : Finset (Fin h → Fin 10) :=
      Finset.univ.filter fun u => ∃ shift s : ℕ, shift < m ∧
        ∀ j : Fin h, (u j).val = modToeplitzRay hm φ shift (s + j.val)
    factors.card ≤ 2 * m ^ 2 * h := by
  intro factors
  let k := Nat.log 2 h + 1
  have hk_gt : h < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  have hk_le : 2 ^ k ≤ 2 * h := by
    have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
    dsimp [k]; rw [pow_succ']; omega
  let mk (p : Fin m × Fin (2 ^ k) × Fin m) : Fin h → Fin 10 := fun j =>
    let vp := if (p.2.1.val + j.val) % 2 ^ k = 2 ^ k - 1 then p.2.2.val
              else val2 ((p.2.1.val + j.val) % 2 ^ k)
    φ ⟨(vp + p.1.val) % m, Nat.mod_lt _ hm⟩
  have hsub : factors ⊆ Finset.univ.image mk := by
    intro u hu
    obtain ⟨shift, s, hshift, hEq⟩ := (Finset.mem_filter.mp hu).2
    let r := s % 2 ^ k
    let jstar := (2 ^ k - 1 + (2 ^ k - r)) % 2 ^ k
    let remv := if jstar < h then val2 (s + jstar) % m else 0
    have hrem_lt : remv < m := by
      dsimp [remv]; split
      · exact Nat.mod_lt _ hm
      · exact hm
    refine Finset.mem_image.mpr ⟨(⟨shift, hshift⟩, ⟨r, Nat.mod_lt _ (by positivity)⟩, ⟨remv, hrem_lt⟩),
      Finset.mem_univ _, ?_⟩
    funext j; apply Fin.ext
    rw [hEq j]
    dsimp only [mk, modToeplitzRay]
    congr 1; apply Fin.ext
    have hmod_eq : (r + j.val) % 2 ^ k = (s + j.val) % 2 ^ k := by
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]
    by_cases hcrit : (s + j.val) % 2 ^ k = 2 ^ k - 1
    · rw [if_pos hcrit]
      have hj_eq : j.val = jstar := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        have hr_lt : r < 2 ^ k := Nat.mod_lt _ (by positivity)
        have hsum : (r + j.val) % 2 ^ k = 2 ^ k - 1 := hmod_eq.trans hcrit
        have hj_lt : j.val < 2 ^ k := lt_trans j.isLt hk_gt
        have h1 : jstar = 2 ^ k - 1 - r := by
          dsimp [jstar]
          rw [show 2 ^ k - 1 + (2 ^ k - r) = (2 ^ k - 1 - r) + 2 ^ k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_cases hlt : r + j.val < 2 ^ k
        · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
        · have : (r + j.val) % 2 ^ k = r + j.val - 2 ^ k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have hrem_eq : remv = val2 (s + j.val) % m := by
        dsimp [remv]; rw [← hj_eq, if_pos j.isLt]
      apply congrArg (fun x => (φ x).val)
      apply Fin.ext; dsimp only
      rw [hrem_eq, Nat.mod_add_mod]
    · rw [if_neg hcrit, ← val2_mod_pow2 k (s + j.val) hcrit]
  calc factors.card
      ≤ (Finset.univ.image mk).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m × Fin (2 ^ k) × Fin m)).card := Finset.card_image_le
    _ = m ^ 2 * 2 ^ k := by simp; ring
    _ ≤ m ^ 2 * (2 * h) := Nat.mul_le_mul_left _ hk_le
    _ = 2 * m ^ 2 * h := by ring

/-- Unconditional all-10-digit exponential aperiodic family: for every `d ≥ 1`, there exist
`shift < 10`, `s : ℕ`, and `par < 2` such that at least `9 * 10^(d - 1)` distinct attained
positive integers `< 10^(2d + 1)` have their forced half `(word m)[2j + par]` equal to the
aperiodic 10-symbol Toeplitz ray `(val2 (s + j) + shift) % 10`, which has no run of 4 equal
digits and (for `d ≥ 1024`) contains EVERY single decimal digit `0, 1, ..., 9`. -/
theorem all_ten_digits_exp_aperiodic_attained {d : ℕ} (hd : 1 ≤ d) :
    ∃ shift s par : ℕ, shift < 10 ∧ par < 2 ∧
      (∀ t : ℕ, ¬(modToeplitzRay (by decide : 0 < 10) id shift t =
                    modToeplitzRay (by decide : 0 < 10) id shift (t + 1) ∧
                  modToeplitzRay (by decide : 0 < 10) id shift t =
                    modToeplitzRay (by decide : 0 < 10) id shift (t + 2) ∧
                  modToeplitzRay (by decide : 0 < 10) id shift t =
                    modToeplitzRay (by decide : 0 < 10) id shift (t + 3))) ∧
      (1024 ≤ d → ∀ dig < 10, ∃ j < d,
        modToeplitzRay (by decide : 0 < 10) id shift (s + j) = dig) ∧
      9 * 10 ^ (d - 1) ≤
        ((Finset.range (10 ^ (2 * d + 1))).filter fun m =>
          1 ≤ m ∧ (word m).length = 2 * d + (1 - par) ∧
          (∀ j < d, (word m).getD (2 * j + par) 0 =
            modToeplitzRay (by decide : 0 < 10) id shift (s + j)) ∧
          ∃ i ≥ 1, a i = m).card := by
  obtain ⟨f, ⟨shift, s, hshift, rfl⟩, par, hpar, hcard⟩ :=
    rays_half_free_card (modToeplitz_rays (by decide : 0 < 10) id) hd
  refine ⟨shift, s, par, hshift, hpar,
    fun t => modToeplitz_no_run_four (by decide : 2 ≤ 10) Function.injective_id shift t,
    ?_, hcard⟩
  intro hd1024 dig hdig
  let r := (dig + 10 - shift) % 10
  have hr_lt : r < 10 := Nat.mod_lt _ (by decide)
  obtain ⟨j, hj_lt, hj_val⟩ := val2_surjective_window r s
  have hj_d : j < d := by
    have hpow : 2 ^ (r + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h210 : 2 ^ 10 = 1024 := by norm_num
    omega
  refine ⟨j, hj_d, ?_⟩
  unfold modToeplitzRay
  simp only [id_eq, hj_val]
  dsimp [r]
  omega

/-! ## 3. Global alternating pairs and 5-digit parity pigeonhole -/

/-- For any two distinct nonzero digits `a, b ∈ {1..9}`, either the `d`-digit alternating
integer `a b a b ...` appears in OEIS A303462 for EVERY `d ≥ 1`, OR the `d`-digit alternating
integer `b a b a ...` appears in OEIS A303462 for EVERY `d ≥ 1`. -/
theorem alternating_pair_attained {d₁ d₂ : ℕ}
    (h₁ : 1 ≤ d₁) (h₁' : d₁ < 10) (h₂ : 1 ≤ d₂) (h₂' : d₂ < 10) :
    (∀ len ≥ 1, ∃ i ≥ 1,
      word (a i) = (List.range len).map fun t => if t % 2 = 0 then d₁ else d₂) ∨
    (∀ len ≥ 1, ∃ i ≥ 1,
      word (a i) = (List.range len).map fun t => if t % 2 = 0 then d₂ else d₁) := by
  have mkAlt (x y len : ℕ) (hx1 : 1 ≤ x) (hx9 : x < 10) (hy9 : y < 10) (hlen : 1 ≤ len) :
      ∃ m : ℕ, 1 ≤ m ∧ word m = (List.range len).map fun t => if t % 2 = 0 then x else y := by
    let L := (List.range len).map fun t => if t % 2 = 0 then x else y
    have hcons : L = x :: (List.range (len - 1)).map fun t => if (t + 1) % 2 = 0 then x else y := by
      dsimp [L]
      have hl : len = (len - 1) + 1 := by omega
      conv_lhs => rw [hl, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
    have hbound : ∀ v ∈ L, v < 10 := by
      intro v hv; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv; split <;> assumption
    obtain ⟨m, hmp, hwm⟩ := encode (d := x)
      (r := (List.range (len - 1)).map fun t => if (t + 1) % 2 = 0 then x else y)
      (by omega) (by rw [← hcons]; exact hbound)
    exact ⟨m, hmp, hwm.trans hcons.symm⟩
  rcases either_even_or_odd_const_attained h₁ h₁' with hE1 | hO1
  · left; intro len hlen
    obtain ⟨m, hmp, hwm⟩ := mkAlt d₁ d₂ len h₁ h₁' h₂' hlen
    obtain ⟨i, hi, heq⟩ := hE1 m hmp (fun t ht he => by
      rw [hwm] at ht ⊢; rw [List.getD_eq_getElem _ _ ht]; simp [he])
    exact ⟨i, hi, by rw [heq, hwm]⟩
  · rcases either_even_or_odd_const_attained h₂ h₂' with hE2 | hO2
    · right; intro len hlen
      obtain ⟨m, hmp, hwm⟩ := mkAlt d₂ d₁ len h₂ h₂' h₁' hlen
      obtain ⟨i, hi, heq⟩ := hE2 m hmp (fun t ht he => by
        rw [hwm] at ht ⊢; rw [List.getD_eq_getElem _ _ ht]; simp [he])
      exact ⟨i, hi, by rw [heq, hwm]⟩
    · left; intro len hlen
      obtain ⟨m, hmp, hwm⟩ := mkAlt d₁ d₂ len h₁ h₁' h₂' hlen
      obtain ⟨i, hi, heq⟩ := hO2 m hmp (fun t ht ho => by
        rw [hwm] at ht ⊢; rw [List.getD_eq_getElem _ _ ht]; simp [show t % 2 ≠ 0 by omega])
      exact ⟨i, hi, by rw [heq, hwm]⟩

/-- Pigeonhole parity theorem on the 9 nonzero decimal digits `{1..9}`: there exists a subset
`S ⊆ {1..9}` of size at least `5` and a single parity `par ∈ {0, 1}` such that for EVERY
`c ∈ S`, EVERY positive integer whose digits at indices `t % 2 = par` all equal `c` appears
unconditionally in OEIS A303462. -/
theorem five_digits_same_parity_attained :
    ∃ par : ℕ, par < 2 ∧ ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 9 ∧ 5 ≤ S.card ∧
      ∀ c ∈ S, ∀ m : ℕ, 1 ≤ m →
        (∀ t < (word m).length, t % 2 = par → (word m).getD t 0 = c) →
        ∃ i ≥ 1, a i = m := by
  let D9 := Finset.Icc 1 9
  let SE := D9.filter fun c => ∀ m : ℕ, 1 ≤ m →
    (∀ t < (word m).length, t % 2 = 0 → (word m).getD t 0 = c) → ∃ i ≥ 1, a i = m
  let SO := D9.filter fun c => ∀ m : ℕ, 1 ≤ m →
    (∀ t < (word m).length, t % 2 = 1 → (word m).getD t 0 = c) → ∃ i ≥ 1, a i = m
  have hcov : D9 ⊆ SE ∪ SO := by
    intro c hc
    have hmem := Finset.mem_Icc.mp hc
    rcases either_even_or_odd_const_attained hmem.1 (by omega) with hE | hO
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hO⟩)
  have hsum : 9 ≤ SE.card + SO.card := by
    have h9 : D9.card = 9 := by decide
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le SE SO)
    omega
  by_cases hE5 : 5 ≤ SE.card
  · exact ⟨0, by decide, SE, Finset.filter_subset _ _, hE5, fun c hc => (Finset.mem_filter.mp hc).2⟩
  · exact ⟨1, by decide, SO, Finset.filter_subset _ _, by omega, fun c hc => (Finset.mem_filter.mp hc).2⟩

end
end Suffix303
#print axioms Suffix303.rays_half_free_attained
#print axioms Suffix303.rays_half_free_card
#print axioms Suffix303.val2_surjective_window
#print axioms Suffix303.modToeplitz_rays
#print axioms Suffix303.modToeplitz_no_run_four
#print axioms Suffix303.modToeplitz_factor_card_le
#print axioms Suffix303.all_ten_digits_exp_aperiodic_attained
#print axioms Suffix303.alternating_pair_attained
#print axioms Suffix303.five_digits_same_parity_attained
