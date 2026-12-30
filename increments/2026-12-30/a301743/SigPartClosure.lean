import HarmonicLogDensity

/-!
# Exact `sigPart`–`postSeedPref` bijection, power-of-10 orbit cone collapse,
and cofinite / upper-`9/10`-density `sigPart` permutation closures on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Connects the significant-part sequence `sigPart (a i)` directly to `postSeedPref a`,
decimal cones, and the full OEIS A301743 permutation conjecture:

1. **Power-of-10 orbit exposure and exact `sigPart`–`postSeedPref` bijection
   (`D_mul_pow10`, `sigPart_mul_pow10_eq`, `postSeedPref_implies_exists_pow10_mul_in_range`,
    `postSeedPref_nz_implies_mem_sigPart`, `postSeed_sigPart_implies_postSeedPref`,
    `missing_pow10_orbit_forbids_prefix_cone`, `missing_k_pow10_orbit_uniquely_collapses_cone`)**:
   - On OEIS A301743 (`IsLexEarliest a`), EVERY positive post-seed prefix `p > 0` MUST satisfy
     `∃ t j, a j = p * 10 ^ t`!
   - Consequently, for EVERY `p > 0` with `p % 10 ≠ 0`:
     `postSeedPref a p → ∃ j, sigPart (a j) = p`, and conversely
     `(∃ j ≥ 12, sigPart (a j) = p) → postSeedPref a p`.
   - If `p, 10*p, ..., 10^(k-1)*p` all never occur in `Set.range a`, then out of all `10^k`
     extensions `p * 10^k + r` (`r < 10^k`), AT MOST ONE (`r = 0`) can occur in `postSeedPref a`!

2. **Exact counting sandwiches and cofinite / upper-`9/10`-density `sigPart` permutation closures
   (`nzPrefSet_le_sigBelow_le_add_seed`, `prefSet_le_sigBelow_add_prev`,
    `nine_mul_missing_prev_le_missing_nzPref`,
    `sigPart_cofinite_surjective_implies_permutation`,
    `sigPart_surjective_iff_permutation`,
    `upper_sigPart_density_nine_tenths_implies_permutation`)**:
   - Letting `sigBelow a n := (Finset.range (10 ^ n)).filter (fun p => ∃ i, sigPart (a i) = p)`
     and `nzPrefSet P n := (prefSet P n).filter (fun p => p % 10 ≠ 0)`:
     `|nzPrefSet (postSeedPref a) n| ≤ |sigBelow a n| ≤ |nzPrefSet (postSeedPref a) n| + 12`
     and `|prefSet (postSeedPref a) n| ≤ |sigBelow a n| + |prefSet (postSeedPref a) (n - 1)|`.
   - **Cofinite `sigPart` surjectivity (`∃ N0, ∀ p ≥ N0, p % 10 ≠ 0 → ∃ i, sigPart (a i) = p`)**
     already forces OEIS A301743 to be a **full permutation of `ℕ+`** (hitting every small `m`
     and every multiple of `10`)!
   - **Upper `sigPart` density `9/10`** along even a single subsequence (`∀ L > 0, ∃ n ≥ L,
     L * (9 * 10^(n - 1) - |sigBelow a n|) ≤ 10^n`) already forces OEIS A301743 to be a
     **full permutation of `ℕ+`**!

3. **Grand `sigPart`-density equivalences and closures
   (`pos_upper_sigPart_density_iff_pos_lower_prefix_density`,
    `pos_lower_sigPart_density_iff_pos_lower_prefix_density`,
    `pos_upper_sigPart_density_iff_pos_lower_sigPart_density`,
    `pos_upper_sigPart_density_implies_disjunctive_and_runs`,
    `pos_upper_sigPart_density_and_S0_implies_permutation`,
    `pos_upper_sigPart_density_and_S1_implies_permutation`)**:
   - Positive upper `sigPart` density ↔ positive lower `sigPart` density ↔ positive lower
     prefix density ↔ positive upper/lower natural & logarithmic density ↔ summable `|R n| / |A n|`.
   - Positive upper `sigPart` density alone forces disjunctivity, unbounded `v10`, unbounded
     `maxNineRun`, and universal modular non-constancy; combined with `S0 = o(A)` or `S1 = o(A)`,
     it proves OEIS A301743 is a permutation of `ℕ+`.
-/

namespace Sum301.SigPartClosure
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.Lookahead Sum301.UnboundedSig
open Sum301.StuckTransfer Sum301.PrefixDensityClosure Sum301.TailWordAvoidance
open Sum301.AltSumCarryParity Sum301.PrefixTreeKraft Sum301.TermDensityDichotomy
open Sum301.CesaroDensityBridge Sum301.HarmonicLogDensity
open scoped Classical

/-- Significant parts `sigPart (a i)` lying below `10^n`. -/
noncomputable def sigBelow (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun p => ∃ i, sigPart (a i) = p)

/-- Post-seed (or general) prefixes below `10^n` not divisible by `10`. -/
noncomputable def nzPrefSet (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (prefSet P n).filter (fun p => p % 10 ≠ 0)

private theorem postSeedPref_zero_spc (a : ℕ → ℕ) : postSeedPref a 0 :=
  ⟨12, le_rfl, by simp⟩

private theorem postSeedPref_div_spc (a : ℕ → ℕ) :
    ∀ x, postSeedPref a x → postSeedPref a (x / 10) := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hx
  obtain ⟨j, hj, hpre⟩ := hx
  have hcons : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
    have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (Nat.mod_lt x (by decide))
      (by
        by_cases hm : x % 10 = 0
        · right; omega
        · left; exact hm)
    rwa [Nat.mod_add_div] at eq
  refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
  rw [hcons, List.reverse_cons]
  exact ⟨_, rfl⟩

private theorem postSeedPref_div_pow_spc (a : ℕ → ℕ) :
    ∀ k x, postSeedPref a x → postSeedPref a (x / 10 ^ k) := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact postSeedPref_div_spc a _ (ih x hx)

private theorem split_zero_prefix_or_all_zero (l : List ℕ) :
    l = List.replicate l.length 0 ∨
      ∃ t d v, d ≠ 0 ∧ l = List.replicate t 0 ++ d :: v := by
  induction l with
  | nil => exact Or.inl rfl
  | cons c s ih =>
    by_cases hc : c = 0
    · subst hc
      rcases ih with hs | ⟨t, d, v, hd, hs⟩
      · left
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (0 :: ·) hs
      · right
        refine ⟨t + 1, d, v, hd, ?_⟩
        rw [List.replicate_succ, List.cons_append, hs]
    · right
      exact ⟨0, c, s, hc, rfl⟩

private theorem D_injective {x y : ℕ} (h : D x = D y) : x = y := by
  unfold D at h
  have hrev := List.reverse_injective h
  have hx := Nat.ofDigits_digits 10 x
  have hy := Nat.ofDigits_digits 10 y
  rw [← hx, ← hy, hrev]

/-! ### Part 1: Power-of-10 orbit exposure and exact `sigPart`–`postSeedPref` bijection -/

/-- Multiplying a positive integer `p` by `10^t` appends `t` zeroes to `D p`. -/
theorem D_mul_pow10 {p : ℕ} (hp : 0 < p) (t : ℕ) :
    D (p * 10 ^ t) = D p ++ List.replicate t 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp_pos : 0 < p * 10 ^ t := by positivity
    have hstep : p * 10 ^ (t + 1) = 0 + 10 * (p * 10 ^ t) := by rw [pow_succ]; ring
    have hdig := Nat.digits_add 10 (by decide : 1 < 10) 0 (p * 10 ^ t)
      (by decide) (Or.inr hp_pos.ne')
    rw [← hstep] at hdig
    unfold D at ih ⊢
    rw [hdig, List.reverse_cons, ih, List.append_assoc, List.replicate_succ']

/-- For `p > 0` with `p % 10 ≠ 0`, `sigPart (p * 10 ^ t) = p`. -/
theorem sigPart_mul_pow10_eq {p : ℕ} (hp : 0 < p) (hmod : p % 10 ≠ 0) (t : ℕ) :
    sigPart (p * 10 ^ t) = p := by
  have hpos : 0 < p * 10 ^ t := by positivity
  have hex := v10_exact hpos
  have hv_ge : t ≤ v10 (p * 10 ^ t) := by
    by_contra! hlt
    have hdvd : 10 ^ t ∣ p * 10 ^ t := dvd_mul_left (10 ^ t) p
    have hpow : 10 ^ (v10 (p * 10 ^ t) + 1) ∣ 10 ^ t := Nat.pow_dvd_pow 10 (by omega)
    exact hex.2 (hpow.trans hdvd)
  have hv_le : v10 (p * 10 ^ t) ≤ t := by
    by_contra! hgt
    have h1 : 10 ^ (t + 1) ∣ 10 ^ v10 (p * 10 ^ t) := Nat.pow_dvd_pow 10 (by omega)
    have h2 : 10 ^ (t + 1) ∣ p * 10 ^ t := h1.trans hex.1
    rcases h2 with ⟨k, hk⟩
    have h3 : (10 * k) * 10 ^ t = p * 10 ^ t := by
      calc (10 * k) * 10 ^ t = 10 ^ (t + 1) * k := by rw [pow_succ']; ring
        _ = p * 10 ^ t := hk.symm
    have h4 : 10 * k = p := Nat.eq_of_mul_eq_mul_right (by positivity) h3
    omega
  have hv_eq : v10 (p * 10 ^ t) = t := le_antisymm hv_le hv_ge
  have hmul := sigPart_mul_pow hpos
  rw [hv_eq, Nat.mul_comm (10 ^ t)] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- **Power-of-10 orbit exposure**:
on OEIS A301743, EVERY positive post-seed prefix `p > 0` has an actual power-of-10 multiple
`p * 10 ^ t` in `Set.range a`! -/
theorem postSeedPref_implies_exists_pow10_mul_in_range {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p : ℕ} (hp : 0 < p) (hpost : postSeedPref a p) :
    ∃ t j, a j = p * 10 ^ t := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut := Inventory.guards ha hv
  obtain ⟨n, hn12, suf, hsuf⟩ := hpost
  change D p ++ suf = D (a n) at hsuf
  rcases split_zero_prefix_or_all_zero suf with hall0 | ⟨t, d, v, hd, hsp⟩
  · refine ⟨suf.length, n, D_injective ?_⟩
    rw [← hsuf, D_mul_pow10 hp, ← hall0]
  · have hfull : D (a n) = D (p * 10 ^ t) ++ d :: v := by
      rw [← hsuf, hsp, D_mul_pow10 hp, List.append_assoc]
    obtain ⟨j, _, hj⟩ := cut n hn12 (p * 10 ^ t) d v (by positivity) hd hfull
    exact ⟨t, j, hj⟩

/-- **Exact `postSeedPref` → `sigPart` map**:
on OEIS A301743, every nonzero-ending post-seed prefix `p` (`p % 10 ≠ 0`) is `sigPart (a j)`
for some `j : ℕ`! -/
theorem postSeedPref_nz_implies_mem_sigPart {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p : ℕ} (hmod : p % 10 ≠ 0) (hpost : postSeedPref a p) :
    ∃ j, sigPart (a j) = p := by
  have hp : 0 < p := by omega
  obtain ⟨t, j, hj⟩ := postSeedPref_implies_exists_pow10_mul_in_range ha hp hpost
  exact ⟨j, by rw [hj, sigPart_mul_pow10_eq hp hmod t]⟩

/-- Converse for all post-seed terms: `sigPart (a j)` is always a post-seed prefix for `j ≥ 12`. -/
theorem postSeed_sigPart_implies_postSeedPref {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    {j : ℕ} (hj : 12 ≤ j) :
    postSeedPref a (sigPart (a j)) := by
  refine ⟨j, hj, List.replicate (v10 (a j)) 0, ?_⟩
  exact (digits_eq_sigPart_append_zeros (hpos j)).symm

/-- If the entire power-of-10 orbit `{p * 10^t : t ∈ ℕ}` misses `Set.range a`, then
`¬ postSeedPref a p` (no post-seed term `a i` ever starts with `D p`). -/
theorem missing_pow10_orbit_forbids_prefix_cone {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p : ℕ} (hp : 0 < p) (hmiss : ∀ t j, a j ≠ p * 10 ^ t) :
    ¬ postSeedPref a p := by
  intro hpost
  obtain ⟨t, j, hj⟩ := postSeedPref_implies_exists_pow10_mul_in_range ha hp hpost
  exact hmiss t j hj

/-- **Finite power-of-10 orbit cone collapse**:
if `p, 10*p, ..., 10^(k-1)*p` all miss `Set.range a`, then out of all `10^k` extensions
`p * 10^k + r` (`r < 10^k`), AT MOST ONE (`r = 0`) can occur in `postSeedPref a`! -/
theorem missing_k_pow10_orbit_uniquely_collapses_cone {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p k : ℕ} (hp : 0 < p) (hmiss : ∀ t < k, ∀ j, a j ≠ p * 10 ^ t)
    {r : ℕ} (hr : r < 10 ^ k) (hpost : postSeedPref a (p * 10 ^ k + r)) :
    r = 0 := by
  by_contra hr0
  have hpos_r : 0 < r := Nat.pos_of_ne_zero hr0
  -- Find the most significant nonzero digit of `r` in `[0, k)`: let `s := (D r).length - 1 < k`,
  -- then `d := (r / 10^s) % 10 ∈ {1..9}`, and `(p * 10^k + r) / 10^s = 10 * (p * 10^(k - 1 - s)) + d`!
  let s := (D r).length - 1
  have hDr_pos : 1 ≤ (D r).length := by
    unfold D; rw [List.length_reverse]
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos_r.ne')
  have hs_lt : s < k := by
    have hle : (D r).length ≤ k := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hr
    dsimp only [s]; omega
  have hr_ge : 10 ^ s ≤ r := by
    have hne : (D r).length ≠ 0 := by omega
    by_contra! hlt
    have hle : (D r).length ≤ s := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hlt
    dsimp only [s] at hle; omega
  have hr_lt : r < 10 ^ (s + 1) := by
    have h : r < 10 ^ (D r).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) r).mp le_rfl
    rwa [show s + 1 = (D r).length by dsimp only [s]; omega]
  let d := r / 10 ^ s
  have hd1 : 1 ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hr_ge)
  have hd10 : d < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_succ']; exact hr_lt)
  let t := k - 1 - s
  have htk : t < k := by dsimp only [t]; omega
  have hdiv_post := postSeedPref_div_pow_spc a s _ hpost
  have hq : (p * 10 ^ k + r) / 10 ^ s = 10 * (p * 10 ^ t) + d := by
    have hpow : 10 ^ k = 10 ^ s * (10 * 10 ^ t) := by
      calc 10 ^ k = 10 ^ (s + (t + 1)) := by congr 1; dsimp only [t]; omega
        _ = 10 ^ s * 10 ^ (t + 1) := pow_add 10 s (t + 1)
        _ = 10 ^ s * (10 * 10 ^ t) := by rw [pow_succ']
    have hrew : p * 10 ^ k + r = r + 10 ^ s * (10 * (p * 10 ^ t)) := by
      rw [hpow]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity)]
    dsimp only [d]; omega
  rw [hq] at hdiv_post
  obtain ⟨j, hj⟩ := guarded_nz_ext_implies_mem_range ha (by positivity) hd1 hd10 hdiv_post
  exact hmiss t htk j hj

/-! ### Part 2: Exact counting sandwiches and cofinite / upper-`9/10`-density `sigPart` closures -/

/-- **Exact `sigBelow` vs `nzPrefSet` sandwich**:
on OEIS A301743, `|nzPrefSet (postSeedPref a) n| ≤ |sigBelow a n| ≤ |nzPrefSet (postSeedPref a) n| + 12`. -/
theorem nzPrefSet_le_sigBelow_le_add_seed {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    (nzPrefSet (postSeedPref a) n).card ≤ (sigBelow a n).card ∧
      (sigBelow a n).card ≤ (nzPrefSet (postSeedPref a) n).card + 12 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  constructor
  · apply Finset.card_le_card
    intro p hp
    simp only [nzPrefSet, prefSet, sigBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1.1, postSeedPref_nz_implies_mem_sigPart ha hp.2 hp.1.2⟩
  · have hsub : sigBelow a n ⊆
        nzPrefSet (postSeedPref a) n ∪ (Finset.range 12).image (fun i => sigPart (a i)) := by
      intro p hp
      obtain ⟨hp_lt, j, hj⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_union]
      by_cases hj12 : j < 12
      · right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj12, hj⟩
      · left
        have hpost := postSeed_sigPart_implies_postSeedPref hv.1 (show 12 ≤ j by omega)
        have hmod := sigPart_mod_ten_ne_zero (hv.1 j)
        rw [hj] at hpost hmod
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_lt, hpost⟩, hmod⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hseed : ((Finset.range 12).image (fun i => sigPart (a i))).card ≤ 12 :=
      Finset.card_image_le.trans (by simp)
    omega

/-- **Lower `sigBelow` coverage of `prefSet`**:
on OEIS A301743, for every `n ≥ 1`,
`|prefSet (postSeedPref a) n| ≤ |sigBelow a n| + |prefSet (postSeedPref a) (n - 1)|`. -/
theorem prefSet_le_sigBelow_add_prev {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 1 ≤ n) :
    (prefSet (postSeedPref a) n).card ≤
      (sigBelow a n).card + (prefSet (postSeedPref a) (n - 1)).card := by
  let ZeroEnd := (prefSet (postSeedPref a) n).filter (fun p => p % 10 = 0)
  have hpart : (ZeroEnd).card + (nzPrefSet (postSeedPref a) n).card =
      (prefSet (postSeedPref a) n).card := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (prefSet (postSeedPref a) n)
      (fun p => p % 10 = 0)
    exact h
  have hzero_le : ZeroEnd.card ≤ (prefSet (postSeedPref a) (n - 1)).card := by
    have hsub : ZeroEnd.image (· / 10) ⊆ prefSet (postSeedPref a) (n - 1) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      simp only [ZeroEnd, prefSet, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hlt : p / 10 < 10 ^ (n - 1) := by
        have h10 : 10 ^ n = 10 * 10 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      exact ⟨hlt, postSeedPref_div_spc a p hp.1.2⟩
    have hinj : Set.InjOn (· / 10) ↑ZeroEnd := by
      intro p1 hp1 p2 hp2 hdiv
      have hm1 : p1 % 10 = 0 := (Finset.mem_filter.mp hp1).2
      have hm2 : p2 % 10 = 0 := (Finset.mem_filter.mp hp2).2
      dsimp only at hdiv
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hnz := (nzPrefSet_le_sigBelow_le_add_seed ha n).1
  omega

/-- Every missing `(n - 1)`-digit prefix eliminates all `9` of its nonzero extensions from `nzPrefSet P n`. -/
theorem nine_mul_missing_prev_le_missing_nzPref (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {n : ℕ} (hn : 1 ≤ n) :
    9 * (10 ^ (n - 1) - (prefSet P (n - 1)).card) ≤
      9 * 10 ^ (n - 1) - (nzPrefSet P n).card := by
  have hA_le : (prefSet P (n - 1)).card ≤ 10 ^ (n - 1) :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hsub : nzPrefSet P n ⊆
      (prefSet P (n - 1) ×ˢ Finset.Ico 1 10).image (fun w : ℕ × ℕ => 10 * w.1 + w.2) := by
    intro p hp
    simp only [nzPrefSet, prefSet, Finset.mem_filter, Finset.mem_range] at hp
    refine Finset.mem_image.mpr ⟨(p / 10, p % 10), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hdiv p hp.1.2⟩
      have h10 : 10 ^ n = 10 * 10 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
    · have hm := Nat.mod_lt p (by decide : 0 < 10)
      exact Finset.mem_Ico.mpr ⟨by omega, hm⟩
    · exact Nat.div_add_mod p 10
  have hcard : (nzPrefSet P n).card ≤ 9 * (prefSet P (n - 1)).card := by
    calc
      (nzPrefSet P n).card
          ≤ ((prefSet P (n - 1) ×ˢ Finset.Ico 1 10).image
              (fun w : ℕ × ℕ => 10 * w.1 + w.2)).card := Finset.card_le_card hsub
      _ ≤ (prefSet P (n - 1) ×ˢ Finset.Ico 1 10).card := Finset.card_image_le
      _ = (prefSet P (n - 1)).card * 9 := by rw [Finset.card_product, Nat.card_Ico]
      _ = 9 * (prefSet P (n - 1)).card := Nat.mul_comm _ _
  have h9sub : 9 * (10 ^ (n - 1) - (prefSet P (n - 1)).card) =
      9 * 10 ^ (n - 1) - 9 * (prefSet P (n - 1)).card := Nat.mul_sub_left_distrib _ _ _
  omega

/-- **CROWN JEWEL #1 — Cofinite `sigPart` surjectivity implies OEIS A301743 is a full permutation of `ℕ+`**:
hitting all sufficiently large integers coprime to `10` as `sigPart (a i)` ALREADY forces
every positive integer `m > 0` (including small `m` and all multiples of `10`) to appear in `a`! -/
theorem sigPart_cofinite_surjective_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N0 : ℕ} (hsurj : ∀ p ≥ N0, p % 10 ≠ 0 → ∃ i, sigPart (a i) = p) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  let k := max N0 1000
  let p := (10 * m + 1) * 10 ^ k + 1
  have hp_ge : N0 ≤ p := by
    have hpow : k ≤ 10 ^ k := (Nat.lt_pow_self (by decide : 1 < 10)).le
    have h1 : 10 * m + 1 ≥ 11 := by omega
    have h2 : N0 ≤ k := le_max_left _ _
    dsimp only [p]; nlinarith
  have hp_mod : p % 10 ≠ 0 := by
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have h10 : 10 ∣ 10 ^ k := dvd_pow_self 10 (by omega)
    rcases h10 with ⟨q, hq⟩
    have hp_eq : p = 10 * ((10 * m + 1) * q) + 1 := by dsimp only [p]; rw [hq]; ring
    omega
  obtain ⟨i, hi⟩ := hsurj p hp_ge hp_mod
  have hi12 : 12 ≤ i := by
    by_contra! hlt
    have hseed : a i < 1000 := by
      have hs := (actual_queue ha).1.1 i (by omega)
      rw [hs]; interval_cases i <;> decide
    have hsig_le : sigPart (a i) ≤ a i := by
      have hmul := sigPart_mul_pow (hv.1 i)
      have hpow : 1 ≤ 10 ^ v10 (a i) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hp_big : 1000 ≤ p := by
      have hpow : k ≤ 10 ^ k := (Nat.lt_pow_self (by decide : 1 < 10)).le
      have h1 : 1000 ≤ k := le_max_right _ _
      dsimp only [p]; nlinarith
    omega
  have hpost_p : postSeedPref a p := by
    have h := postSeed_sigPart_implies_postSeedPref hv.1 hi12
    rwa [hi] at h
  have hpost_m1 : postSeedPref a (10 * m + 1) := by
    have hdiv := postSeedPref_div_pow_spc a k p hpost_p
    have hq : p / 10 ^ k = 10 * m + 1 := by
      dsimp only [p]
      have h1lt : 1 < 10 ^ k := by
        have hk1 : 1 ≤ k := by dsimp only [k]; omega
        calc 1 < 10 ^ 1 := by decide
          _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk1
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1lt, Nat.add_zero]
    rwa [hq] at hdiv
  exact guarded_nz_ext_implies_mem_range ha hm (by decide) (by decide) hpost_m1

/-- **Exact equivalence**: `sigPart` surjectivity onto `{p > 0 : p % 10 ≠ 0}` ↔ A301743 is a permutation of `ℕ+`. -/
theorem sigPart_surjective_iff_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∀ p > 0, p % 10 ≠ 0 → ∃ i, sigPart (a i) = p) ↔
      (Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) := by
  constructor
  · intro hsurj
    exact sigPart_cofinite_surjective_implies_permutation ha (N0 := 1) (fun p hp hmod => hsurj p hp hmod)
  · intro hperm p hp hmod
    obtain ⟨i, hi⟩ := hperm.2.2 p hp
    exact ⟨i, by rw [hi]; simpa using sigPart_mul_pow10_eq hp hmod 0⟩

/-- **CROWN JEWEL #2 — Upper `sigPart` density `9/10` along a single subsequence implies A301743 is a permutation of `ℕ+`**:
if `∀ L > 0, ∃ n ≥ L, L * (9 * 10 ^ (n - 1) - (sigBelow a n).card) ≤ 10 ^ n`, then `a` is a permutation of `ℕ+`. -/
theorem upper_sigPart_density_nine_tenths_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hup : ∀ L > 0, ∃ n ≥ L, L * (9 * 10 ^ (n - 1) - (sigBelow a n).card) ≤ 10 ^ n) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  apply density_one_prefixes_implies_permutation ha
  intro M
  by_contra hno
  obtain ⟨L, hLpos, N1, hN1⟩ :=
    (not_density_one_iff_eventual_pos_missing_density (postSeedPref a) (postSeedPref_div_spc a)).mp
      (fun hall => hno (hall M))
  -- Apply `hup` with `K := max (20 * L) (max (N1 + 2) (240 * L))`:
  let K := max (20 * L) (max (N1 + 2) (240 * L))
  obtain ⟨n, hnK, hKn⟩ := hup K (by dsimp only [K]; omega)
  have hn1 : 1 ≤ n := by dsimp only [K] at hnK; omega
  have hn_pred : N1 ≤ n - 1 := by dsimp only [K] at hnK; omega
  have hmiss_prev := hN1 (n - 1) hn_pred
  have h9 := nine_mul_missing_prev_le_missing_nzPref (postSeedPref a) (postSeedPref_div_spc a) hn1
  have hseed := (nzPrefSet_le_sigBelow_le_add_seed ha n).2
  have hgap : 9 * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card) ≤
      (9 * 10 ^ (n - 1) - (sigBelow a n).card) + 12 := by omega
  have h20L : 20 * L ≤ K := le_max_left _ _
  have h10n : 10 ^ n = 10 * 10 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hK_step : 20 * L * (9 * 10 ^ (n - 1) - (sigBelow a n).card) ≤ 10 ^ n :=
    (Nat.mul_le_mul_right _ h20L).trans hKn
  have hpow_big : 240 * L ≤ 10 ^ n := by
    have h1 : 240 * L ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    exact (h1.trans hnK).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hmul : 20 * L * (9 * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card)) ≤
      20 * L * (9 * 10 ^ (n - 1) - (sigBelow a n).card) + 240 * L := by
    have h := Nat.mul_le_mul_left (20 * L) hgap
    rw [Nat.mul_add] at h
    have h240 : 20 * L * 12 = 240 * L := by ring
    omega
  have h180 : 18 * (10 * (L * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card))) =
      20 * L * (9 * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card)) := by ring
  have h18 : 18 * 10 ^ n < 20 * L * (9 * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card)) := by
    rw [h10n, ← h180]
    have h1 : 10 * 10 ^ (n - 1) < 10 * (L * (10 ^ (n - 1) - (prefSet (postSeedPref a) (n - 1)).card)) :=
      Nat.mul_lt_mul_of_pos_left hmiss_prev (by decide)
    exact Nat.mul_lt_mul_of_pos_left h1 (by decide)
  omega

/-! ### Part 3: Grand `sigPart`-density equivalences and closures -/

/-- **Exact equivalence**: positive UPPER `sigPart` density ↔ positive LOWER prefix density. -/
theorem pos_upper_sigPart_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (sigBelow a n).card) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hup⟩
    have hup_pref : ∃ c' > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c' * (prefSet (postSeedPref a) n).card := by
      refine ⟨2 * c, by omega, fun N => ?_⟩
      obtain ⟨n, hn, hsn⟩ := hup (max N (24 * c))
      refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
      have hseed := (nzPrefSet_le_sigBelow_le_add_seed ha n).2
      have hnz_le : (nzPrefSet (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card :=
        Finset.card_filter_le _ _
      have h24 : 24 * c ≤ 10 ^ n :=
        (show 24 * c ≤ n by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
      have hmul : 2 * c * (sigBelow a n).card ≤ 2 * c * (prefSet (postSeedPref a) n).card + 24 * c := by
        have h := Nat.mul_le_mul_left (2 * c) (show (sigBelow a n).card ≤ (prefSet (postSeedPref a) n).card + 12 by omega)
        rw [Nat.mul_add] at h
        have h24eq : 2 * c * 12 = 24 * c := by ring
        omega
      have h2s : 2 * 10 ^ n ≤ 2 * c * (sigBelow a n).card := by
        have := Nat.mul_le_mul_left 2 hsn
        have h2eq : 2 * (c * (sigBelow a n).card) = 2 * c * (sigBelow a n).card := by ring
        omega
      omega
    exact (pos_upper_density_iff_pos_lower_density (postSeedPref a) (postSeedPref_div_spc a)).mp hup_pref
  · rintro ⟨c, hc, hdens⟩
    have hR := pos_density_implies_R_vanishing (postSeedPref a) (postSeedPref_div_spc a) hdens
    obtain ⟨N0, hN0⟩ := hR 10
    refine ⟨2 * c, by omega, fun N => ?_⟩
    let m := max N N0
    let n := m + 1
    refine ⟨n, by dsimp only [n, m]; omega, ?_⟩
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    have hR_m := hN0 m (le_max_right N N0)
    have hstep := A_succ_add_ten_R_ge (postSeedPref a) m
    have h9 : 9 * (prefSet (postSeedPref a) m).card ≤ (prefSet (postSeedPref a) n).card := by
      dsimp only [n]; omega
    have hcov := prefSet_le_sigBelow_add_prev ha hn1
    have hn_pred : n - 1 = m := Nat.add_sub_cancel m 1
    rw [hn_pred] at hcov
    have hsig_ge : 8 * (prefSet (postSeedPref a) n).card ≤ 9 * (sigBelow a n).card := by omega
    have hAn := hdens n
    have h2 : 8 * 10 ^ n ≤ 8 * c * (prefSet (postSeedPref a) n).card := by
      have h := Nat.mul_le_mul_left 8 hAn
      have heq : 8 * (c * (prefSet (postSeedPref a) n).card) =
          8 * c * (prefSet (postSeedPref a) n).card := by ring
      omega
    have h3 : 8 * c * (prefSet (postSeedPref a) n).card ≤ 9 * c * (sigBelow a n).card := by
      have h := Nat.mul_le_mul_left c hsig_ge
      have hl : c * (8 * (prefSet (postSeedPref a) n).card) =
          8 * c * (prefSet (postSeedPref a) n).card := by ring
      have hr : c * (9 * (sigBelow a n).card) = 9 * c * (sigBelow a n).card := by ring
      omega
    have h16 : 9 * c * (sigBelow a n).card ≤ 8 * (2 * c * (sigBelow a n).card) := by
      have heq : 8 * (2 * c * (sigBelow a n).card) = 16 * c * (sigBelow a n).card := by ring
      have hle : 9 * c ≤ 16 * c := by omega
      have := Nat.mul_le_mul_right (sigBelow a n).card hle
      omega
    omega

/-- **Exact equivalence**: positive LOWER `sigPart` density (`∀ n ≥ 1`) ↔ positive LOWER prefix density. -/
theorem pos_lower_sigPart_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ n ≥ 1, 10 ^ n ≤ c * (sigBelow a n).card) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hlo⟩
    exact (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp
      ⟨c, hc, fun N => ⟨max N 1, le_max_left _ _, hlo _ (le_max_right _ _)⟩⟩
  · rintro ⟨c, hc, hdens⟩
    have hR := pos_density_implies_R_vanishing (postSeedPref a) (postSeedPref_div_spc a) hdens
    obtain ⟨N0, hN0⟩ := hR 10
    have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
    have hsig0 : sigPart (a 0) = 1 := by
      rw [ha0]; simpa using sigPart_mul_pow10_eq (by decide) (by decide) 0
    refine ⟨max (2 * c) (10 ^ (N0 + 1)), by positivity, fun n hn1 => ?_⟩
    by_cases hn : n ≤ N0
    · have h1lt : 1 < 10 ^ n := by
        calc 1 < 10 ^ 1 := by decide
          _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn1
      have hpos : 1 ≤ (sigBelow a n).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1lt, ⟨0, hsig0⟩⟩⟩
      calc
        10 ^ n ≤ 10 ^ (N0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ max (2 * c) (10 ^ (N0 + 1)) := le_max_right _ _
        _ = max (2 * c) (10 ^ (N0 + 1)) * 1 := (Nat.mul_one _).symm
        _ ≤ max (2 * c) (10 ^ (N0 + 1)) * (sigBelow a n).card := Nat.mul_le_mul_left _ hpos
    · let m := n - 1
      have hm_ge : N0 ≤ m := by dsimp only [m]; omega
      have hR_m := hN0 m hm_ge
      have hstep := A_succ_add_ten_R_ge (postSeedPref a) m
      have hmn : m + 1 = n := by dsimp only [m]; omega
      rw [hmn] at hstep
      have h9 : 9 * (prefSet (postSeedPref a) m).card ≤ (prefSet (postSeedPref a) n).card := by omega
      have hcov := prefSet_le_sigBelow_add_prev ha hn1
      change (prefSet (postSeedPref a) n).card ≤ (sigBelow a n).card + (prefSet (postSeedPref a) m).card at hcov
      have hsig_ge : 8 * (prefSet (postSeedPref a) n).card ≤ 9 * (sigBelow a n).card := by omega
      have hAn := hdens n
      have h2 : 8 * 10 ^ n ≤ 8 * c * (prefSet (postSeedPref a) n).card := by
        have h := Nat.mul_le_mul_left 8 hAn
        have heq : 8 * (c * (prefSet (postSeedPref a) n).card) =
            8 * c * (prefSet (postSeedPref a) n).card := by ring
        omega
      have h3 : 8 * c * (prefSet (postSeedPref a) n).card ≤ 9 * c * (sigBelow a n).card := by
        have h := Nat.mul_le_mul_left c hsig_ge
        have hl : c * (8 * (prefSet (postSeedPref a) n).card) =
            8 * c * (prefSet (postSeedPref a) n).card := by ring
        have hr : c * (9 * (sigBelow a n).card) = 9 * c * (sigBelow a n).card := by ring
        omega
      have h2c : 10 ^ n ≤ 2 * c * (sigBelow a n).card := by
        have h16 : 9 * c * (sigBelow a n).card ≤ 8 * (2 * c * (sigBelow a n).card) := by
          have heq : 8 * (2 * c * (sigBelow a n).card) = 16 * c * (sigBelow a n).card := by ring
          have hle : 9 * c ≤ 16 * c := by omega
          have := Nat.mul_le_mul_right (sigBelow a n).card hle
          omega
        omega
      exact h2c.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- **Exact equivalence**: positive UPPER `sigPart` density ↔ positive LOWER `sigPart` density. -/
theorem pos_upper_sigPart_density_iff_pos_lower_sigPart_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (sigBelow a n).card) ↔
      (∃ c > 0, ∀ n ≥ 1, 10 ^ n ≤ c * (sigBelow a n).card) :=
  (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).trans
    (pos_lower_sigPart_density_iff_pos_lower_prefix_density ha).symm

/-- **Positive upper `sigPart` density alone forces disjunctivity, unbounded `v10`,
unbounded `maxNineRun`, and universal modular non-constancy on OEIS A301743**. -/
theorem pos_upper_sigPart_density_implies_disjunctive_and_runs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (sigBelow a n).card) :
    (∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n) ∧
    (∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i) ∧
    (∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i))) ∧
    (∀ q c0 N, 2 ≤ q → ∃ i ≥ N, a i % q ≠ c0 % q) := by
  obtain ⟨c', hc', hdens⟩ :=
    (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact ⟨fun w hw => pos_density_implies_raw_disjunctive hc' hdens hw,
    fun r N => pos_density_implies_v10_unbounded ha hdens r N,
    fun K N => pos_density_implies_maxNineRun_unbounded hdens K N,
    fun q c0 N hq => pos_density_rules_out_eventual_const_mod ha hdens hq N⟩

/-- **Positive upper `sigPart` density + `S0 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem pos_upper_sigPart_density_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (sigBelow a n).card)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S0_implies_permutation ha hdens hS0

/-- **Positive upper `sigPart` density + `S1 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem pos_upper_sigPart_density_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (sigBelow a n).card)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S1_implies_permutation ha hdens hS1

end Sum301.SigPartClosure
