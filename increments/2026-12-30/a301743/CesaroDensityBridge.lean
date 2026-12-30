import TermDensityDichotomy

/-!
# Quadratic Cesàro sum-excess dichotomy, Markov natural-density bridge,
and single-condition Cesàro-`1/2` / `max-(1+o(1))M` permutation closures on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Connects the elementary growth and Cesàro averages of `a n` directly to the sharp missing-term
cone dichotomy (`TermDensityDichotomy`) and the full OEIS A301743 permutation conjecture:

1. **Exact combinatorial sum-excess inequality for injective sequences (`sum_distinct_ge_tri`,
   `cesaro_quadratic_excess_of_missing`, `missUpTo_le_sup_sub`)**:
   - For ANY injective `a : ℕ → ℕ` with `∀ i, 0 < a i` and ANY `M : ℕ`, letting
     `missUpTo a M := (Finset.Icc 1 M).filter (fun x => ∀ i, a i ≠ x)`:
     `M * (M + 1) + 2 * (missUpTo a M).card ^ 2 ≤ 2 * ∑ i ∈ Finset.range M, a i`
     (exact equality achieved when the `k` missing integers are `{M - k + 1, ..., M}`!).
   - Likewise `(missUpTo a ((Finset.range M).sup a)).card + M ≤ (Finset.range M).sup a`.

2. **All-`M` missing-term cone lower bound & 0-or-positive quadratic Cesàro excess dichotomy
   (`missing_term_forces_missUpTo_all_M`, `missing_term_forces_cesaro_excess_all_M`,
    `zero_or_positive_cesaro_excess_dichotomy`, `cesaro_liminf_half_implies_permutation`,
    `max_liminf_one_implies_permutation`, `upper_natural_density_one_implies_permutation`,
    `permutation_iff_natural_density_one`)**:
   - If OEIS A301743 omits EVEN ONE positive integer `m > 0` (`L := (D m).length`), then for
     EVERY `M ≥ 10 ^ (L + 3)` (not just powers of `10`!):
     `9 * M ≤ 10 ^ (L + 2) * (missUpTo a M).card` and
     `(10 ^ (2 * L + 4) + 162) * M ^ 2 ≤ 2 * 10 ^ (2 * L + 4) * ∑ i ∈ Finset.range M, a i`.
   - **Single-condition Cesàro-`1/2` permutation theorem**: if
     `∀ K > 0, ∃ M ≥ K, 2 * K * ∑ i ∈ Finset.range M, a i ≤ (K + 1) * M ^ 2`,
     then OEIS A301743 is a **permutation of `ℕ+`** (ZERO `S0` or prefix-tree hypothesis needed!).
   - **Single-condition tight-`max` permutation theorem**: if
     `∀ K > 0, ∃ M ≥ K, K * (Finset.range M).sup a ≤ (K + 1) * M`,
     then OEIS A301743 is a **permutation of `ℕ+`**.
   - **Exact natural-density-`1` equivalence**: upper natural density `1` along all `M` ↔
     lower natural density `1` along all `M` ↔ permutation of `ℕ+`.

3. **Natural-density equivalences & Markov `O(M^2)` Cesàro / quantile closures
   (`pos_upper_natural_density_iff_pos_upper_term_density`,
    `pos_lower_natural_density_iff_pos_lower_term_density`,
    `pos_upper_natural_density_iff_pos_lower_natural_density`,
    `pos_upper_natural_density_iff_sum_R_div_A_bounded`,
    `quantile_growth_implies_pos_upper_term_density`,
    `markov_cesaro_implies_pos_upper_term_density`,
    `markov_cesaro_implies_pos_lower_natural_density_and_runs`,
    `markov_cesaro_and_S0_implies_permutation`,
    `markov_cesaro_and_S1_implies_permutation`)**:
   - Positive upper natural density along all `M` ↔ positive lower natural density along all `M`
     ↔ positive upper/lower term density along `10^n` ↔ positive lower prefix density ↔
     summable relative right-branching deficit `∑ |R n| / |A n| < ∞`.
   - Quadratic Cesàro bound `∀ N, ∃ M ≥ N, ∑ i < M, a i ≤ C * M ^ 2` along ANY infinite
     subsequence (or even linear quantile growth `|{i < M : a i < C * M}| ≥ M / K`) forces
     positive lower natural density, positive lower prefix density, summable `|R n| / |A n|`,
     raw-stream disjunctivity, unbounded `v10`, unbounded `maxNineRun`, and universal modular
     non-constancy; combined with `S0 = o(A)` or `S1 = o(A)`, it proves A301743 is a permutation.
-/

namespace Sum301.CesaroDensityBridge
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.Lookahead Sum301.StuckTransfer
open Sum301.PrefixDensityClosure Sum301.TailWordAvoidance Sum301.AltSumCarryParity
open Sum301.PrefixTreeKraft Sum301.TermDensityDichotomy
open scoped Classical

/-- Actual terms of `a` in `[1, M]`. -/
noncomputable def hitsUpTo (a : ℕ → ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun x => ∃ i, a i = x)

/-- Missing integers in `[1, M]`: elements of `{1, ..., M}` never hit by `a`. -/
noncomputable def missUpTo (a : ℕ → ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun x => ∀ i, a i ≠ x)

private theorem hitsUpTo_add_missUpTo (a : ℕ → ℕ) (M : ℕ) :
    (hitsUpTo a M).card + (missUpTo a M).card = M := by
  have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.Icc 1 M) (fun x => ∃ i, a i = x)
  have hmiss : (Finset.Icc 1 M).filter (fun x => ¬ ∃ i, a i = x) = missUpTo a M := by
    ext x; simp [missUpTo]
  rw [hmiss, Nat.card_Icc] at h
  change (hitsUpTo a M).card + (missUpTo a M).card = M + 1 - 1 at h
  omega

private theorem lt_ten_pow_D_len_cdb (z : ℕ) : z < 10 ^ (D z).length := by
  simpa only [D, List.length_reverse] using
    (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl

private theorem ten_pow_D_len_pred_le {z : ℕ} (hz : 0 < z) :
    10 ^ ((D z).length - 1) ≤ z := by
  have hne : (D z).length ≠ 0 := by
    unfold D
    rw [List.length_reverse]
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hz.ne') |>.ne'
  by_contra! hlt
  have hle : (D z).length ≤ (D z).length - 1 := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hlt
  omega

/-! ### Part 1: Exact combinatorial sum-excess inequality for injective sequences -/

/-- **Triangular lower bound on the sum of `|S|` distinct natural numbers `≥ a0`**:
`2 * S.card * a0 + S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x`. -/
theorem sum_distinct_ge_tri (S : Finset ℕ) (a0 : ℕ) (hge : ∀ x ∈ S, a0 ≤ x) :
    2 * S.card * a0 + S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  suffices h : ∀ n (T : Finset ℕ) (b : ℕ), T.card = n → (∀ x ∈ T, b ≤ x) →
      2 * n * b + n * (n - 1) ≤ 2 * ∑ x ∈ T, x from h S.card S a0 rfl hge
  intro n
  induction n with
  | zero => intro T b _ _; simp
  | succ n ih =>
    intro T b hcard hb
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.min' hne
    have hm : m ∈ T := Finset.min'_mem T hne
    have hbm : b ≤ m := hb m hm
    let T' := T.erase m
    have hcard' : T'.card = n := by
      dsimp only [T']
      rw [Finset.card_erase_of_mem hm, hcard]
      omega
    have hb' : ∀ x ∈ T', b + 1 ≤ x := by
      intro x hx
      obtain ⟨hne_xm, hxT⟩ := Finset.mem_erase.mp hx
      have hle : m ≤ x := Finset.min'_le T x hxT
      omega
    have hih := ih T' (b + 1) hcard' hb'
    have hsum : ∑ x ∈ T, x = m + ∑ x ∈ T', x := (Finset.add_sum_erase T id hm).symm
    have halg : 2 * (n + 1) * b + (n + 1) * n = 2 * b + (2 * n * (b + 1) + n * (n - 1)) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub, hsum, halg]
    omega

/-- **Exact quadratic Cesàro sum-excess inequality for any injective sequence of positive integers**:
`M * (M + 1) + 2 * (missUpTo a M).card ^ 2 ≤ 2 * ∑ i ∈ Finset.range M, a i`. -/
theorem cesaro_quadratic_excess_of_missing {a : ℕ → ℕ}
    (hinj : Function.Injective a) (hpos : ∀ i, 0 < a i) (M : ℕ) :
    M * (M + 1) + 2 * (missUpTo a M).card ^ 2 ≤ 2 * ∑ i ∈ Finset.range M, a i := by
  let In := (Finset.range M).filter (fun i => a i ≤ M)
  let Out := (Finset.range M).filter (fun i => M < a i)
  have hpart_card : In.card + Out.card = M := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.range M) (fun i => a i ≤ M)
    have hout : (Finset.range M).filter (fun i => ¬ a i ≤ M) = Out := by
      ext i; simp [Out]
    rw [hout, Finset.card_range] at h
    exact h
  have hpart_sum : ∑ i ∈ Finset.range M, a i = (∑ i ∈ In, a i) + ∑ i ∈ Out, a i := by
    have hunion : In ∪ Out = Finset.range M := by
      ext i; simp only [In, Out, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint In Out := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [In, Out, Finset.mem_filter] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hIn_sub : In.image a ⊆ hitsUpTo a M := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hle : a i ≤ M := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos i, hle⟩, ⟨i, rfl⟩⟩
  have hIn_card : In.card ≤ (hitsUpTo a M).card := by
    rw [← Finset.card_image_of_injective In hinj]
    exact Finset.card_le_card hIn_sub
  have hmiss_le_Out : (missUpTo a M).card ≤ Out.card := by
    have hhm := hitsUpTo_add_missUpTo a M
    omega
  have hsum_In : In.card * (In.card + 1) ≤ 2 * ∑ i ∈ In, a i := by
    have htri := sum_distinct_ge_tri (In.image a) 1 (fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpos i)
    rw [Finset.card_image_of_injective In hinj, Finset.sum_image (fun x _ y _ h => hinj h)] at htri
    have heq : 2 * In.card * 1 + In.card * (In.card - 1) = In.card * (In.card + 1) := by
      cases hc : In.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [heq] at htri
    exact htri
  have hsum_Out : 2 * Out.card * M + Out.card * (Out.card + 1) ≤ 2 * ∑ i ∈ Out, a i := by
    have htri := sum_distinct_ge_tri (Out.image a) (M + 1) (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hgt : M < a i := (Finset.mem_filter.mp hi).2
      omega)
    rw [Finset.card_image_of_injective Out hinj, Finset.sum_image (fun x _ y _ h => hinj h)] at htri
    have heq : 2 * Out.card * (M + 1) + Out.card * (Out.card - 1) =
        2 * Out.card * M + Out.card * (Out.card + 1) := by
      cases hc : Out.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [heq] at htri
    exact htri
  have hid : In.card * (In.card + 1) + (2 * Out.card * M + Out.card * (Out.card + 1)) =
      M * (M + 1) + 2 * Out.card ^ 2 := by
    rw [← hpart_card]
    ring
  have hsq : (missUpTo a M).card ^ 2 ≤ Out.card ^ 2 := Nat.pow_le_pow_left hmiss_le_Out 2
  have htot := Nat.add_le_add hsum_In hsum_Out
  rw [hid] at htot
  rw [hpart_sum, Nat.mul_add 2]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsq) (M * (M + 1))).trans htot

/-- For any injective `a : ℕ → ℕ+`, the number of missing integers below `sup_{i < M} a i`
is at most `(sup_{i < M} a i) - M`. -/
theorem missUpTo_le_sup_sub {a : ℕ → ℕ} (hinj : Function.Injective a) (hpos : ∀ i, 0 < a i)
    (M : ℕ) :
    (missUpTo a ((Finset.range M).sup a)).card + M ≤ (Finset.range M).sup a := by
  let S := (Finset.range M).sup a
  have hsub : (Finset.range M).image a ⊆ hitsUpTo a S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hle : a i ≤ S := Finset.le_sup (f := a) hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos i, hle⟩, ⟨i, rfl⟩⟩
  have hcard : M ≤ (hitsUpTo a S).card := by
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ = ((Finset.range M).image a).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (hitsUpTo a S).card := Finset.card_le_card hsub
  have hhm := hitsUpTo_add_missUpTo a S
  dsimp only [S] at *
  omega

/-! ### Part 2: All-`M` missing-term cone bound, Cesàro excess dichotomy, and single-condition closures -/

/-- **All-`M` missing-term cone bound**:
if `m > 0` is omitted from OEIS A301743, then for EVERY `M ≥ 10 ^ ((D m).length + 3)`,
`9 * M ≤ 10 ^ ((D m).length + 2) * (missUpTo a M).card`. -/
theorem missing_term_forces_missUpTo_all_M {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {M : ℕ}
    (hM : 10 ^ ((D m).length + 3) ≤ M) :
    9 * M ≤ 10 ^ ((D m).length + 2) * (missUpTo a M).card := by
  let L := (D m).length
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let n := (D M).length - 1
  have hn_pow_le : 10 ^ n ≤ M := ten_pow_D_len_pred_le hMpos
  have hM_lt : M < 10 ^ (n + 1) := by
    have hDpos : 1 ≤ (D M).length := by
      unfold D; rw [List.length_reverse]
      exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hMpos.ne')
    have h := lt_ten_pow_D_len_cdb M
    rwa [show n + 1 = (D M).length by dsimp only [n]; omega]
  have hn_ge : L + 3 ≤ n := by
    by_contra! hlt
    have h1 : 10 ^ (n + 1) ≤ 10 ^ (L + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [L] at h1
    omega
  let k := n - L - 1
  have hk2 : 2 ≤ k := by dsimp only [k, L]; omega
  let S := Finset.Ico 1 10 ×ˢ Finset.range (10 ^ k)
  let Cone := S.image (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2)
  have hsub : Cone ⊆ missUpTo a M := by
    intro y hy
    obtain ⟨⟨d, r⟩, hdr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hd, hr⟩ := Finset.mem_product.mp hdr
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd10 : d < 10 := (Finset.mem_Ico.mp hd).2
    have hr_lt : r < 10 ^ k := Finset.mem_range.mp hr
    have hm_lt : m < 10 ^ L := lt_ten_pow_D_len_cdb m
    have hmd_lt : 10 * m + d < 10 ^ (L + 1) := by rw [pow_succ']; omega
    have hy_lt : (10 * m + d) * 10 ^ k + r < 10 ^ n := by
      have h1 : (10 * m + d) * 10 ^ k + r < (10 * m + d + 1) * 10 ^ k := by nlinarith
      have h2 : (10 * m + d + 1) * 10 ^ k ≤ 10 ^ (L + 1) * 10 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 10 ^ (L + 1) * 10 ^ k = 10 ^ n := by
        rw [← pow_add, show L + 1 + k = n by dsimp only [k, L]; omega]
      omega
    have hy_pos : 1 ≤ (10 * m + d) * 10 ^ k + r := by
      have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, by dsimp only; omega⟩,
      missing_term_forbids_cone_range ha hm hmiss hd1 hd10 hk2 hr_lt⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2) ↑S := by
    intro p1 hp1 p2 hp2 heq
    have hr1 : p1.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hr2 : p2.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    have hrem : p1.2 = p2.2 := by
      have h1 := congrArg (· % 10 ^ k) heq
      rw [Nat.mul_comm _ (10 ^ k), Nat.mul_comm _ (10 ^ k),
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    have hquot : 10 * m + p1.1 = 10 * m + p2.1 := by
      have hpos : 0 < 10 ^ k := by positivity
      have h1 : (10 * m + p1.1) * 10 ^ k = (10 * m + p2.1) * 10 ^ k := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    exact Prod.ext (by omega) hrem
  have hcard : 9 * 10 ^ k ≤ (missUpTo a M).card := by
    have hle := Finset.card_le_card hsub
    dsimp only [Cone] at hle
    rw [Finset.card_image_of_injOn hinj] at hle
    dsimp only [S] at hle
    rw [Finset.card_product, Nat.card_Ico, Finset.card_range] at hle
    exact hle
  have hmul := Nat.mul_le_mul_left (10 ^ (L + 2)) hcard
  have hlhs : 10 ^ (L + 2) * (9 * 10 ^ k) = 9 * 10 ^ (n + 1) := by
    calc
      10 ^ (L + 2) * (9 * 10 ^ k) = 9 * (10 ^ (L + 2) * 10 ^ k) := by ring
      _ = 9 * 10 ^ (n + 1) := by rw [← pow_add, show L + 2 + k = n + 1 by dsimp only [k, L]; omega]
  rw [hlhs] at hmul
  dsimp only [L] at hmul
  omega

/-- **All-`M` quadratic Cesàro excess from a single omitted integer**:
if `m > 0` is omitted from OEIS A301743 (`L := (D m).length`), then for EVERY `M ≥ 10 ^ (L + 3)`:
`(10 ^ (2 * L + 4) + 162) * M ^ 2 ≤ 2 * 10 ^ (2 * L + 4) * ∑ i ∈ Finset.range M, a i`. -/
theorem missing_term_forces_cesaro_excess_all_M {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {M : ℕ}
    (hM : 10 ^ ((D m).length + 3) ≤ M) :
    (10 ^ (2 * (D m).length + 4) + 162) * M ^ 2 ≤
      2 * 10 ^ (2 * (D m).length + 4) * ∑ i ∈ Finset.range M, a i := by
  let L := (D m).length
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hmissM := missing_term_forces_missUpTo_all_M ha hm hmiss hM
  have hsq : 81 * M ^ 2 ≤ 10 ^ (2 * L + 4) * (missUpTo a M).card ^ 2 := by
    have h := Nat.pow_le_pow_left hmissM 2
    have hl : (9 * M) ^ 2 = 81 * M ^ 2 := by ring
    have hr : (10 ^ (L + 2) * (missUpTo a M).card) ^ 2 =
        10 ^ (2 * L + 4) * (missUpTo a M).card ^ 2 := by
      rw [mul_pow, ← pow_mul, show (L + 2) * 2 = 2 * L + 4 by omega]
    rw [hl, hr] at h
    exact h
  have hex := cesaro_quadratic_excess_of_missing hv.2.1 hv.1 M
  have hmul := Nat.mul_le_mul_left (10 ^ (2 * L + 4)) hex
  have hM2 : M ^ 2 ≤ M * (M + 1) := by nlinarith
  dsimp only [L] at hsq hmul
  rw [Nat.mul_add] at hmul
  have h1 : 10 ^ (2 * (D m).length + 4) * M ^ 2 ≤
      10 ^ (2 * (D m).length + 4) * (M * (M + 1)) := Nat.mul_le_mul_left _ hM2
  have h2 : 10 ^ (2 * (D m).length + 4) * (2 * (missUpTo a M).card ^ 2) =
      2 * (10 ^ (2 * (D m).length + 4) * (missUpTo a M).card ^ 2) := by ring
  have h3 : 10 ^ (2 * (D m).length + 4) * (2 * ∑ i ∈ Finset.range M, a i) =
      2 * 10 ^ (2 * (D m).length + 4) * ∑ i ∈ Finset.range M, a i := by ring
  rw [Nat.add_mul]
  omega

/-- **CROWN JEWEL — Sharp 0-or-positive quadratic Cesàro excess dichotomy on OEIS A301743**:
either OEIS A301743 is a permutation of `ℕ+`, OR there exists `m > 0` (`L = (D m).length`)
whose decimal cone forces the Cesàro average `(2 / M^2) * ∑_{i < M} a i` to stay strictly above
`1 + 162 / 10^(2L + 4)` for EVERY `M ≥ 10^(L + 3)`. -/
theorem zero_or_positive_cesaro_excess_dichotomy {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ∨
    (∃ m > 0, (∀ i, a i ≠ m) ∧ ∀ M ≥ 10 ^ ((D m).length + 3),
      (10 ^ (2 * (D m).length + 4) + 162) * M ^ 2 ≤
        2 * 10 ^ (2 * (D m).length + 4) * ∑ i ∈ Finset.range M, a i) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  by_cases hsurj : ∀ m : ℕ, 0 < m → ∃ n, a n = m
  · left; exact ⟨hv.2.1, hv.1, hsurj⟩
  · right
    push Not at hsurj
    obtain ⟨m, hm, hmiss⟩ := hsurj
    exact ⟨m, hm, hmiss, fun M hM => missing_term_forces_cesaro_excess_all_M ha hm hmiss hM⟩

/-- **SINGLE-CONDITION CESÀRO-`1/2` PERMUTATION THEOREM**:
on OEIS A301743, if `liminf_{M → ∞} (2 * ∑_{i < M} a i) / M^2 ≤ 1` (formally:
`∀ K > 0, ∃ M ≥ K, 2 * K * ∑ i ∈ Finset.range M, a i ≤ (K + 1) * M^2`),
then OEIS A301743 is a **permutation of `ℕ+`** (ZERO `S0` or prefix-tree hypothesis!). -/
theorem cesaro_liminf_half_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hces : ∀ K > 0, ∃ M ≥ K, 2 * K * ∑ i ∈ Finset.range M, a i ≤ (K + 1) * M ^ 2) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  rcases zero_or_positive_cesaro_excess_dichotomy ha with hperm | ⟨m, _, _, hex⟩
  · exact hperm
  · exfalso
    let L := (D m).length
    let K := 10 ^ (2 * L + 4)
    have hKpos : 0 < K := by positivity
    obtain ⟨M, hMK, hMces⟩ := hces K hKpos
    have hKge : 10 ^ (L + 3) ≤ K := Nat.pow_le_pow_right (by decide) (by omega)
    have hMge : 10 ^ (L + 3) ≤ M := hKge.trans hMK
    have hMpos : 1 ≤ M ^ 2 := by
      have : 1 ≤ M := (Nat.one_le_pow _ _ (by decide)).trans hMge
      nlinarith
    have hlo := hex M hMge
    dsimp only [K] at hMces
    nlinarith

/-- **SINGLE-CONDITION TIGHT-`max` PERMUTATION THEOREM**:
on OEIS A301743, if `liminf_{M → ∞} (max_{i < M} a i) / M ≤ 1` (formally:
`∀ K > 0, ∃ M ≥ K, K * (Finset.range M).sup a ≤ (K + 1) * M`),
then OEIS A301743 is a **permutation of `ℕ+`**. -/
theorem max_liminf_one_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hmax : ∀ K > 0, ∃ M ≥ K, K * (Finset.range M).sup a ≤ (K + 1) * M) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  by_contra hmiss
  push Not at hmiss
  let L := (D m).length
  let K := 10 ^ (L + 3)
  obtain ⟨M, hMK, hsup⟩ := hmax K (by positivity)
  let S := (Finset.range M).sup a
  have hmissS := missUpTo_le_sup_sub hv.2.1 hv.1 M
  have hMS : M ≤ S := by omega
  have hSge : 10 ^ (L + 3) ≤ S := hMK.trans hMS
  have hcone := missing_term_forces_missUpTo_all_M ha hm hmiss hSge
  have hKmiss : K * (missUpTo a S).card ≤ S := by
    have h1 : K * (missUpTo a S).card + K * M ≤ K * S := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K hmissS
    have h2 : K * S ≤ K * M + M := by
      simpa [Nat.add_mul, one_mul] using hsup
    omega
  have h90 : 90 * S ≤ K * (missUpTo a S).card := by
    have h10 := Nat.mul_le_mul_left 10 hcone
    have hKeq : 10 * 10 ^ (L + 2) = K := by dsimp only [K]; rw [← pow_succ']
    have hmul : 10 * (10 ^ (L + 2) * (missUpTo a S).card) = K * (missUpTo a S).card := by
      rw [← Nat.mul_assoc, hKeq]
    dsimp only [L] at h10 hmul
    omega
  have hSpos : 1 ≤ S := (Nat.one_le_pow _ _ (by decide)).trans hSge
  dsimp only [S] at *
  omega

/-- **Upper natural density `1` along all `M` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem upper_natural_density_one_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hup : ∀ K > 0, ∃ M ≥ K, K * (missUpTo a M).card ≤ M) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  by_contra hmiss
  push Not at hmiss
  let L := (D m).length
  let K := 10 ^ (L + 3)
  obtain ⟨M, hMK, hKM⟩ := hup K (by positivity)
  have hcone := missing_term_forces_missUpTo_all_M ha hm hmiss hMK
  have h90 : 90 * M ≤ K * (missUpTo a M).card := by
    have h10 := Nat.mul_le_mul_left 10 hcone
    have hKeq : 10 * 10 ^ (L + 2) = K := by dsimp only [K]; rw [← pow_succ']
    have hmul : 10 * (10 ^ (L + 2) * (missUpTo a M).card) = K * (missUpTo a M).card := by
      rw [← Nat.mul_assoc, hKeq]
    dsimp only [L] at h10 hmul
    omega
  have hMpos : 1 ≤ M := (Nat.one_le_pow _ _ (by decide)).trans hMK
  omega

/-- **Exact 3-way natural-density-`1` permutation equivalence on OEIS A301743**:
permutation of `ℕ+` ↔ lower natural density `1` ↔ upper natural density `1`. -/
theorem permutation_iff_natural_density_one {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ↔
      (∀ K > 0, ∃ N, ∀ M ≥ N, K * (missUpTo a M).card ≤ M)) ∧
    ((∀ K > 0, ∃ N, ∀ M ≥ N, K * (missUpTo a M).card ≤ M) ↔
      (∀ K > 0, ∃ M ≥ K, K * (missUpTo a M).card ≤ M)) := by
  have hperm_to_lo : (∀ m : ℕ, 0 < m → ∃ n, a n = m) →
      ∀ K > 0, ∃ N, ∀ M ≥ N, K * (missUpTo a M).card ≤ M := by
    intro hsurj K _
    refine ⟨0, fun M _ => ?_⟩
    have hemp : missUpTo a M = ∅ := by
      unfold missUpTo
      rw [Finset.filter_eq_empty_iff]
      intro x hx hall
      obtain ⟨i, hi⟩ := hsurj x (Finset.mem_Icc.mp hx).1
      exact hall i hi
    simp [hemp]
  constructor
  · constructor
    · intro hperm; exact hperm_to_lo hperm.2.2
    · intro hlo
      exact upper_natural_density_one_implies_permutation ha
        (fun K hK => by obtain ⟨N, hN⟩ := hlo K hK; exact ⟨max K N, le_max_left _ _, hN _ (le_max_right _ _)⟩)
  · constructor
    · intro hlo K hK
      obtain ⟨N, hN⟩ := hlo K hK
      exact ⟨max K N, le_max_left _ _, hN _ (le_max_right _ _)⟩
    · intro hup
      exact hperm_to_lo (upper_natural_density_one_implies_permutation ha hup).2.2

/-! ### Part 3: Natural-density equivalences and Markov `O(M^2)` Cesàro / quantile closures -/

private theorem hitsUpTo_le_termsBelow_of_lt_pow {a : ℕ → ℕ} {M n : ℕ} (hMn : M < 10 ^ n) :
    (hitsUpTo a M).card ≤ (termsBelow a n).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxIcc, hex⟩ := Finset.mem_filter.mp hx
  have hx_le : x ≤ M := (Finset.mem_Icc.mp hxIcc).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex⟩

private theorem termsBelow_le_hitsUpTo_of_pow_le {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    {n M : ℕ} (hnM : 10 ^ n ≤ M) :
    (termsBelow a n).card ≤ (hitsUpTo a M).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx_lt, i, rfl⟩ := Finset.mem_filter.mp hx
  have hlt : a i < 10 ^ n := Finset.mem_range.mp hx_lt
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos i, by omega⟩, ⟨i, rfl⟩⟩

/-- **Exact equivalence**: positive upper natural density along all `M` ↔ positive upper term density along `10^n`. -/
theorem pos_upper_natural_density_iff_pos_upper_term_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ M ≥ N, M ≤ c * (hitsUpTo a M).card) ↔
      (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  constructor
  · rintro ⟨c, hc, hup⟩
    refine ⟨10 * c, by omega, fun N => ?_⟩
    obtain ⟨M, hMN, hMc⟩ := hup (10 ^ N)
    have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMN
    let n := (D M).length
    have hM_lt : M < 10 ^ n := lt_ten_pow_D_len_cdb M
    have hn_ge : N ≤ n := by
      by_contra! hlt
      have h1 : 10 ^ n ≤ 10 ^ N := Nat.pow_le_pow_right (by decide) hlt.le
      omega
    have hpow_le : 10 ^ n ≤ 10 * M := by
      have hpred := ten_pow_D_len_pred_le hMpos
      have hn1 : 1 ≤ n := by
        dsimp only [n]; unfold D; rw [List.length_reverse]
        exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hMpos.ne')
      have h10 : 10 ^ n = 10 * 10 ^ ((D M).length - 1) := by
        conv_lhs => rw [show n = ((D M).length - 1) + 1 by dsimp only [n]; omega, pow_succ']
      omega
    have hcard := hitsUpTo_le_termsBelow_of_lt_pow (a := a) hM_lt
    refine ⟨n, hn_ge, ?_⟩
    calc
      10 ^ n ≤ 10 * M := hpow_le
      _ ≤ 10 * (c * (hitsUpTo a M).card) := Nat.mul_le_mul_left 10 hMc
      _ = 10 * c * (hitsUpTo a M).card := by ring
      _ ≤ 10 * c * (termsBelow a n).card := Nat.mul_le_mul_left _ hcard
  · rintro ⟨c, hc, hup⟩
    refine ⟨c, hc, fun N => ?_⟩
    obtain ⟨n, hn, htn⟩ := hup N
    have hpow_ge : N ≤ 10 ^ n := hn.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
    have hcard := termsBelow_le_hitsUpTo_of_pow_le hv.1 (le_refl (10 ^ n))
    exact ⟨10 ^ n, hpow_ge, htn.trans (Nat.mul_le_mul_left c hcard)⟩

/-- **Exact equivalence**: positive lower natural density (`∀ M ≥ 1`) ↔ positive lower term density (`∀ n ≥ 1`). -/
theorem pos_lower_natural_density_iff_pos_lower_term_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ M ≥ 1, M ≤ c * (hitsUpTo a M).card) ↔
      (∃ c > 0, ∀ n ≥ 1, 10 ^ n ≤ c * (termsBelow a n).card) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  constructor
  · rintro ⟨c, hc, hlo⟩
    refine ⟨10 * c, by omega, fun n hn1 => ?_⟩
    -- For `M = 10^n - 1 ≥ 1`, `hitsUpTo a (10^n - 1) ⊆ termsBelow a n` and `10^n ≤ 10 * (10^n - 1)`!
    let M := 10 ^ n - 1
    have h10n : 10 ≤ 10 ^ n := by
      calc 10 = 10 ^ 1 := by decide
        _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn1
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hMlt : M < 10 ^ n := by dsimp only [M]; omega
    have hcard := hitsUpTo_le_termsBelow_of_lt_pow (a := a) hMlt
    have hloM := hlo M hM1
    have h10M : 10 ^ n ≤ 10 * M := by dsimp only [M]; omega
    calc
      10 ^ n ≤ 10 * M := h10M
      _ ≤ 10 * (c * (hitsUpTo a M).card) := Nat.mul_le_mul_left 10 hloM
      _ = 10 * c * (hitsUpTo a M).card := by ring
      _ ≤ 10 * c * (termsBelow a n).card := Nat.mul_le_mul_left _ hcard
  · rintro ⟨c, hc, hlo⟩
    refine ⟨max (10 * c) 10, by omega, fun M hM1 => ?_⟩
    by_cases hM10 : M < 10
    · have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
      have h1 : 1 ≤ (hitsUpTo a M).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩, ⟨0, ha0⟩⟩⟩
      have h10le : 10 ≤ max (10 * c) 10 := le_max_right _ _
      nlinarith
    · let n := (D M).length - 1
      have hMpos : 0 < M := by omega
      have hpow_le : 10 ^ n ≤ M := ten_pow_D_len_pred_le hMpos
      have hM_lt : M < 10 ^ (n + 1) := by
        have hDpos : 1 ≤ (D M).length := by
          unfold D; rw [List.length_reverse]
          exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hMpos.ne')
        have h := lt_ten_pow_D_len_cdb M
        rwa [show n + 1 = (D M).length by dsimp only [n]; omega]
      have hn1 : 1 ≤ n := by
        by_contra! h0
        have hn0 : n = 0 := by omega
        rw [hn0] at hM_lt; simp at hM_lt; omega
      have hlon := hlo n hn1
      have hcard := termsBelow_le_hitsUpTo_of_pow_le hv.1 hpow_le
      have h10c : 10 * c ≤ max (10 * c) 10 := le_max_left _ _
      have hpow_succ : 10 ^ (n + 1) = 10 * 10 ^ n := pow_succ' 10 n
      calc
        M ≤ 10 ^ (n + 1) := hM_lt.le
        _ = 10 * 10 ^ n := hpow_succ
        _ ≤ 10 * (c * (termsBelow a n).card) := Nat.mul_le_mul_left 10 hlon
        _ = 10 * c * (termsBelow a n).card := by ring
        _ ≤ max (10 * c) 10 * (termsBelow a n).card := Nat.mul_le_mul_right _ h10c
        _ ≤ max (10 * c) 10 * (hitsUpTo a M).card := Nat.mul_le_mul_left _ hcard

/-- **Exact equivalence**: positive UPPER natural density along all `M` ↔ positive LOWER natural density along all `M`. -/
theorem pos_upper_natural_density_iff_pos_lower_natural_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ M ≥ N, M ≤ c * (hitsUpTo a M).card) ↔
      (∃ c > 0, ∀ M ≥ 1, M ≤ c * (hitsUpTo a M).card) :=
  (pos_upper_natural_density_iff_pos_upper_term_density ha).trans
    ((pos_upper_term_density_iff_pos_lower_term_density ha).trans
      (pos_lower_natural_density_iff_pos_lower_term_density ha).symm)

/-- **Exact equivalence**: positive upper natural density ↔ summable relative right-branching deficit `∑ |R n| / |A n| < ∞`. -/
theorem pos_upper_natural_density_iff_sum_R_div_A_bounded {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ M ≥ N, M ≤ c * (hitsUpTo a M).card) ↔
      (∃ B : ℚ, ∀ N,
        ∑ n ∈ Finset.range N,
          ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ B) :=
  (pos_upper_natural_density_iff_pos_upper_term_density ha).trans
    (pos_upper_term_density_iff_sum_R_div_A_bounded ha)

/-- **Linear quantile growth along ANY infinite subsequence forces positive upper term density**:
if `∃ C K > 0` such that for arbitrarily large `M`, at least `M / K` of `{a 0, ..., a (M - 1)}`
are `< C * M`, then `Set.range a` has positive upper term density along `10^n`. -/
theorem quantile_growth_implies_pos_upper_term_density {a : ℕ → ℕ}
    (hinj : Function.Injective a) {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    (hq : ∀ N, ∃ M ≥ N,
      M ≤ K * ((Finset.range M).filter (fun i => a i < C * M)).card) :
    ∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card := by
  refine ⟨10 * C * K, by positivity, fun N => ?_⟩
  obtain ⟨M, hMN, hMq⟩ := hq (max (10 ^ N) 1)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hMN
  have hCMpos : 0 < C * M := by positivity
  let n := (D (C * M)).length
  have hCM_lt : C * M < 10 ^ n := lt_ten_pow_D_len_cdb (C * M)
  have hn_ge : N ≤ n := by
    by_contra! hlt
    have h1 : 10 ^ n ≤ 10 ^ N := Nat.pow_le_pow_right (by decide) hlt.le
    have h2 : 10 ^ N ≤ M := (le_max_left _ _).trans hMN
    have h3 : M ≤ C * M := by nlinarith
    omega
  have hpow_le : 10 ^ n ≤ 10 * (C * M) := by
    have hpred := ten_pow_D_len_pred_le hCMpos
    have hn1 : 1 ≤ n := by
      dsimp only [n]; unfold D; rw [List.length_reverse]
      exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hCMpos.ne')
    have h10 : 10 ^ n = 10 * 10 ^ ((D (C * M)).length - 1) := by
      conv_lhs => rw [show n = ((D (C * M)).length - 1) + 1 by dsimp only [n]; omega, pow_succ']
    omega
  let Small := (Finset.range M).filter (fun i => a i < C * M)
  have hsub : Small.image a ⊆ termsBelow a n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hlt : a i < C * M := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hlt hCM_lt), ⟨i, rfl⟩⟩
  have hcard : Small.card ≤ (termsBelow a n).card := by
    rw [← Finset.card_image_of_injective Small hinj]
    exact Finset.card_le_card hsub
  refine ⟨n, hn_ge, ?_⟩
  calc
    10 ^ n ≤ 10 * (C * M) := hpow_le
    _ = 10 * C * M := by ring
    _ ≤ 10 * C * (K * Small.card) := Nat.mul_le_mul_left _ hMq
    _ = 10 * C * K * Small.card := by ring
    _ ≤ 10 * C * K * (termsBelow a n).card := Nat.mul_le_mul_left _ hcard

/-- **Markov's inequality**: a quadratic Cesàro bound `∑_{i < M} a i ≤ C * M ^ 2` along ANY
infinite subsequence forces positive upper term density (`c = 40 * C`)! -/
theorem markov_cesaro_implies_pos_upper_term_density {a : ℕ → ℕ}
    (hinj : Function.Injective a) {C : ℕ} (hC : 0 < C)
    (hces : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M ^ 2) :
    ∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card := by
  apply quantile_growth_implies_pos_upper_term_density hinj (C := 2 * C) (K := 2)
    (by omega) (by decide)
  intro N
  obtain ⟨M, hMN, hMces⟩ := hces (max N 1)
  refine ⟨M, (le_max_left _ _).trans hMN, ?_⟩
  let Small := (Finset.range M).filter (fun i => a i < 2 * C * M)
  let Big := (Finset.range M).filter (fun i => 2 * C * M ≤ a i)
  have hpart : Small.card + Big.card = M := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.range M) (fun i => a i < 2 * C * M)
    have hbig : (Finset.range M).filter (fun i => ¬ a i < 2 * C * M) = Big := by
      ext i; simp [Big]
    rw [hbig, Finset.card_range] at h
    exact h
  have hmarkov : Big.card * (2 * C * M) ≤ C * M ^ 2 := by
    calc
      Big.card * (2 * C * M)
          = ∑ _i ∈ Big, (2 * C * M) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Big, a i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ Finset.range M, a i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ C * M ^ 2 := hMces
  have hMpos : 0 < C * M := by have : 1 ≤ M := (le_max_right _ _).trans hMN; positivity
  have h2big : 2 * Big.card ≤ M := by
    have h1 : (2 * Big.card) * (C * M) ≤ M * (C * M) := by
      have hl : (2 * Big.card) * (C * M) = Big.card * (2 * C * M) := by ring
      have hr : M * (C * M) = C * M ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 hMpos
  dsimp only [Small] at hpart
  omega

/-- **Quadratic Cesàro subsequence bound alone forces positive lower natural density,
raw-stream disjunctivity, unbounded `v10`, unbounded `maxNineRun`, and universal modular non-constancy**. -/
theorem markov_cesaro_implies_pos_lower_natural_density_and_runs {a : ℕ → ℕ}
    (ha : IsLexEarliest a) {C : ℕ} (hC : 0 < C)
    (hces : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M ^ 2) :
    (∃ c > 0, ∀ M ≥ 1, M ≤ c * (hitsUpTo a M).card) ∧
    (∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n) ∧
    (∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i) ∧
    (∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i))) ∧
    (∀ q c0 N, 2 ≤ q → ∃ i ≥ N, a i % q ≠ c0 % q) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨c, hc, hup⟩ := markov_cesaro_implies_pos_upper_term_density hv.2.1 hC hces
  have hnat := (pos_lower_natural_density_iff_pos_lower_term_density ha).mpr
    ((pos_upper_term_density_iff_pos_lower_term_density ha).mp ⟨c, hc, hup⟩)
  have hruns := pos_upper_term_density_implies_disjunctive_and_runs ha hc hup
  exact ⟨hnat, hruns.1, hruns.2.1, hruns.2.2.1, hruns.2.2.2⟩

/-- **Quadratic Cesàro subsequence bound + `S0 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem markov_cesaro_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {C : ℕ} (hC : 0 < C)
    (hces : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M ^ 2)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨c, hc, hup⟩ := markov_cesaro_implies_pos_upper_term_density hv.2.1 hC hces
  exact pos_upper_term_density_and_S0_implies_permutation ha hc hup hS0

/-- **Quadratic Cesàro subsequence bound + `S1 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem markov_cesaro_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {C : ℕ} (hC : 0 < C)
    (hces : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M ^ 2)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨c, hc, hup⟩ := markov_cesaro_implies_pos_upper_term_density hv.2.1 hC hces
  exact pos_upper_term_density_and_S1_implies_permutation ha hc hup hS1

end Sum301.CesaroDensityBridge
