import FrequencyBounds
/-!
# Sharp `(3/2) log₁₀ N + O(log log N)` length bound and `log₁₀ N + O(log log N)` zero-run bound

Formalizes items 1 and 2 of @Ho2ru's A303462 board note 2663053 from `FrequencyBounds.lean`:
* `zero_run_length_bound`: if `0 < Z N r` (with `1 ≤ N`), then
  `r < Nat.log 10 N + 28 * Nat.log 10 (Nat.log 10 N + 2) + 51`.
* `length_le_three_halves_log10`: for every `p < N` (with `1 ≤ N`),
  `2 * (W p).length ≤ 3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220`.
* Real-valued corollaries `zero_run_length_le_real` and `length_le_three_halves_log10_real`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Elementary `2 * log₁₀ p + 5` upper bound from `Repaint.crop` (distinct name from
`LongPrefix.length_le_two_log10` so both files can be imported together). -/
theorem term_len_le_two_log10 {p : ℕ} (_hp : 0 < p) :
    (W p).length ≤ 2 * Nat.log 10 p + 5 := by
  by_cases hsmall : (W p).length < 4
  · omega
  let v := ((W p).length - 2) / 2
  have vpos : 0 < v := by dsimp [v]; omega
  have hroom : 0 + 2 * v + 2 ≤ (W p).length := by dsimp [v]; omega
  have hex : ∀ f : Fin (v - 1) → Fin 10, ∃ i < p, Painted p 0 v i f :=
    fun f => crop vpos hroom f
  let pick (f : Fin (v - 1) → Fin 10) : ℕ := Classical.choose (hex f)
  have pick_spec (f : Fin (v - 1) → Fin 10) : pick f < p ∧ Painted p 0 v (pick f) f :=
    Classical.choose_spec (hex f)
  have hcard : (Finset.univ : Finset (Fin (v - 1) → Fin 10)).card ≤ (Finset.range p).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro f _
      exact Finset.mem_range.mpr (pick_spec f).1
    · intro f _ g _ heq
      have hf := (pick_spec f).2
      have hg := (pick_spec g).2
      rw [heq] at hf
      funext j
      apply Fin.ext
      rw [← hf.free j, ← hg.free j]
  have hpow : 10 ^ (v - 1) ≤ p := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_range] using hcard
  have hlog : v - 1 ≤ Nat.log 10 p := Nat.le_log_of_pow_le (by decide) hpow
  dsimp [v] at hlog
  omega

theorem term_len_le_two_log10_of_lt {p N : ℕ} (hp : p < N) :
    (W p).length ≤ 2 * Nat.log 10 N + 5 := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 := cap 0
    rw [cut0] at h0
    omega
  · exact (term_len_le_two_log10 (by omega)).trans (by
      have := Nat.log_mono_right (b := 10) hp.le
      omega)

theorem cut_le_two_log10 (N : ℕ) : cut N ≤ N * (2 * Nat.log 10 N + 5) := by
  rw [cut_eq_sum_lengths]
  calc
    ∑ p ∈ Finset.range N, (W p).length
      ≤ ∑ _p ∈ Finset.range N, (2 * Nat.log 10 N + 5) :=
        Finset.sum_le_sum fun p hp => term_len_le_two_log10_of_lt (Finset.mem_range.mp hp)
    _ = N * (2 * Nat.log 10 N + 5) := by simp

/-! ## Item 2: longest zero run `≤ log₁₀ N + O(log log N)` -/

theorem zero_run_length_bound {N r : ℕ} (hN : 1 ≤ N) (hpos : 0 < Z N r) :
    r < Nat.log 10 N + 28 * Nat.log 10 (Nat.log 10 N + 2) + 51 := by
  have hr_le : r ≤ 2 * Nat.log 10 N + 5 := by
    by_cases hr0 : r = 0
    · omega
    unfold Z internalCount at hpos
    rw [if_neg hr0] at hpos
    obtain ⟨p, hpN, hpc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpc)
    have hrm := (Finset.mem_filter.mp hj).2.1
    have hlen := term_len_le_two_log10_of_lt (Finset.mem_range.mp hpN)
    omega
  let L := Nat.log 10 N + 2
  have hL_ge : r + 1 ≤ 3 * L := by dsimp [L]; omega
  have hcut_le : cut N ≤ N * (3 * L) :=
    (cut_le_two_log10 N).trans (Nat.mul_le_mul_left N (by dsimp [L]; omega))
  have hzb := zero_run_bound N r
  have hpow_L : L ≤ 10 * 10 ^ Nat.log 10 L := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) L
    rw [pow_succ'] at this
    exact this.le
  have hpow_N : N < 10 * 10 ^ Nat.log 10 N := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) N
    rw [pow_succ'] at this
    exact this
  have hlt : 10 ^ r < 10 ^ (Nat.log 10 N + 28 * Nat.log 10 L + 51) := by
    calc
      10 ^ r ≤ Z N r * 10 ^ r := Nat.le_mul_of_pos_left _ hpos
      _ ≤ 108000000 * (r + 1) ^ 27 * cut N := hzb
      _ ≤ 108000000 * (3 * L) ^ 27 * (N * (3 * L)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_ge 27)) hcut_le
      _ = (108000000 * 3 ^ 28) * L ^ 28 * N := by ring
      _ < 10 ^ 22 * L ^ 28 * N := by
          have hc : 108000000 * 3 ^ 28 < 10 ^ 22 := by norm_num
          have hLpos : 0 < L ^ 28 := by positivity
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hc hLpos) (by omega)
      _ ≤ 10 ^ 22 * (10 * 10 ^ Nat.log 10 L) ^ 28 * (10 * 10 ^ Nat.log 10 N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_L 28)) hpow_N.le
      _ = 10 ^ (Nat.log 10 N + 28 * Nat.log 10 L + 51) := by
          rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]
          ring_nf
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt

/-! ## Item 1: sharp term length `≤ (3/2) log₁₀ N + O(log log N)` -/

private theorem poly_lt_pow_half {t : ℕ} (ht : 110 ≤ t) :
    2 * 10 ^ 17 * (t + 1) ^ 18 < 10 ^ (t / 2) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hbase : t < 112
    · interval_cases t <;> norm_num
    · have hih := ih (t - 2) (by omega) (by omega)
      have hdiv : t / 2 = (t - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      have hratio : (t + 1) ^ 18 ≤ 10 * (t - 1) ^ 18 := by
        -- ((t + 1) / (t - 1))^18 ≤ (113 / 111)^18 < 2 < 10
        have hstep : 111 * (t + 1) ≤ 113 * (t - 1) := by omega
        have hpow : 111 ^ 18 * (t + 1) ^ 18 ≤ 113 ^ 18 * (t - 1) ^ 18 := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left hstep 18
        have hconst : 113 ^ 18 ≤ 10 * 111 ^ 18 := by norm_num
        have hle : 111 ^ 18 * (t + 1) ^ 18 ≤ 111 ^ 18 * (10 * (t - 1) ^ 18) := by
          calc
            111 ^ 18 * (t + 1) ^ 18 ≤ 113 ^ 18 * (t - 1) ^ 18 := hpow
            _ ≤ (10 * 111 ^ 18) * (t - 1) ^ 18 := Nat.mul_le_mul_right _ hconst
            _ = 111 ^ 18 * (10 * (t - 1) ^ 18) := by ring
        exact Nat.le_of_mul_le_mul_left hle (by positivity)
      have heq : t - 2 + 1 = t - 1 := by omega
      rw [heq] at hih
      calc
        2 * 10 ^ 17 * (t + 1) ^ 18
          ≤ 2 * 10 ^ 17 * (10 * (t - 1) ^ 18) := Nat.mul_le_mul_left _ hratio
        _ = (2 * 10 ^ 17 * (t - 1) ^ 18) * 10 := by ring
        _ < 10 ^ ((t - 2) / 2) * 10 := Nat.mul_lt_mul_of_pos_right hih (by decide)

/-- Sharp upper bound on term length: for every `p < N` (with `1 ≤ N`),
`2 * (W p).length ≤ 3 * log₁₀ N + 57 * log₁₀ (log₁₀ N + 2) + 220`. -/
theorem length_le_three_halves_log10 {p N : ℕ} (hp : p < N) :
    2 * (W p).length ≤ 3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220 := by
  let t := (W p).length
  by_cases ht_small : t < 6
  · change 2 * t ≤ _; omega
  let r' := keepLen p
  let par := cut p % 2
  let f' := (r' + par) / 2
  let k' := r' - f'
  have hr'_ge : t - 2 ≤ r' := by dsimp [r', t, keepLen, cutBack]; omega
  have hr'_le : r' ≤ t - 1 := by dsimp [r', t, keepLen, cutBack]; omega
  have hpar_lt : par < 2 := Nat.mod_lt _ (by decide)
  have hf'_pos : 1 ≤ f' := by dsimp [f']; omega
  have hk'_pos : 1 ≤ k' := by dsimp [k', f']; omega
  have hfk : f' + k' = r' := by dsimp [k', f']; omega
  have hk'_le : k' ≤ t / 2 := by dsimp [k', f']; omega
  let w : Fin k' → Fin 10 := fun q => ⟨(W p).getD (par + 2 * q.val) 0, word_bound _ _⟩
  have hidx_lt (q : Fin k') : par + 2 * q.val < r' := by
    have := q.isLt; dsimp [k', f'] at *; omega
  have hidx_even (q : Fin k') : (par + (par + 2 * q.val)) % 2 = 0 := by omega
  have hch_ge : 9 * 10 ^ (f' - 1) ≤ (chargedOf N (sigOf p)).card :=
    sig_card_ge hp (.inl (by dsimp [t] at ht_small; omega))
  -- Split `chargedOf N (sigOf p)` into same-parity (≤ A N k') and opposite-parity (≤ freePatternCount N w).
  let same := (chargedOf N (sigOf p)).filter fun i => cut i % 2 = par
  let opp := (chargedOf N (sigOf p)).filter fun i => cut i % 2 ≠ par
  have hsplit : (chargedOf N (sigOf p)).card = same.card + opp.card :=
    (Finset.card_filter_add_card_filter_not (s := chargedOf N (sigOf p))
      (p := fun i => cut i % 2 = par)).symm
  have hsame_le : same.card ≤ A N k' := by
    suffices hsc : same.card ≤ streamCount N w from hsc.trans (streamCount_le_A N w)
    unfold streamCount
    rw [if_neg (by omega : k' ≠ 0)]
    apply Finset.card_le_card_of_injOn (fun i => (cut i + par) / 2)
    · intro i hi
      have hif := Finset.mem_filter.mp hi
      have hic := Finset.mem_filter.mp hif.1
      have hiN : i < N := Finset.mem_range.mp hic.1
      have hilen : (W i).length = r' := hic.2.1
      have hcut_le : cut (i + 1) ≤ cut N := mono.monotone hiN
      rw [add, hilen] at hcut_le
      have h2y : 2 * ((cut i + par) / 2) = cut i + par := by have := hif.2; omega
      have hlast : par + 2 * (k' - 1) < r' := hidx_lt ⟨k' - 1, by omega⟩
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      intro q
      have hq_lt : par + 2 * q.val < r' := hidx_lt q
      rw [← copied ((cut i + par) / 2 + q.val),
        show 2 * ((cut i + par) / 2 + q.val) = cut i + (par + 2 * q.val) by omega,
        digit i (par + 2 * q.val) (by omega),
        hic.2.2 (par + 2 * q.val) hq_lt (hidx_even q),
        sigOf_forced_getD hq_lt (by omega : (cut p + (par + 2 * q.val)) % 2 = 0)]
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1f := Finset.mem_filter.mp hi₁
      have h2f := Finset.mem_filter.mp hi₂
      have h1len : (W i₁).length = r' := (Finset.mem_filter.mp h1f.1).2.1
      have h2len : (W i₂).length = r' := (Finset.mem_filter.mp h2f.1).2.1
      have hsum : cut i₁ + par = cut i₂ + par := by
        have := h1f.2; have := h2f.2; dsimp only at heq; omega
      rcases lt_trichotomy i₁ i₂ with h | h | h
      · have := mono.monotone (show i₁ + 1 ≤ i₂ by omega); rw [add, h1len] at this; omega
      · exact h
      · have := mono.monotone (show i₂ + 1 ≤ i₁ by omega); rw [add, h2len] at this; omega
  have hopp_le : opp.card * 10 ^ k' ≤ 1100 * cut N := by
    suffices hfp : opp.card ≤ freePatternCount N w from
      (Nat.mul_le_mul_right _ hfp).trans (free_pattern_bound (by omega) w)
    unfold freePatternCount
    apply Finset.card_le_card_of_injOn (fun i => (⟨i, par⟩ : Σ _i : ℕ, ℕ))
    · intro i hi
      have hif := Finset.mem_filter.mp hi
      have hic := Finset.mem_filter.mp hif.1
      have hilen : (W i).length = r' := hic.2.1
      have hlast : par + 2 * (k' - 1) < r' := hidx_lt ⟨k' - 1, by omega⟩
      refine Finset.mem_sigma.mpr ?_
      dsimp only
      refine ⟨hic.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by have := hif.2; omega, ?_⟩⟩
      intro q
      have hq_lt : par + 2 * q.val < r' := hidx_lt q
      rw [hic.2.2 (par + 2 * q.val) hq_lt (hidx_even q),
        sigOf_forced_getD hq_lt (by omega : (cut p + (par + 2 * q.val)) % 2 = 0)]
    · intro _ _ _ _ heq
      exact congrArg Sigma.fst heq
  -- Combine with `stream_freq_bound N k'`.
  have hmain : 9 * 10 ^ (t - 3) ≤ A N k' * 10 ^ k' + 1100 * cut N := by
    have hexp : t - 3 ≤ f' - 1 + k' := by omega
    calc
      9 * 10 ^ (t - 3) ≤ 9 * 10 ^ (f' - 1 + k') :=
        Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
      _ = 9 * 10 ^ (f' - 1) * 10 ^ k' := by rw [pow_add]; ring
      _ ≤ (chargedOf N (sigOf p)).card * 10 ^ k' := Nat.mul_le_mul_right _ hch_ge
      _ = same.card * 10 ^ k' + opp.card * 10 ^ k' := by rw [hsplit, add_mul]
      _ ≤ A N k' * 10 ^ k' + 1100 * cut N :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hsame_le) hopp_le
  have hA := stream_freq_bound N k'
  have hA_mul : A N k' * 10 ^ k' ≤
      2 * 10 ^ 14 * (k' + 1) ^ 18 * cut N * 10 ^ (2 * k' / 3) +
      2 * 10 ^ 13 * (k' + 1) ^ 18 * 10 ^ k' := by
    have hrem : k' - k' / 3 ≤ 2 * k' / 3 + 1 := by omega
    have h1 := Nat.mul_le_mul_right (10 ^ (k' - k' / 3)) hA
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self k' 3)] at h1
    have h2 : 10 ^ (k' - k' / 3) ≤ 10 * 10 ^ (2 * k' / 3) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 10) hrem
      rwa [pow_succ'] at this
    calc
      A N k' * 10 ^ k'
        ≤ 2 * 10 ^ 13 * (k' + 1) ^ 18 * cut N * 10 ^ (k' - k' / 3) +
          2 * 10 ^ 13 * (k' + 1) ^ 18 * (10 ^ (k' / 3) * 10 ^ (k' - k' / 3)) := by
            linarith
      _ ≤ 2 * 10 ^ 13 * (k' + 1) ^ 18 * cut N * (10 * 10 ^ (2 * k' / 3)) +
          2 * 10 ^ 13 * (k' + 1) ^ 18 * 10 ^ k' := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k' 3)]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ = 2 * 10 ^ 14 * (k' + 1) ^ 18 * cut N * 10 ^ (2 * k' / 3) +
          2 * 10 ^ 13 * (k' + 1) ^ 18 * 10 ^ k' := by ring
  have hk1 : (k' + 1) ^ 18 ≤ (t + 1) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have h2k3 : 2 * k' / 3 ≤ t / 3 := by omega
  have hcomb : 10 ^ (t - 3) ≤
      10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3) + 10 ^ (t / 2)) := by
    have htp : 1 ≤ (t + 1) ^ 18 := Nat.one_le_pow _ _ (by omega)
    have h9 : 9 * 10 ^ (t - 3) ≤
        9 * (10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3) + 10 ^ (t / 2))) := by
      calc
        9 * 10 ^ (t - 3)
          ≤ A N k' * 10 ^ k' + 1100 * cut N := hmain
        _ ≤ 2 * 10 ^ 14 * (t + 1) ^ 18 * cut N * 10 ^ (t / 3) +
            2 * 10 ^ 13 * (t + 1) ^ 18 * 10 ^ (t / 2) + 1100 * cut N := by
              refine Nat.add_le_add_right (hA_mul.trans (Nat.add_le_add ?_ ?_)) _
              · exact Nat.mul_le_mul
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk1))
                  (Nat.pow_le_pow_right (by decide) h2k3)
              · exact Nat.mul_le_mul
                  (Nat.mul_le_mul_left _ hk1)
                  (Nat.pow_le_pow_right (by decide) hk'_le)
        _ ≤ 9 * (10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3) + 10 ^ (t / 2))) := by
              have h1 : 1 ≤ 10 ^ (t / 3) := Nat.one_le_pow _ _ (by decide)
              have hc1 : 1100 * cut N ≤ 10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3)) := by
                calc
                  1100 * cut N = 1100 * (cut N * 1) := by ring
                  _ ≤ (10 ^ 14 * (t + 1) ^ 18) * (cut N * 10 ^ (t / 3)) :=
                      Nat.mul_le_mul (by omega : 1100 ≤ 10 ^ 14 * (t + 1) ^ 18)
                        (Nat.mul_le_mul_left _ h1)
              have hc2 : 2 * 10 ^ 13 * (t + 1) ^ 18 * 10 ^ (t / 2) ≤
                  10 ^ 14 * (t + 1) ^ 18 * 10 ^ (t / 2) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
              have hc3 : 2 * 10 ^ 14 * (t + 1) ^ 18 * cut N * 10 ^ (t / 3) =
                  2 * (10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3))) := by ring
              have hrhs : 9 * (10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3) + 10 ^ (t / 2))) =
                  9 * (10 ^ 14 * (t + 1) ^ 18 * (cut N * 10 ^ (t / 3))) +
                  9 * (10 ^ 14 * (t + 1) ^ 18 * 10 ^ (t / 2)) := by ring
              omega
    omega
  -- Case split on which term dominates on the RHS.
  by_cases hdom : 10 ^ (t / 2) ≤ cut N * 10 ^ (t / 3)
  · have h2t3 : 10 ^ (2 * t / 3) ≤ 2 * 10 ^ 17 * (t + 1) ^ 18 * cut N := by
      have hmul : 10 ^ (2 * t / 3) * 10 ^ (t / 3) ≤
          (2 * 10 ^ 17 * (t + 1) ^ 18 * cut N) * 10 ^ (t / 3) := by
        calc
          10 ^ (2 * t / 3) * 10 ^ (t / 3)
            = 10 ^ (2 * t / 3 + t / 3) := (pow_add _ _ _).symm
          _ ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 10 ^ 3 * 10 ^ (t - 3) := by
              rw [← pow_add, show 3 + (t - 3) = t by omega]
          _ ≤ 10 ^ 3 * (10 ^ 14 * (t + 1) ^ 18 * (2 * (cut N * 10 ^ (t / 3)))) :=
              Nat.mul_le_mul_left _ (hcomb.trans (Nat.mul_le_mul_left _ (by omega)))
          _ = (2 * 10 ^ 17 * (t + 1) ^ 18 * cut N) * 10 ^ (t / 3) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    let L := Nat.log 10 N + 2
    have ht_le : t + 1 ≤ 3 * L := by
      have := term_len_le_two_log10_of_lt hp
      dsimp [L, t]; omega
    have hcut_le : cut N ≤ 3 * L * N := by
      calc
        cut N ≤ N * (2 * Nat.log 10 N + 5) := cut_le_two_log10 N
        _ = (2 * Nat.log 10 N + 5) * N := mul_comm _ _
        _ ≤ (3 * L) * N := Nat.mul_le_mul_right N (by dsimp [L]; omega)
    have hpow_L : L ≤ 10 * 10 ^ Nat.log 10 L := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) L
      rw [pow_succ'] at this; exact this.le
    have hpow_N : N < 10 * 10 ^ Nat.log 10 N := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) N
      rw [pow_succ'] at this; exact this
    have hcube : 10 ^ (2 * t) < 10 ^ (3 * Nat.log 10 N + 57 * Nat.log 10 L + 143) := by
      have h2t_le : 2 * t ≤ 3 * (2 * t / 3) + 2 := by omega
      have h318 : 6 * 3 ^ 18 < 10 ^ 10 := by decide
      have hbase_lt : 2 * 10 ^ 17 * (3 * L) ^ 18 * (3 * L * N) <
          10 ^ (Nat.log 10 N + 19 * Nat.log 10 L + 47) := by
        have hL19_pos : 0 < L ^ 19 := pow_pos (by dsimp [L]; omega) 19
        have hN_pos : 0 < N := by omega
        have hstep1 : 2 * 10 ^ 17 * (3 * L) ^ 18 * (3 * L * N) =
            (6 * 3 ^ 18) * (10 ^ 17 * L ^ 19 * N) := by
          rw [mul_pow]; ring
        have hstep2 : (6 * 3 ^ 18) * (10 ^ 17 * L ^ 19 * N) <
            10 ^ 10 * (10 ^ 17 * L ^ 19 * N) :=
          Nat.mul_lt_mul_of_pos_right h318 (Nat.mul_pos (Nat.mul_pos (by positivity) hL19_pos) hN_pos)
        have hstep3 : 10 ^ 10 * (10 ^ 17 * L ^ 19 * N) ≤
            10 ^ 10 * (10 ^ 17 * (10 * 10 ^ Nat.log 10 L) ^ 19 * (10 * 10 ^ Nat.log 10 N)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_L 19)) hpow_N.le)
        have hstep4 : 10 ^ 10 * (10 ^ 17 * (10 * 10 ^ Nat.log 10 L) ^ 19 * (10 * 10 ^ Nat.log 10 N)) =
            10 ^ (Nat.log 10 N + 19 * Nat.log 10 L + 47) := by
          rw [mul_pow, ← pow_mul]
          have he1 : 10 ^ 10 * (10 ^ 17 * (10 ^ 19 * 10 ^ (Nat.log 10 L * 19)) *
              (10 * 10 ^ Nat.log 10 N)) =
              10 ^ (Nat.log 10 N) * 10 ^ (Nat.log 10 L * 19) *
              (10 ^ 10 * 10 ^ 17 * 10 ^ 19 * 10 ^ 1) := by ring
          rw [he1, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        exact (hstep1.trans_lt hstep2).trans_le (hstep3.trans_eq hstep4)
      have hmid : 10 ^ (2 * t / 3) < 10 ^ (Nat.log 10 N + 19 * Nat.log 10 L + 47) :=
        (h2t3.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_le 18)) hcut_le)).trans_lt hbase_lt
      calc
        10 ^ (2 * t)
          ≤ 10 ^ (3 * (2 * t / 3) + 2) := Nat.pow_le_pow_right (by decide) h2t_le
        _ = (10 ^ (2 * t / 3)) ^ 3 * 10 ^ 2 := by
            rw [pow_add, mul_comm 3 (2 * t / 3), pow_mul]
        _ < (10 ^ (Nat.log 10 N + 19 * Nat.log 10 L + 47)) ^ 3 * 10 ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hmid (by decide)) (by decide)
        _ = 10 ^ (3 * Nat.log 10 N + 57 * Nat.log 10 L + 143) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hcube
    dsimp only [L] at hlt
    change 2 * t ≤ _; omega
  · have hbound : 10 ^ (t / 2) ≤ 2 * 10 ^ 17 * (t + 1) ^ 18 := by
      have hmul : 10 ^ (t / 2) * 10 ^ (t / 2) ≤
          (2 * 10 ^ 17 * (t + 1) ^ 18) * 10 ^ (t / 2) := by
        calc
          10 ^ (t / 2) * 10 ^ (t / 2)
            = 10 ^ (t / 2 + t / 2) := (pow_add _ _ _).symm
          _ ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 10 ^ 3 * 10 ^ (t - 3) := by
              rw [← pow_add, show 3 + (t - 3) = t by omega]
          _ ≤ 10 ^ 3 * (10 ^ 14 * (t + 1) ^ 18 * (2 * 10 ^ (t / 2))) :=
              Nat.mul_le_mul_left _ (hcomb.trans (Nat.mul_le_mul_left _ (by omega)))
          _ = (2 * 10 ^ 17 * (t + 1) ^ 18) * 10 ^ (t / 2) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have ht_lt : t < 110 := by
      by_contra! hge
      exact (poly_lt_pow_half hge).not_ge hbound
    change 2 * t ≤ _; omega

/-! ## Real-valued formulations matching @Ho2ru note 2663053 -/

private theorem nat_log10_le_real_log10 {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 10 n : ℕ) : ℝ) ≤ Real.logb 10 (n : ℝ) := by
  have hpow : (10 : ℝ) ^ (Nat.log 10 n : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 10 (by omega)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) hpow
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)] using h

theorem length_le_three_halves_log10_real :
    ∃ C : ℝ, 0 < C ∧ ∀ N p : ℕ, 1 ≤ N → p < N →
      ((W p).length : ℝ) ≤
        (3 / 2 : ℝ) * Real.logb 10 (N : ℝ) + C * Real.logb 10 (Real.logb 10 (N : ℝ) + 2) + C := by
  refine ⟨110, by norm_num, fun N p hN hp => ?_⟩
  have hnat : (2 * (W p).length : ℝ) ≤
      3 * (Nat.log 10 N : ℝ) + 57 * (Nat.log 10 (Nat.log 10 N + 2) : ℝ) + 220 := by
    exact_mod_cast length_le_three_halves_log10 hp
  have h1 := nat_log10_le_real_log10 hN
  have h2 : ((Nat.log 10 (Nat.log 10 N + 2) : ℕ) : ℝ) ≤
      Real.logb 10 (Real.logb 10 (N : ℝ) + 2) :=
    (nat_log10_le_real_log10 (by omega : 1 ≤ Nat.log 10 N + 2)).trans
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) (by push_cast; linarith))
  linarith

theorem zero_run_length_le_real :
    ∃ C : ℝ, 0 < C ∧ ∀ N r : ℕ, 1 ≤ N → 0 < Z N r →
      (r : ℝ) ≤ Real.logb 10 (N : ℝ) + C * Real.logb 10 (Real.logb 10 (N : ℝ) + 2) + C := by
  refine ⟨51, by norm_num, fun N r hN hpos => ?_⟩
  have hnat : (r : ℝ) ≤
      (Nat.log 10 N : ℝ) + 28 * (Nat.log 10 (Nat.log 10 N + 2) : ℝ) + 51 := by
    exact_mod_cast (zero_run_length_bound hN hpos).le
  have h1 := nat_log10_le_real_log10 hN
  have h2 : ((Nat.log 10 (Nat.log 10 N + 2) : ℕ) : ℝ) ≤
      Real.logb 10 (Real.logb 10 (N : ℝ) + 2) :=
    (nat_log10_le_real_log10 (by omega : 1 ≤ Nat.log 10 N + 2)).trans
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) (by push_cast; linarith))
  have hpos2 : 0 ≤ Real.logb 10 (Real.logb 10 (N : ℝ) + 2) := by
    have : 0 ≤ Real.logb 10 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
    exact Real.logb_nonneg (by norm_num) (by linarith)
  linarith

end
end Suffix303
#print axioms Suffix303.term_len_le_two_log10
#print axioms Suffix303.cut_le_two_log10
#print axioms Suffix303.zero_run_length_bound
#print axioms Suffix303.length_le_three_halves_log10
#print axioms Suffix303.length_le_three_halves_log10_real
#print axioms Suffix303.zero_run_length_le_real
