import PrefixCone
import ModularDensity

/-!
# Half-Cut Window Recurrence, Strided Batch Capture, and Benford-CRT Dichotomy

Establishes the unified half-cut window recurrence criterion and strided batch-capture theorems on
the real greedy orbit of OEIS A303462, together with their parity-locked cylinder obstructions and
simultaneous Benford + arbitrary-modulus shell-density dichotomy:

* `odd_cut_half_window_captures_all`: at any odd cut `cut k = 2u + 1 ≥ 2r + 1` with
  `10^(2r) ≤ a(k + 1)`, EVERY `2r`-digit integer whose `r` odd-indexed decimal digits match the
  half-cut window `stream k [u + 1 .. u + r]` (all `9 * 10^(r - 1)` of them simultaneously) must
  have already appeared strictly before step `k`.
* `even_cut_half_window_captures_all`: at any even cut `cut k = 2u ≥ 2r + 2` with
  `10^(2r + 1) ≤ a(k + 1)`, EVERY `(2r + 1)`-digit integer whose `r + 1` even-indexed decimal
  digits match `stream k [u .. u + r]` (all `10^r` of them simultaneously) must have already
  appeared strictly before step `k`.
* `odd_cut_self_stride_captures_all` / `even_cut_self_stride_captures_all`: self-contained batch
  capture stated directly in terms of the odd/even-indexed prefix of `W k` itself.
* `missing_even_len_forbids_odd_half_window` / `missing_odd_len_forbids_even_half_window`: any
  missing `2r`-digit (resp. `(2r + 1)`-digit) integer permanently forbids its strided digit pattern
  from the odd-cut (resp. even-cut) half-window for all sufficiently large `k`.
* `missing_even_len_locks_odd_slice_to_even_cut` / `missing_odd_len_locks_even_slice_to_odd_cut`:
  a single missing `2r`-digit integer locks the entire `10^(-r)` odd-indexed prefix cylinder of
  attained integers `≥ 10^(2r)` exclusively to even start parity (`cut k % 2 = 0`), with at most
  `2r` early exceptions (and dually for missing `(2r + 1)`-digit integers).
* `even_len_surjective_iff_surjective` / `odd_len_surjective_iff_surjective`: surjectivity on
  even-length integers, surjectivity on odd-length integers, and full surjectivity are equivalent.
* `odd_cut_half_window_recurrent_implies_surjective` /
  `even_cut_half_window_recurrent_implies_surjective`: unified single-parity half-cut window
  recurrence criteria implying full surjectivity of OEIS A303462.
* `missing_ap_shell_drop` / `ap_shell_upper_density_one_iff_surjective`: combining Benford
  prefix-cone exclusion (`PrefixCone`) with arithmetic-progression coverage (`ModularDensity`), a
  single missing `d`-digit integer eliminates at least `⌊9 * 10^(n - d - 1) / q⌋` integers from
  EVERY residue class `r (mod q)` in every shell `[10^(n - 1), 10^n)`, so surjectivity is
  equivalent to upper shell density `1` inside ANY SINGLE fixed arithmetic progression `r (mod q)`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## Elementary word-length and eventual-growth helpers -/

private lemma cut_ge_index (k : ℕ) : k ≤ cut k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlen : 1 ≤ (W k).length := by
      have hpos : 0 < a (k + 1) := (step k).1.1
      have hne : Nat.digits 10 (a (k + 1)) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hrev : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
      rw [hrev]; exact List.length_pos_iff.mpr hne
    have hstep : cut (k + 1) = cut k + (W k).length := by
      unfold cut stream
      rw [terms, ← unroll, tape_add, tape_single, List.length_append]
      rfl
    omega

private lemma a_succ_injective : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : a (i + 1) ∈ terms j := by
      rw [List.mem_iff_getElem]
      have hi : i < (terms j).length := by rw [terms_length]; exact hlt
      refine ⟨i, hi, ?_⟩
      have eq := terms_getD_eq_a (n := i + 1) (N := j) (by omega) hlt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] at eq
      exact eq
    rw [hij] at hmem
    exact (step j).1.2.1 hmem
  · have hmem : a (j + 1) ∈ terms i := by
      rw [List.mem_iff_getElem]
      have hj : j < (terms i).length := by rw [terms_length]; exact hgt
      refine ⟨j, hj, ?_⟩
      have eq := terms_getD_eq_a (n := j + 1) (N := i) (by omega) hgt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj] at eq
      exact eq
    rw [← hij] at hmem
    exact (step i).1.2.1 hmem

/-- For every bound `M`, there exists `K` such that `a (k + 1) > M` for all `k ≥ K`. -/
theorem eventually_gt (M : ℕ) : ∃ K : ℕ, ∀ k ≥ K, M < a (k + 1) := by
  let S := (Finset.Icc 1 M).filter fun x => ∃ i : ℕ, a (i + 1) = x
  let idx : ℕ → ℕ := fun x => if h : ∃ i : ℕ, a (i + 1) = x then h.choose else 0
  refine ⟨S.sup (fun x => idx x + 1) + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : a (k + 1) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(step k).1.1, by omega⟩, ⟨k, rfl⟩⟩
  have hspec : a (idx (a (k + 1)) + 1) = a (k + 1) := by
    have hex : ∃ i : ℕ, a (i + 1) = a (k + 1) := ⟨k, rfl⟩
    dsimp [idx]; rw [dif_pos hex]; exact hex.choose_spec
  have heq : idx (a (k + 1)) = k := a_succ_injective hspec
  have hsup : idx (a (k + 1)) + 1 ≤ S.sup (fun x => idx x + 1) :=
    Finset.le_sup (f := fun x => idx x + 1) hmem
  omega

private lemma word_len_eq_of_Ico {m d : ℕ} (hd : 1 ≤ d)
    (hlo : 10 ^ (d - 1) ≤ m) (hhi : m < 10 ^ d) : (word m).length = d := by
  have hm : m ≠ 0 := by
    have : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have h1 : (word m).length = (Nat.digits 10 m).length := by unfold word; simp
  rw [h1, Nat.length_digits 10 m (by decide) hm]
  have hge : d - 1 ≤ Nat.log 10 m := Nat.le_log_of_pow_le (by decide) hlo
  have hlt : Nat.log 10 m < d := (Nat.log_lt_iff_lt_pow (by decide) hm).mpr hhi
  omega

private lemma mem_Ico_of_word_len {m d : ℕ} (hm : 1 ≤ m) (hlen : (word m).length = d) :
    10 ^ (d - 1) ≤ m ∧ m < 10 ^ d := by
  have hne : m ≠ 0 := by omega
  have hdig : (Nat.digits 10 m).length = d := by simpa [word] using hlen
  have hlog := Nat.length_digits 10 m (by decide) hne
  have hlo : 10 ^ (d - 1) ≤ m := by
    rw [show d - 1 = Nat.log 10 m by omega]
    exact Nat.pow_log_le_self 10 hne
  have hhi : m < 10 ^ d := by
    rw [← hdig]; exact Nat.lt_base_pow_length_digits (by decide)
  exact ⟨hlo, hhi⟩

private lemma word_mul_ten_add_one (m : ℕ) (hm : 1 ≤ m) :
    word (10 * m + 1) = word m ++ [1] := by
  have h1 : Nat.digits 10 (10 * m + 1) = 1 :: Nat.digits 10 m := by
    have hmod : (10 * m + 1) % 10 = 1 := by omega
    have hdiv : (10 * m + 1) / 10 = m := by omega
    rw [Nat.digits_def' (by decide) (by omega), hmod, hdiv]
  unfold word
  rw [h1, List.reverse_cons]

/-! ## Core half-cut batch-capture theorems -/

/-- Odd-cut half-window batch capture: at any odd cut `cut k = 2u + 1 ≥ 2r + 1` with `m < a(k + 1)`,
if `m` is ANY `2r`-digit integer (`(word m).length = 2 * r`, `r ≥ 1`) whose `r` odd-indexed decimal
digits match the half-cut window `stream k [u + 1 .. u + r]`, then `m` MUST have already appeared
strictly before step `k`. (Captures all `9 * 10^(r - 1)` such integers simultaneously.) -/
theorem odd_cut_half_window_captures_all {r k m : ℕ} (_hr : 1 ≤ r)
    (hcut_ge : 2 * r + 1 ≤ cut k) (hodd : cut k % 2 = 1)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r) (hm_lt : m < a (k + 1))
    (hmatch : ∀ j : Fin r, (stream k).getD (cut k / 2 + 1 + j.val) 0 = (word m).getD (2 * j.val + 1) 0) :
    ∃ i < k, a (i + 1) = m := by
  let s := stream k
  have hs_len : s.length = cut k := rfl
  let u := cut k / 2
  have h2u : cut k = 2 * u + 1 := by omega
  have hu_ge : r ≤ u := by omega
  have hss_s : SelfSimilar s := (good k).1.2.2
  have hss : SelfSimilar (s ++ word m) := by
    intro i hi
    rw [List.length_append, hs_len, hm_len] at hi
    by_cases hlt : 2 * i < s.length
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact hss_s i hlt
    · have hi_ge : u + 1 ≤ i := by omega
      have hi_lt : i < u + 1 + r := by omega
      let j : Fin r := ⟨i - (u + 1), by omega⟩
      have h2i_ge : s.length ≤ 2 * i := by omega
      have h2i_sub : 2 * i - s.length = 2 * j.val + 1 := by dsimp [j]; omega
      have hi_in_s : i < s.length := by omega
      rw [List.getD_append_right _ _ _ _ h2i_ge, h2i_sub, List.getD_append _ _ _ _ hi_in_s]
      have hm_eq := hmatch j
      have hidx : u + 1 + j.val = i := by dsimp [j]; omega
      rw [← hm_eq]; congr 1
  have hnext : Erasure.next (s ++ word m) ≠ 0 := by
    unfold Erasure.next
    have hodd_len : (s ++ word m).length % 2 = 1 := by
      rw [List.length_append, hs_len, hm_len]; omega
    rw [if_neg (by omega)]; decide
  have hmem : m ∈ terms k := earlier hm_pos ⟨hss, hnext⟩ hm_lt
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, ha_eq⟩

/-- Even-cut half-window batch capture: at any even cut `cut k = 2u ≥ 2r + 2` with `m < a(k + 1)`,
if `m` is ANY `(2r + 1)`-digit integer (`(word m).length = 2 * r + 1`) whose `r + 1` even-indexed
decimal digits match the half-cut window `stream k [u .. u + r]`, then `m` MUST have already
appeared strictly before step `k`. (Captures all `10^r` such integers simultaneously.) -/
theorem even_cut_half_window_captures_all {r k m : ℕ}
    (hcut_ge : 2 * r + 2 ≤ cut k) (heven : cut k % 2 = 0)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r + 1) (hm_lt : m < a (k + 1))
    (hmatch : ∀ j : Fin (r + 1), (stream k).getD (cut k / 2 + j.val) 0 = (word m).getD (2 * j.val) 0) :
    ∃ i < k, a (i + 1) = m := by
  let s := stream k
  have hs_len : s.length = cut k := rfl
  let u := cut k / 2
  have h2u : cut k = 2 * u := by omega
  have hu_ge : r + 1 ≤ u := by omega
  have hss_s : SelfSimilar s := (good k).1.2.2
  have hss : SelfSimilar (s ++ word m) := by
    intro i hi
    rw [List.length_append, hs_len, hm_len] at hi
    by_cases hlt : 2 * i < s.length
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact hss_s i hlt
    · have hi_ge : u ≤ i := by omega
      have hi_lt : i < u + (r + 1) := by omega
      let j : Fin (r + 1) := ⟨i - u, by omega⟩
      have h2i_ge : s.length ≤ 2 * i := by omega
      have h2i_sub : 2 * i - s.length = 2 * j.val := by dsimp [j]; omega
      have hi_in_s : i < s.length := by omega
      rw [List.getD_append_right _ _ _ _ h2i_ge, h2i_sub, List.getD_append _ _ _ _ hi_in_s]
      have hm_eq := hmatch j
      have hidx : u + j.val = i := by dsimp [j]; omega
      rw [← hm_eq]; congr 1
  have hnext : Erasure.next (s ++ word m) ≠ 0 := by
    unfold Erasure.next
    have hodd_len : (s ++ word m).length % 2 = 1 := by
      rw [List.length_append, hs_len, hm_len]; omega
    rw [if_neg (by omega)]; decide
  have hmem : m ∈ terms k := earlier hm_pos ⟨hss, hnext⟩ hm_lt
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, ha_eq⟩

/-- Self-stride identity at odd cuts: if `cut k` is odd, `2r + 1 ≤ cut k`, and `2r ≤ (W k).length`,
then the first `r` odd-indexed digits of `W k` equal the half-cut window `stream k [u + 1 .. u + r]`. -/
lemma odd_cut_word_stride_eq_stream {r k : ℕ} (hcut_ge : 2 * r + 1 ≤ cut k)
    (hodd : cut k % 2 = 1) (hW_ge : 2 * r ≤ (W k).length) (j : Fin r) :
    (W k).getD (2 * j.val + 1) 0 = (stream k).getD (cut k / 2 + 1 + j.val) 0 := by
  have hss : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  let i := cut k / 2 + 1 + j.val
  have h2i : 2 * i = cut k + (2 * j.val + 1) := by dsimp [i]; omega
  have h2i_lt : 2 * i < (stream k ++ W k).length := by
    rw [List.length_append]; change 2 * i < cut k + (W k).length; omega
  have h := hss i h2i_lt
  rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * i; omega),
      List.getD_append _ _ _ _ (by change i < cut k; omega)] at h
  have hsub : 2 * i - (stream k).length = 2 * j.val + 1 := by
    change 2 * i - cut k = 2 * j.val + 1; omega
  rw [hsub] at h
  exact h

/-- Self-stride identity at even cuts: if `cut k` is even, `2r + 2 ≤ cut k`, and
`2r + 1 ≤ (W k).length`, then the first `r + 1` even-indexed digits of `W k` equal
`stream k [u .. u + r]`. -/
lemma even_cut_word_stride_eq_stream {r k : ℕ} (hcut_ge : 2 * r + 2 ≤ cut k)
    (heven : cut k % 2 = 0) (hW_ge : 2 * r + 1 ≤ (W k).length) (j : Fin (r + 1)) :
    (W k).getD (2 * j.val) 0 = (stream k).getD (cut k / 2 + j.val) 0 := by
  have hss : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  let i := cut k / 2 + j.val
  have h2i : 2 * i = cut k + 2 * j.val := by dsimp [i]; omega
  have h2i_lt : 2 * i < (stream k ++ W k).length := by
    rw [List.length_append]; change 2 * i < cut k + (W k).length; omega
  have h := hss i h2i_lt
  rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * i; omega),
      List.getD_append _ _ _ _ (by change i < cut k; omega)] at h
  have hsub : 2 * i - (stream k).length = 2 * j.val := by
    change 2 * i - cut k = 2 * j.val; omega
  rw [hsub] at h
  exact h

/-- Self-stride odd-cut batch capture: EVERY `2r`-digit integer `m < a(k + 1)` sharing the first
`r` odd-indexed digits of an odd-start term `a(k + 1)` (`cut k ≥ 2r + 1`, `(W k).length ≥ 2r`)
must have already appeared strictly before step `k`. -/
theorem odd_cut_self_stride_captures_all {r k m : ℕ} (hr : 1 ≤ r)
    (hcut_ge : 2 * r + 1 ≤ cut k) (hodd : cut k % 2 = 1) (hW_ge : 2 * r ≤ (W k).length)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r) (hm_lt : m < a (k + 1))
    (hmatch : ∀ j : Fin r, (W k).getD (2 * j.val + 1) 0 = (word m).getD (2 * j.val + 1) 0) :
    ∃ i < k, a (i + 1) = m :=
  odd_cut_half_window_captures_all hr hcut_ge hodd hm_pos hm_len hm_lt fun j =>
    (odd_cut_word_stride_eq_stream hcut_ge hodd hW_ge j).symm.trans (hmatch j)

/-- Self-stride even-cut batch capture: EVERY `(2r + 1)`-digit integer `m < a(k + 1)` sharing the
first `r + 1` even-indexed digits of an even-start term `a(k + 1)` (`cut k ≥ 2r + 2`,
`(W k).length ≥ 2r + 1`) must have already appeared strictly before step `k`. -/
theorem even_cut_self_stride_captures_all {r k m : ℕ}
    (hcut_ge : 2 * r + 2 ≤ cut k) (heven : cut k % 2 = 0) (hW_ge : 2 * r + 1 ≤ (W k).length)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r + 1) (hm_lt : m < a (k + 1))
    (hmatch : ∀ j : Fin (r + 1), (W k).getD (2 * j.val) 0 = (word m).getD (2 * j.val) 0) :
    ∃ i < k, a (i + 1) = m :=
  even_cut_half_window_captures_all hcut_ge heven hm_pos hm_len hm_lt fun j =>
    (even_cut_word_stride_eq_stream hcut_ge heven hW_ge j).symm.trans (hmatch j)

/-! ## Permanent window exclusion & parity-locked cylinder slices for missing integers -/

/-- If a `2r`-digit integer `m` never appears in A303462, then its `r`-digit odd-indexed word NEVER
appears in the odd-cut half-window `stream k [u + 1 .. u + r]` for all `k ≥ K`. -/
theorem missing_even_len_forbids_odd_half_window {r m : ℕ} (hr : 1 ≤ r)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ K : ℕ, ∀ k ≥ K, cut k % 2 = 1 →
      ∃ j : Fin r, (stream k).getD (cut k / 2 + 1 + j.val) 0 ≠ (word m).getD (2 * j.val + 1) 0 := by
  obtain ⟨K₁, hK₁⟩ := eventually_gt m
  refine ⟨max K₁ (2 * r + 1), fun k hk hodd => ?_⟩
  by_contra hall
  push Not at hall
  have hcut : 2 * r + 1 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_index k))
  have hgt : m < a (k + 1) := hK₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨i, _, hi⟩ := odd_cut_half_window_captures_all hr hcut hodd hm_pos hm_len hgt hall
  exact hmiss (i + 1) (by omega) hi

/-- If a `(2r + 1)`-digit integer `m` never appears in A303462, then its `(r + 1)`-digit
even-indexed word NEVER appears in the even-cut half-window `stream k [u .. u + r]` for all `k ≥ K`. -/
theorem missing_odd_len_forbids_even_half_window {r m : ℕ}
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r + 1)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ K : ℕ, ∀ k ≥ K, cut k % 2 = 0 →
      ∃ j : Fin (r + 1), (stream k).getD (cut k / 2 + j.val) 0 ≠ (word m).getD (2 * j.val) 0 := by
  obtain ⟨K₁, hK₁⟩ := eventually_gt m
  refine ⟨max K₁ (2 * r + 2), fun k hk heven => ?_⟩
  by_contra hall
  push Not at hall
  have hcut : 2 * r + 2 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_index k))
  have hgt : m < a (k + 1) := hK₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨i, _, hi⟩ := even_cut_half_window_captures_all hcut heven hm_pos hm_len hgt hall
  exact hmiss (i + 1) (by omega) hi

/-- Parity-locked cylinder obstruction (even length): if a `2r`-digit integer `m` never appears in
A303462, then EVERY term `a (k + 1) ≥ 10^(2r)` (`k ≥ 2r + 1`) whose first `r` odd-indexed digits
match `m` — an entire `10^(-r)` cylinder slice of every decimal shell — MUST appear exclusively at
EVEN start parity (`cut k % 2 = 0`). -/
theorem missing_even_len_locks_odd_slice_to_even_cut {r m k : ℕ} (hr : 1 ≤ r)
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hk : 2 * r + 1 ≤ k) (ha_ge : 10 ^ (2 * r) ≤ a (k + 1))
    (hmatch : ∀ j : Fin r, (W k).getD (2 * j.val + 1) 0 = (word m).getD (2 * j.val + 1) 0) :
    cut k % 2 = 0 := by
  by_contra hne
  have hodd : cut k % 2 = 1 := by omega
  have hcut : 2 * r + 1 ≤ cut k := le_trans hk (cut_ge_index k)
  have hm_lt : m < a (k + 1) := lt_of_lt_of_le (mem_Ico_of_word_len hm_pos hm_len).2 ha_ge
  have hW_ge : 2 * r ≤ (W k).length := by
    have ha_ne : a (k + 1) ≠ 0 := by have := (step k).1.1; omega
    have hlog := Nat.length_digits 10 (a (k + 1)) (by decide) ha_ne
    have hge := Nat.le_log_of_pow_le (by decide) ha_ge
    have hW : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
    omega
  obtain ⟨i, _, hi⟩ := odd_cut_self_stride_captures_all hr hcut hodd hW_ge hm_pos hm_len hm_lt hmatch
  exact hmiss (i + 1) (by omega) hi

/-- Parity-locked cylinder obstruction (odd length): if a `(2r + 1)`-digit integer `m` never appears
in A303462, then EVERY term `a (k + 1) ≥ 10^(2r + 1)` (`k ≥ 2r + 2`) whose first `r + 1`
even-indexed digits match `m` MUST appear exclusively at ODD start parity (`cut k % 2 = 1`). -/
theorem missing_odd_len_locks_even_slice_to_odd_cut {r m k : ℕ}
    (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r + 1)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hk : 2 * r + 2 ≤ k) (ha_ge : 10 ^ (2 * r + 1) ≤ a (k + 1))
    (hmatch : ∀ j : Fin (r + 1), (W k).getD (2 * j.val) 0 = (word m).getD (2 * j.val) 0) :
    cut k % 2 = 1 := by
  by_contra hne
  have heven : cut k % 2 = 0 := by omega
  have hcut : 2 * r + 2 ≤ cut k := le_trans hk (cut_ge_index k)
  have hm_lt : m < a (k + 1) := lt_of_lt_of_le (mem_Ico_of_word_len hm_pos hm_len).2 ha_ge
  have hW_ge : 2 * r + 1 ≤ (W k).length := by
    have ha_ne : a (k + 1) ≠ 0 := by have := (step k).1.1; omega
    have hlog := Nat.length_digits 10 (a (k + 1)) (by decide) ha_ne
    have hge := Nat.le_log_of_pow_le (by decide) ha_ge
    have hW : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
    omega
  obtain ⟨i, _, hi⟩ := even_cut_self_stride_captures_all hcut heven hW_ge hm_pos hm_len hm_lt hmatch
  exact hmiss (i + 1) (by omega) hi

/-! ## Length-parity equivalences and unified half-cut window recurrence criteria -/

/-- If `10 * m + 1` appears in OEIS A303462, then `m` already appeared strictly earlier. -/
theorem mul_ten_add_one_forces_earlier {m k : ℕ} (hm : 1 ≤ m) (h : a (k + 1) = 10 * m + 1) :
    ∃ i < k, a (i + 1) = m := by
  have hpre : word m ++ [1] <+: W k := by
    unfold W; rw [h, word_mul_ten_add_one m hm]
  exact prefix_nonzero_forces_earlier hm (by decide : (1 : ℕ) ≠ 0) hpre

/-- Surjectivity on even-length positive integers is equivalent to full surjectivity. -/
theorem even_len_surjective_iff_surjective :
    (∀ m : ℕ, 1 ≤ m → (word m).length % 2 = 0 → ∃ i : ℕ, 1 ≤ i ∧ a i = m) ↔
      (∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m) := by
  constructor
  · intro heven m hm
    by_cases hpar : (word m).length % 2 = 0
    · exact heven m hm hpar
    · have hlen' : (word (10 * m + 1)).length % 2 = 0 := by
        rw [word_mul_ten_add_one m hm, List.length_append, List.length_singleton]; omega
      obtain ⟨i, hi, hai⟩ := heven (10 * m + 1) (by omega) hlen'
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, _, hj⟩ := mul_ten_add_one_forces_earlier hm hai
      exact ⟨j + 1, by omega, hj⟩
  · intro hsurj m hm _; exact hsurj m hm

/-- Surjectivity on odd-length positive integers is equivalent to full surjectivity. -/
theorem odd_len_surjective_iff_surjective :
    (∀ m : ℕ, 1 ≤ m → (word m).length % 2 = 1 → ∃ i : ℕ, 1 ≤ i ∧ a i = m) ↔
      (∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m) := by
  constructor
  · intro hodd m hm
    by_cases hpar : (word m).length % 2 = 1
    · exact hodd m hm hpar
    · have hlen' : (word (10 * m + 1)).length % 2 = 1 := by
        rw [word_mul_ten_add_one m hm, List.length_append, List.length_singleton]; omega
      obtain ⟨i, hi, hai⟩ := hodd (10 * m + 1) (by omega) hlen'
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, _, hj⟩ := mul_ten_add_one_forces_earlier hm hai
      exact ⟨j + 1, by omega, hj⟩
  · intro hsurj m hm _; exact hsurj m hm

/-- Unified Odd-Cut Half-Window Recurrence Criterion: if every finite decimal word `v : Fin r → Fin 10`
(`r ≥ 1`) appears infinitely often in the half-cut window `stream k [cut k / 2 + 1 .. cut k / 2 + r]`
along odd cuts `cut k % 2 = 1`, then OEIS A303462 is surjective onto `ℕ₊`. -/
theorem odd_cut_half_window_recurrent_implies_surjective
    (hrec : ∀ (r : ℕ) (v : Fin r → Fin 10) (K : ℕ), 1 ≤ r →
      ∃ k ≥ K, cut k % 2 = 1 ∧
        ∀ j : Fin r, (stream k).getD (cut k / 2 + 1 + j.val) 0 = (v j).val) :
    ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  rw [← even_len_surjective_iff_surjective]
  intro m hm hpar
  have hlen_pos : 1 ≤ (word m).length := by
    unfold word; rw [List.length_reverse]
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  let r := (word m).length / 2
  have hr : 1 ≤ r := by omega
  have hlen : (word m).length = 2 * r := by omega
  let v : Fin r → Fin 10 := fun j =>
    ⟨(word m).getD (2 * j.val + 1) 0, by
      have hidx : 2 * j.val + 1 < (word m).length := by omega
      rw [List.getD_eq_getElem _ _ hidx]
      have hmem : (word m)[2 * j.val + 1]'hidx ∈ word m := List.getElem_mem _
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hmem)⟩
  obtain ⟨K₁, hK₁⟩ := eventually_gt m
  obtain ⟨k, hk, hodd, hmatch⟩ := hrec r v (max K₁ (2 * r + 1)) hr
  have hcut : 2 * r + 1 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_index k))
  have hgt : m < a (k + 1) := hK₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨i, _, hi⟩ := odd_cut_half_window_captures_all hr hcut hodd hm hlen hgt hmatch
  exact ⟨i + 1, by omega, hi⟩

/-- Unified Even-Cut Half-Window Recurrence Criterion: if every finite decimal word
`v : Fin (r + 1) → Fin 10` with nonzero first digit `v 0 ≠ 0` appears infinitely often in the
half-cut window `stream k [cut k / 2 .. cut k / 2 + r]` along even cuts `cut k % 2 = 0`, then
OEIS A303462 is surjective onto `ℕ₊`. -/
theorem even_cut_half_window_recurrent_implies_surjective
    (hrec : ∀ (r : ℕ) (v : Fin (r + 1) → Fin 10) (K : ℕ), (v ⟨0, Nat.succ_pos r⟩).val ≠ 0 →
      ∃ k ≥ K, cut k % 2 = 0 ∧
        ∀ j : Fin (r + 1), (stream k).getD (cut k / 2 + j.val) 0 = (v j).val) :
    ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  rw [← odd_len_surjective_iff_surjective]
  intro m hm hpar
  let r := (word m).length / 2
  have hlen : (word m).length = 2 * r + 1 := by omega
  let v : Fin (r + 1) → Fin 10 := fun j =>
    ⟨(word m).getD (2 * j.val) 0, by
      have hidx : 2 * j.val < (word m).length := by omega
      rw [List.getD_eq_getElem _ _ hidx]
      have hmem : (word m)[2 * j.val]'hidx ∈ word m := List.getElem_mem _
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hmem)⟩
  have hv0 : (v ⟨0, Nat.succ_pos r⟩).val ≠ 0 := by
    dsimp [v]; exact lead (by omega)
  obtain ⟨K₁, hK₁⟩ := eventually_gt m
  obtain ⟨k, hk, heven, hmatch⟩ := hrec r v (max K₁ (2 * r + 2)) hv0
  have hcut : 2 * r + 2 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_index k))
  have hgt : m < a (k + 1) := hK₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨i, _, hi⟩ := even_cut_half_window_captures_all hcut heven hm hlen hgt hmatch
  exact ⟨i + 1, by omega, hi⟩

/-! ## Simultaneous Benford-cone & arbitrary-modulus (`r mod q`) shell-density dichotomy -/

/-- The attained `n`-digit integers congruent to `r (mod q)`. -/
def shellAPAttained (n q r : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => x % q = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x

/-- All `n`-digit integers congruent to `r (mod q)`. -/
def shellAPTotal (n q r : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => x % q = r

private lemma ap_count_in_Ico (A L q r : ℕ) (hq : 1 ≤ q) (hr : r < q) :
    L / q ≤ ((Finset.Ico A (A + L)).filter fun x => x % q = r).card := by
  let k0 := (A + q - 1 - r) / q
  -- Wait: simpler exact formula: for each `t < L / q`, pick the unique representative of `r mod q`
  -- in `[A + t * q, A + (t + 1) * q)`.
  let f : ℕ → ℕ := fun t =>
    let base := A + t * q
    base + (r + q - base % q) % q
  have hf_mem : ∀ t ∈ Finset.range (L / q),
      f t ∈ (Finset.Ico A (A + L)).filter fun x => x % q = r := by
    intro t ht
    have ht_lt : t < L / q := Finset.mem_range.mp ht
    have hlt_q : (r + q - (A + t * q) % q) % q < q := Nat.mod_lt _ (by omega)
    have hbound : (t + 1) * q ≤ L := by
      have := Nat.div_mul_le_self L q
      have h1 : t + 1 ≤ L / q := by omega
      exact (Nat.mul_le_mul_right q h1).trans this
    have hhi : f t < A + L := by
      dsimp [f]; nlinarith
    have hlo : A ≤ f t := by dsimp [f]; omega
    have hmod : f t % q = r := by
      dsimp [f]
      have hb_lt : (A + t * q) % q < q := Nat.mod_lt _ (by omega)
      by_cases hle : (A + t * q) % q ≤ r
      · have hsub : (r + q - (A + t * q) % q) % q = r - (A + t * q) % q := by
          have : r + q - (A + t * q) % q = (r - (A + t * q) % q) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have hdiv := Nat.div_add_mod (A + t * q) q
        have hrew : A + t * q + (r - (A + t * q) % q) = q * ((A + t * q) / q) + r := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · have hsub : (r + q - (A + t * q) % q) % q = r + q - (A + t * q) % q :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have hdiv := Nat.div_add_mod (A + t * q) q
        have hrew : A + t * q + (r + q - (A + t * q) % q) = q * ((A + t * q) / q + 1) + r := by
          rw [mul_add, mul_one]; omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hmod⟩
  have hf_inj : Set.InjOn f (Finset.range (L / q)) := by
    intro t₁ _ t₂ _ heq
    have h1 : A + t₁ * q ≤ f t₁ ∧ f t₁ < A + (t₁ + 1) * q := by
      dsimp [f]; have := Nat.mod_lt (r + q - (A + t₁ * q) % q) (by omega : 0 < q)
      exact ⟨Nat.le_add_right _ _, by nlinarith⟩
    have h2 : A + t₂ * q ≤ f t₂ ∧ f t₂ < A + (t₂ + 1) * q := by
      dsimp [f]; have := Nat.mod_lt (r + q - (A + t₂ * q) % q) (by omega : 0 < q)
      exact ⟨Nat.le_add_right _ _, by nlinarith⟩
    rw [heq] at h1
    nlinarith
  calc L / q = (Finset.range (L / q)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.Ico A (A + L)).filter fun x => x % q = r).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- Benford-CRT shell exclusion: if a single `d`-digit positive integer `m` never appears in
OEIS A303462, then for EVERY modulus `q ≥ 1`, EVERY residue `r < q`, and EVERY shell width
`n ≥ d + 1`, the attained count in `{x ∈ [10^(n - 1), 10^n) : x % q = r}` drops by at least
`9 * 10^(n - d - 1) / q`. -/
theorem missing_ap_shell_drop {m d n q r : ℕ} (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ m)
    (hhi : m < 10 ^ d) (hn : d + 1 ≤ n) (hq : 1 ≤ q) (hr : r < q)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    (shellAPAttained n q r).card + (9 * 10 ^ (n - d - 1)) / q ≤ (shellAPTotal n q r).card := by
  have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
  let t := n - d
  have ht : 1 ≤ t := by omega
  let A := (10 * m + 1) * 10 ^ (t - 1)
  let L := 9 * 10 ^ (t - 1)
  have hAL : A + L = (10 * m + 10) * 10 ^ (t - 1) := by dsimp [A, L]; ring
  let hole := (Finset.Ico A (A + L)).filter fun x => x % q = r
  have hhole_sub : hole ⊆ shellAPTotal n q r := by
    intro x hx
    obtain ⟨hxI, hxmod⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hxI
    rw [hAL] at hxhi
    have hpow_lo : 10 ^ (n - 1) ≤ A := by
      have h1 : 10 ^ d ≤ 10 * m + 1 := by
        have : 10 ^ d = 10 * 10 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        omega
      calc 10 ^ (n - 1) = 10 ^ d * 10 ^ (t - 1) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ (10 * m + 1) * 10 ^ (t - 1) := Nat.mul_le_mul_right _ h1
    have hpow_hi : (10 * m + 10) * 10 ^ (t - 1) ≤ 10 ^ n := by
      have h1 : 10 * m + 10 ≤ 10 * 10 ^ d := by omega
      calc (10 * m + 10) * 10 ^ (t - 1) ≤ (10 * 10 ^ d) * 10 ^ (t - 1) :=
            Nat.mul_le_mul_right _ h1
        _ = 10 ^ n := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpow_lo.trans hxlo, lt_of_lt_of_le hxhi hpow_hi⟩, hxmod⟩
  have hdisj : Disjoint (shellAPAttained n q r) hole := by
    rw [Finset.disjoint_left]
    intro x hxAtt hxHole
    obtain ⟨_, _, i, hi, hai⟩ := Finset.mem_filter.mp hxAtt
    obtain ⟨hxI, _⟩ := Finset.mem_filter.mp hxHole
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hxI
    rw [hAL] at hxhi
    exact missing_kills_prefix_cone hm_pos hmiss ht hxlo hxhi i hi hai
  have hunion_sub : shellAPAttained n q r ∪ hole ⊆ shellAPTotal n q r := by
    apply Finset.union_subset _ hhole_sub
    intro x hx
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hcard_union : (shellAPAttained n q r).card + hole.card ≤ (shellAPTotal n q r).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  have hhole_lb : (9 * 10 ^ (n - d - 1)) / q ≤ hole.card := by
    have : n - d - 1 = t - 1 := by omega
    rw [this]
    exact ap_count_in_Ico A L q r hq hr
  omega

private lemma ap_count_upper_in_Ico (A L q r : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ico A (A + L)).filter fun x => x % q = r).card ≤ L / q + 2 := by
  let g : ℕ → ℕ := fun x => x / q - A / q
  have hg_mem : ∀ x ∈ (Finset.Ico A (A + L)).filter fun x => x % q = r,
      g x ∈ Finset.range (L / q + 2) := by
    intro x hx
    obtain ⟨hxI, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hxI
    apply Finset.mem_range.mpr
    have hq_pos : 0 < q := by omega
    have hA_lt : A < q * (A / q + 1) := by have := Nat.div_add_mod A q; have := Nat.mod_lt A hq_pos; nlinarith
    have hL_lt : L < q * (L / q + 1) := by have := Nat.div_add_mod L q; have := Nat.mod_lt L hq_pos; nlinarith
    have hx_lt : x < q * (A / q + L / q + 2) := by nlinarith
    have hx_div : x / q < A / q + L / q + 2 := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by linarith)
    dsimp [g]
    exact (tsub_lt_iff_left (Nat.div_le_div_right hxlo)).mpr (by linarith)
  have hg_inj : Set.InjOn g ((Finset.Ico A (A + L)).filter fun x => x % q = r) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx1I, hx1m⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨hx2I, hx2m⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
    have h1 : A / q ≤ x₁ / q := Nat.div_le_div_right (Finset.mem_Ico.mp hx1I).1
    have h2 : A / q ≤ x₂ / q := Nat.div_le_div_right (Finset.mem_Ico.mp hx2I).1
    have hdiv : x₁ / q = x₂ / q := by dsimp [g] at heq; omega
    rw [← Nat.div_add_mod x₁ q, ← Nat.div_add_mod x₂ q, hdiv, hx1m, hx2m]
  calc ((Finset.Ico A (A + L)).filter fun x => x % q = r).card
      ≤ (Finset.range (L / q + 2)).card := Finset.card_le_card_of_injOn g hg_mem hg_inj
    _ = L / q + 2 := Finset.card_range _

private lemma pow_ten_ge_linear (k : ℕ) : k ≤ 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]; omega

/-- Arithmetic-Progression Shell-Density Dichotomy: for ANY FIXED modulus `q ≥ 1` and residue
`r < q`, OEIS A303462 is surjective onto `ℕ₊` IF AND ONLY IF the single arithmetic progression
`r (mod q)` has upper decimal-shell density `1` inside its class
(`∀ N₀ D ≥ 1, ∃ n ≥ N₀, (D - 1) * |shellAPTotal n q r| < D * |shellAPAttained n q r|`). -/
theorem ap_shell_upper_density_one_iff_surjective {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    (∀ N₀ D : ℕ, 1 ≤ D → ∃ n ≥ N₀,
      (D - 1) * (shellAPTotal n q r).card < D * (shellAPAttained n q r).card) ↔
      (∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m) := by
  constructor
  · intro hdens m hm
    by_contra hno
    push Not at hno
    let d := (Nat.digits 10 m).length
    have hd : 1 ≤ d := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    have hm_word : (word m).length = d := by unfold word; simp [d]
    obtain ⟨hlo, hhi⟩ := mem_Ico_of_word_len hm hm_word
    let D := 2 * 10 ^ d
    have hD : 1 ≤ D := by dsimp [D]; have := Nat.one_le_pow d 10 (by decide); omega
    obtain ⟨n, hn, hstrict⟩ := hdens (d + q + 3) D hD
    have hn_d1 : d + 1 ≤ n := by omega
    have hdrop := missing_ap_shell_drop hd hlo hhi hn_d1 hq hr hno
    let M := 9 * 10 ^ (n - d - 1)
    have hshell_eq : 10 ^ (n - 1) + 9 * 10 ^ (n - 1) = 10 ^ n := by
      have : 10 ^ n = 10 * 10 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
    have htot_ub : (shellAPTotal n q r).card ≤ (9 * 10 ^ (n - 1)) / q + 2 := by
      unfold shellAPTotal
      rw [← hshell_eq]
      exact ap_count_upper_in_Ico (10 ^ (n - 1)) (9 * 10 ^ (n - 1)) q r hq
    have h9pow : 9 * 10 ^ (n - 1) = 10 ^ d * M := by
      dsimp [M]
      rw [show 10 ^ d * (9 * 10 ^ (n - d - 1)) = 9 * (10 ^ d * 10 ^ (n - d - 1)) by ring, ← pow_add]
      congr 2; omega
    have hq_pos : 0 < q := by omega
    have hM_ge : 900 * q ≤ M := by
      have h1 : q + 2 ≤ n - d - 1 := by omega
      have h2 : 10 ^ (q + 2) ≤ 10 ^ (n - d - 1) := Nat.pow_le_pow_right (by decide) h1
      have h3 : 100 * q ≤ 10 ^ (q + 2) := by
        rw [pow_add, show 10 ^ 2 = 100 by decide]
        have := pow_ten_ge_linear q
        nlinarith
      dsimp [M]; nlinarith
    have hMq_ge : 900 ≤ M / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by linarith)
    have hdiv_ub : (10 ^ d * M) / q ≤ 10 ^ d * (M / q + 1) := by
      have hM_lt : M < q * (M / q + 1) := by
        have := Nat.div_add_mod M q; have := Nat.mod_lt M hq_pos; nlinarith
      have hmul_lt : 10 ^ d * M < q * (10 ^ d * (M / q + 1)) := by
        have hpos10 : 0 < 10 ^ d := by positivity
        nlinarith
      exact le_of_lt ((Nat.div_lt_iff_lt_mul hq_pos).mpr (by linarith))
    have h10d_ge : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by decide)
    have htot_le_2 : (shellAPTotal n q r).card ≤ D * (M / q) := by
      rw [h9pow] at htot_ub
      dsimp [D]
      nlinarith
    have hD_mul : D * (shellAPAttained n q r).card + D * (M / q) ≤ D * (shellAPTotal n q r).card := by
      have h1 : (shellAPAttained n q r).card + M / q ≤ (shellAPTotal n q r).card := hdrop
      nlinarith
    have hD_sub : (D - 1) * (shellAPTotal n q r).card + (shellAPTotal n q r).card =
        D * (shellAPTotal n q r).card := by
      cases hD_eq : D with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  · intro hsurj N₀ D hD
    let n := max N₀ (q + 2)
    refine ⟨n, le_max_left _ _, ?_⟩
    have hn_ge : q + 2 ≤ n := le_max_right _ _
    have heq : shellAPAttained n q r = shellAPTotal n q r := by
      ext x
      simp only [shellAPAttained, shellAPTotal, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hI, hmod, _⟩; exact ⟨hI, hmod⟩
      · rintro ⟨hI, hmod⟩
        have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hI.1
        exact ⟨hI, hmod, hsurj x hx1⟩
    have hshell_eq : 10 ^ (n - 1) + 9 * 10 ^ (n - 1) = 10 ^ n := by
      have : 10 ^ n = 10 * 10 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
    have htot_pos : 1 ≤ (shellAPTotal n q r).card := by
      have hlb : (9 * 10 ^ (n - 1)) / q ≤ (shellAPTotal n q r).card := by
        unfold shellAPTotal; rw [← hshell_eq]
        exact ap_count_in_Ico (10 ^ (n - 1)) (9 * 10 ^ (n - 1)) q r hq hr
      have hq_le : q ≤ 9 * 10 ^ (n - 1) := by
        have h1 : q ≤ 10 ^ q := pow_ten_ge_linear q
        have h2 : 10 ^ q ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hdiv_pos : 1 ≤ (9 * 10 ^ (n - 1)) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    rw [heq]
    have : (D - 1) * (shellAPTotal n q r).card + (shellAPTotal n q r).card =
        D * (shellAPTotal n q r).card := by
      cases D with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega

end
end Suffix303

#print axioms Suffix303.eventually_gt
#print axioms Suffix303.odd_cut_half_window_captures_all
#print axioms Suffix303.even_cut_half_window_captures_all
#print axioms Suffix303.odd_cut_self_stride_captures_all
#print axioms Suffix303.even_cut_self_stride_captures_all
#print axioms Suffix303.missing_even_len_forbids_odd_half_window
#print axioms Suffix303.missing_odd_len_forbids_even_half_window
#print axioms Suffix303.missing_even_len_locks_odd_slice_to_even_cut
#print axioms Suffix303.missing_odd_len_locks_even_slice_to_odd_cut
#print axioms Suffix303.mul_ten_add_one_forces_earlier
#print axioms Suffix303.even_len_surjective_iff_surjective
#print axioms Suffix303.odd_len_surjective_iff_surjective
#print axioms Suffix303.odd_cut_half_window_recurrent_implies_surjective
#print axioms Suffix303.even_cut_half_window_recurrent_implies_surjective
#print axioms Suffix303.missing_ap_shell_drop
#print axioms Suffix303.ap_shell_upper_density_one_iff_surjective
