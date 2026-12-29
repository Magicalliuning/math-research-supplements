import Frequency

/-!
# Sharpening the unconditional frequency of repeated trailing-zero counts: 1/128 → 1/24
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Reuses `Sum301.Packing.congestion` and `Sum301.Packing.enough_starts` from
`Frequency.lean` / `SparseCost.lean` with the Pell convergent `α = 99/70` of `√2`
(`99^2 = 9801 = 2 * 70^2 + 1`), achieving the sharpest integer constant `24`
(`limsup (repeated a n).card / n ≥ 1/24 ≈ 4.167%`, a 5.33× improvement over `1/128`).
Does not modify any previously verified module.
-/

namespace Sum301.SharpFrequency
open scoped Classical
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroOrder Sum301.Packing

/-- Quadratic digit-length lower bound needing only `Bad` density `≤ 1/3`
(instead of `1/100` in `Quadratic.lean`). -/
theorem quadratic_third {a v : ℕ → ℕ} (large : ∀ i, v i < (D (a i)).length)
    (m : ℕ) (few : 3 * (Bad v (3 * m) (3 * m)).card ≤ 3 * m) :
    m * m ≤ (digitStr a (3 * m)).length := by
  let T := Finset.range (3 * m)
  let A := T.filter (fun i => Single v (3 * m) i ∧ v i < m)
  let B := T.filter (fun i => m ≤ v i)
  have h : T ⊆ Bad v (3 * m) (3 * m) ∪ A ∪ B := by
    intro i hi
    by_cases hs : Single v (3 * m) i
    · by_cases he : v i < m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hs, he⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hs⟩))
  have bound : A.card ≤ m := by
    have sub : A.image v ⊆ Finset.range m := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
    have inj : Set.InjOn v ↑A := by
      intro i hi j hj e
      exact (Finset.mem_filter.mp hi).2.1 j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) e
    have := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj, Finset.card_range] at this
  have cost := (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  have size : T.card = 3 * m := Finset.card_range _
  have rich : m ≤ B.card := by omega
  have eq (n : ℕ) : (digitStr a n).length = ∑ i ∈ Finset.range n, (D (a i)).length := by
    induction n with
    | zero => simp [digitStr]
    | succ j ih => rw [step a, List.length_append, Finset.sum_range_succ, ih]
  rw [eq]
  calc
    m * m ≤ B.card * m := Nat.mul_le_mul_right _ rich
    _ = ∑ _i ∈ B, m := by simp
    _ ≤ ∑ i ∈ B, (D (a i)).length := by
      apply Finset.sum_le_sum
      exact fun i hi => (Finset.mem_filter.mp hi).2.trans (large i).le
    _ ≤ ∑ i ∈ Finset.range (3 * m), (D (a i)).length :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)

/-- Sharp doubling bound using `α = 99/70` (`2 - 99/70 = 41/70`, `4900 * M ≤ 9802 * n`):
if `24 * (Bad v M M).card ≤ M`, then `len((99*n+69)/70) ≤ 2 * len(n)` whenever `4 * len(n) < len(M)`. -/
theorem upper_24 {a v : ℕ → ℕ} {r R : ℕ} (H : Laws a v r R)
    (n M : ℕ) (hn : 10000 * (R + 5) ≤ n) (nm : n ≤ M) (mm : 4900 * M ≤ 9802 * n)
    (few : 24 * (Bad v M M).card ≤ M)
    (large : 4 * (digitStr a n).length < (digitStr a M).length) :
    (digitStr a ((99 * n + 69) / 70)).length ≤ 2 * (digitStr a n).length := by
  by_contra! violation
  have ex : ∃ m, 2 * (digitStr a n).length < (digitStr a m).length :=
    ⟨M, lt_of_le_of_lt (by omega) large⟩
  let m := Nat.find ex
  have h : 2 * (digitStr a n).length < (digitStr a m).length := Nat.find_spec ex
  have early : m ≤ (99 * n + 69) / 70 := Nat.find_min' ex violation
  have low : m ≤ M := Nat.find_min' ex (lt_of_le_of_lt (by omega) large)
  have prior : ∀ l < m, (digitStr a l).length ≤ 2 * (digitStr a n).length :=
    fun _ h' => le_of_not_gt (Nat.find_min ex h')
  have key := congestion H n m M nm low large prior h
  have start := enough_starts v M R n
  have small := bad_mono v nm
  have small' := bad_mono v low
  omega

/-- Growth-clash lemma for the Pell ratio `α = 99/70`: if at every large `n`,
either `F(⌈99n/70⌉) ≤ 2 F(n)` or `F(⌈99⌈99n/70⌉/70⌉) ≤ 4 F(n)`, this contradicts
`n^2 ≤ 10 F(n)` because `2 * 70^2 < 99^2` and `4 * 4900^2 < 9801^2`. -/
theorem clash_pell_or (F : ℕ → ℕ) (L : ℕ)
    (lower : ∀ n ≥ L, n * n ≤ 10 * F n)
    (step : ∀ n ≥ L,
      let n1 := (99 * n + 69) / 70
      let n2 := (99 * n1 + 69) / 70
      F n1 ≤ 2 * F n ∨ F n2 ≤ 4 * F n) : False := by
  let L' := max L 100000
  have ex : ∃ k : ℕ, ∃ n ≥ L', 100000 * F n < k * (n * n) := by
    refine ⟨100000 * F L' + 1, L', le_rfl, ?_⟩
    have hn_pos : 0 < L' * L' := by dsimp [L']; positivity
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hn_pos)
  let k := Nat.find ex
  obtain ⟨n, hn, hn'⟩ := Nat.find_spec ex
  change 100000 * F n < k * (n * n) at hn'
  have hlo := lower n ((le_max_left L 100000).trans hn)
  have hk_big : 10000 ≤ k := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right (n * n) (show k ≤ 9999 by omega)
    nlinarith
  let n1 := (99 * n + 69) / 70
  let n2 := (99 * n1 + 69) / 70
  have hn1_ge : L' ≤ n1 := by dsimp [n1]; omega
  have hn2_ge : L' ≤ n2 := by dsimp [n2]; omega
  have hlin1 : 99 * n ≤ 70 * n1 := by dsimp [n1]; omega
  have hlin2 : 9801 * n ≤ 4900 * n2 := by
    have h2 : 99 * n1 ≤ 70 * n2 := by dsimp [n2]; omega
    nlinarith
  rcases step n ((le_max_left L 100000).trans hn) with hup1 | hup2
  · have hsq : 9801 * (n * n) ≤ 4900 * (n1 * n1) := by
      have h1 : (99 * n)^2 ≤ (70 * n1)^2 := Nat.pow_le_pow_left hlin1 2
      nlinarith
    have hcoeff : 9800 * k ≤ (k - 1) * 9801 := by omega
    have hmul : 4900 * (100000 * F n1) < 4900 * ((k - 1) * (n1 * n1)) := by
      calc
        4900 * (100000 * F n1) ≤ 4900 * (100000 * (2 * F n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hup1)
        _ = 9800 * (100000 * F n) := by ring
        _ < 9800 * (k * (n * n)) := Nat.mul_lt_mul_of_pos_left hn' (by decide)
        _ = (9800 * k) * (n * n) := by ring
        _ ≤ ((k - 1) * 9801) * (n * n) := Nat.mul_le_mul_right _ hcoeff
        _ = (k - 1) * (9801 * (n * n)) := by ring
        _ ≤ (k - 1) * (4900 * (n1 * n1)) := Nat.mul_le_mul_left _ hsq
        _ = 4900 * ((k - 1) * (n1 * n1)) := by ring
    exact Nat.find_min ex (Nat.sub_lt (by omega) (by decide))
      ⟨n1, hn1_ge, Nat.lt_of_mul_lt_mul_left hmul⟩
  · have hsq : 96059601 * (n * n) ≤ 24010000 * (n2 * n2) := by
      have h1 : (9801 * n)^2 ≤ (4900 * n2)^2 := Nat.pow_le_pow_left hlin2 2
      nlinarith
    have hcoeff : 96040000 * k ≤ (k - 1) * 96059601 := by omega
    have hmul : 24010000 * (100000 * F n2) < 24010000 * ((k - 1) * (n2 * n2)) := by
      calc
        24010000 * (100000 * F n2) ≤ 24010000 * (100000 * (4 * F n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hup2)
        _ = 96040000 * (100000 * F n) := by ring
        _ < 96040000 * (k * (n * n)) := Nat.mul_lt_mul_of_pos_left hn' (by decide)
        _ = (96040000 * k) * (n * n) := by ring
        _ ≤ ((k - 1) * 96059601) * (n * n) := Nat.mul_le_mul_right _ hcoeff
        _ = (k - 1) * (96059601 * (n * n)) := by ring
        _ ≤ (k - 1) * (24010000 * (n2 * n2)) := Nat.mul_le_mul_left _ hsq
        _ = 24010000 * ((k - 1) * (n2 * n2)) := by ring
    exact Nat.find_min ex (Nat.sub_lt (by omega) (by decide))
      ⟨n2, hn2_ge, Nat.lt_of_mul_lt_mul_left hmul⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem positive_upper_24 {a v : ℕ → ℕ} {r R : ℕ} (H : Laws a v r R) (N : ℕ) :
    ∃ n ≥ N, n < 24 * (Bad v n n).card := by
  by_contra! small
  let L := max (N + 10000 * (R + 5)) 100000
  have big (i : ℕ) : v i < (D (a i)).length := by
    have lo := Nat.le_of_dvd (H.valid.1 i) (H.ord i).1
    simp only [D, List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr lo
  apply clash_pell_or (fun i => (digitStr a i).length) (3 * L)
  · intro n hn
    have hL_le : L ≤ n := by omega
    have hN_L : N + 10000 * (R + 5) ≤ L := le_max_left _ _
    have h100_L : 100000 ≤ L := le_max_right _ _
    let m := n / 3
    have h3m : 3 * m ≤ n := Nat.mul_div_le n 3
    have h3 : n ≤ 3 * m + 2 := by dsimp [m]; omega
    have hN : N ≤ 3 * m := by omega
    have few := small (3 * m) hN
    have hq := quadratic_third big m (by omega)
    have hmono := length_mono a h3m
    have hn_100 : 100000 ≤ n := h100_L.trans hL_le
    have hsq_le : n * n ≤ 10 * (m * m) := by nlinarith
    exact hsq_le.trans (Nat.mul_le_mul_left 10 (hq.trans hmono))
  · intro n hn
    let n1 := (99 * n + 69) / 70
    let M := (99 * n1 + 69) / 70
    by_cases hjump : 4 * (digitStr a n).length < (digitStr a M).length
    · left
      have hL_le : L ≤ n := by omega
      have hN_L : N + 10000 * (R + 5) ≤ L := le_max_left _ _
      have h100_L : 100000 ≤ L := le_max_right _ _
      have hn_big : 100000 ≤ n := h100_L.trans hL_le
      have hsmall : 10000 * (R + 5) ≤ n := (Nat.le_add_left _ N).trans (hN_L.trans hL_le)
      have hnm : n ≤ M := by
        have h1 : n ≤ n1 := by dsimp [n1]; omega
        have h2 : n1 ≤ M := by dsimp [M]; omega
        omega
      have hmm : 4900 * M ≤ 9802 * n := by
        have h1 : 70 * n1 ≤ 99 * n + 69 := Nat.mul_div_le (99 * n + 69) 70
        have h2 : 70 * M ≤ 99 * n1 + 69 := Nat.mul_div_le (99 * n1 + 69) 70
        nlinarith
      have few := small M ((Nat.le_add_right N _).trans (hN_L.trans (hL_le.trans hnm)))
      exact upper_24 H n M hsmall hnm hmm few hjump
    · right; exact le_of_not_gt hjump

theorem greedy_frequency_24 {a v : ℕ → ℕ} (ha : IsLexEarliest a)
    (ord : ∀ i, Exact (a i) (v i)) (N : ℕ) :
    ∃ n ≥ N, n < 24 * (Bad v n n).card := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have lead : ∀ i ≥ 11, (digitStr a (i + 1)).length < (digitStr (sums a) i).length := by
    intro i hi
    have base : (digitStr a (11 + 1)).length < (digitStr (sums a) 11).length := by
      rw [(Sum301.Trace.seed_correct ha).2.2.2.1, List.length_append]
      exact Nat.lt_add_of_pos_right (by decide)
    have hm := Inventory.lead_monotone a hi
    omega
  exact positive_upper_24 (a := a) (v := v) (r := 12) (R := 12)
    ⟨hv, Inventory.guards ha hv, ord, le_rfl, fun i hi => lead i (by omega)⟩ N

/-- Sharpened unconditional frequency bound on A301743: infinitely many `n`
satisfy `(repeated a n).card > n / 24` (density `> 4.167%`, improving `1/128`
by a factor of `5.33×`). -/
theorem repeated_frequency_24 {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ n ≥ N, n < 24 * (repeated a n).card := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let v (i) := trailing (a i)
  obtain ⟨n, hn, h⟩ := greedy_frequency_24 (v := v) ha (fun i => trailing_exact (hv.1 i)) N
  have sub : Bad v n n ⊆ repeated a n := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    unfold Single at h2
    push Not at h2
    obtain ⟨j, hj, he, hne⟩ := h2
    exact Finset.mem_filter.mpr ⟨h1, j, hj, Ne.symm hne, he.symm⟩
  exact ⟨n, hn, h.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card sub))⟩

end Sum301.SharpFrequency
