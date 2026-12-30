import PrefixDensityClosure

/-!
# General word-avoidance density collapse, positive-density disjunctivity,
unbounded `v10`, and universal modular exclusion on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Proves general, sharp block-avoidance density bounds for arbitrary base-10 words
and applies them unconditionally to post-seed prefix trees and OEIS A301743:

1. **Exact block-avoidance counting & zero-density collapse (`ofDigits_inj_of_same_len`,
   `digits_exact_len_split`, `card_avoid_word_exact_len_le`, `avoid_word_zero_density`,
   `not_tail_infix_implies_not_rep_infix`, `avoid_tail_word_zero_density`)**:
   - For ANY nonempty decimal word `w` (`0 < w.length`, digits `< 10`), the number of
     exact-length `q * |w| + r` integers avoiding `w` as an infix of `D x` is at most
     `10 ^ r * (10 ^ |w| - 1) ^ q`.
   - Consequently, both `{x < 10^n : ¬ w <:+: D x}` and the tail-avoiding set
     `{x < 10^n : ¬ w <:+: (D x).drop L}` have asymptotic density `0` in `[0, 10^n)`.

2. **Positive lower prefix density forces infinite term-level word recurrence and raw
   disjunctivity (`pos_density_implies_term_infix_io`, `pos_density_implies_tail_infix_io`,
   `pos_density_implies_raw_disjunctive`)**:
   - For ANY sequence `a : ℕ → ℕ` whose post-seed prefixes have positive lower (or upper)
     density (`∃ c > 0, ∀ n, 10^n ≤ c * |prefSet (postSeedPref a) n|`), EVERY finite decimal
     word `w` appears as an infix of `(D (a i)).drop L` for infinitely many `i`!

3. **Unbounded trailing zeroes `10 ^ r ∣ a i` on OEIS A301743
   (`eventual_not_dvd_pow10_forbids_zero_run_tail`,
   `eventual_not_dvd_pow10_implies_zero_prefix_density`,
   `eventual_not_dvd_pow10_implies_not_fullGrowth`,
   `pos_density_implies_v10_unbounded`, `fullGrowth_implies_v10_unbounded`)**:
   - If `∀ i ≥ N, ¬ (10 ^ r ∣ a i)` for ANY `r ≥ 1`, then past a fixed left-index `L`,
     no `a i` (`i ≥ max 12 N`) contains the word `List.replicate r 0 ++ [1]`, forcing
     asymptotic prefix density `0` AND `¬ FullGrowth (Set.range a)`.
   - Contrapositively, BOTH positive lower prefix density AND `FullGrowth (Set.range a)`
     independently force `∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i`!

4. **Universal modular exclusion for ALL `q ≥ 2` and ALL residues `c`
   (`eventual_const_mod_forbids_pair_tail`,
   `eventual_const_mod_implies_zero_prefix_density`,
   `eventual_const_mod_implies_not_fullGrowth`,
   `pos_density_rules_out_eventual_const_mod`, `fullGrowth_rules_out_eventual_const_mod`)**:
   - If `∀ i ≥ N, a i % q = c % q` (`q ≥ 2`), then past left-index `L`, at least one of
     the two 2-digit words `[1, 1]` or `[2, 1]` is permanently forbidden in `(D (a i)).drop L`,
     forcing asymptotic prefix density `0` AND `¬ FullGrowth (Set.range a)` for EVERY
     `q ≥ 2` and EVERY residue `c`!
-/

namespace Sum301.TailWordAvoidance

open OMA.S_oeis_a301743
open Sum301
open Sum301.StuckTransfer
open Sum301.PrefixDensityClosure
open scoped Classical

private abbrev D (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-! ### Part 1: Exact base-10 block-avoidance counting and zero-density collapse -/

/-- `Nat.ofDigits 10` is injective on digit lists of equal length with entries `< 10`. -/
theorem ofDigits_inj_of_same_len : ∀ {u v : List ℕ},
    u.length = v.length → (∀ d ∈ u, d < 10) → (∀ d ∈ v, d < 10) →
    Nat.ofDigits 10 u = Nat.ofDigits 10 v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hlen _ _ _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u' ih =>
    intro v hlen hu hv heq
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [Nat.ofDigits_cons] at heq
      have ha : a < 10 := hu a (List.mem_cons_self)
      have hb : b < 10 := hv b (List.mem_cons_self)
      have hab : a = b := by omega
      have hrest : Nat.ofDigits 10 u' = Nat.ofDigits 10 v' := by omega
      have hu' : ∀ d ∈ u', d < 10 := fun d hd => hu d (List.mem_cons_of_mem a hd)
      have hv' : ∀ d ∈ v', d < 10 := fun d hd => hv d (List.mem_cons_of_mem b hd)
      rw [hab, ih hlen hu' hv' hrest]

private theorem ofDigits_lt_pow_len {u : List ℕ} (hu : ∀ d ∈ u, d < 10) :
    Nat.ofDigits 10 u < 10 ^ u.length := by
  induction u with
  | nil => simp
  | cons d t ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d < 10 := hu d List.mem_cons_self
    have ht : Nat.ofDigits 10 t < 10 ^ t.length := ih (fun c hc => hu c (List.mem_cons_of_mem d hc))
    omega

private theorem ofDigits_append_replicate_zero (l : List ℕ) (k : ℕ) :
    Nat.ofDigits 10 (l ++ List.replicate k 0) = Nat.ofDigits 10 l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ihk]
      simp
  | cons d t ih =>
    rw [List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_cons, ih]

private theorem pad_D_ofDigits_eq {w : List ℕ} (hw : ∀ d ∈ w, d < 10) :
    let r := Nat.ofDigits 10 w.reverse
    List.replicate (w.length - (D r).length) 0 ++ D r = w := by
  intro r
  have hr_lt : r < 10 ^ w.length := by
    have h1 := ofDigits_lt_pow_len (u := w.reverse) (fun d hd => hw d (List.mem_reverse.mp hd))
    simpa [List.length_reverse] using h1
  have hlen_r : (D r).length ≤ w.length := by
    simpa [D, List.length_reverse] using (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hr_lt
  have hrev_eq : (List.replicate (w.length - (D r).length) 0 ++ D r).reverse = w.reverse := by
    apply ofDigits_inj_of_same_len
    · rw [List.length_reverse, List.length_append, List.length_replicate, List.length_reverse,
        List.length_reverse]
      dsimp only [D] at hlen_r
      rw [List.length_reverse] at hlen_r
      omega
    · intro d hd
      rw [List.mem_reverse, List.mem_append] at hd
      rcases hd with h0 | hdig
      · rw [List.mem_replicate.mp h0 |>.2]; decide
      · exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hdig)
    · intro d hd
      exact hw d (List.mem_reverse.mp hd)
    · rw [List.reverse_append, List.reverse_replicate]
      dsimp only [D]
      rw [List.reverse_reverse, ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  exact List.reverse_injective hrev_eq

/-- Exact decimal block decomposition for an integer of length `ℓ + m` (`ℓ ≥ 1`, `m ≥ 1`). -/
theorem digits_exact_len_split {x ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hlen : (D x).length = ℓ + m) :
    0 < x / 10 ^ m ∧ (D (x / 10 ^ m)).length = ℓ ∧
      D x = D (x / 10 ^ m) ++ List.replicate (m - (D (x % 10 ^ m)).length) 0 ++ D (x % 10 ^ m) := by
  have hx_lt : x < 10 ^ (ℓ + m) := by
    have h1 : (Nat.digits 10 x).length ≤ ℓ + m := by simpa [D] using hlen.le
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp h1
  have hx_ge : 10 ^ (ℓ + m - 1) ≤ x := by
    by_contra! hlt
    have h1 : (Nat.digits 10 x).length ≤ ℓ + m - 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hlt
    have h2 : (D x).length ≤ ℓ + m - 1 := by simpa [D] using h1
    omega
  have hq_ge : 10 ^ (ℓ - 1) ≤ x / 10 ^ m := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    rw [← pow_add, show ℓ - 1 + m = ℓ + m - 1 by omega]
    exact hx_ge
  have hq_pos : 0 < x / 10 ^ m := lt_of_lt_of_le (by positivity) hq_ge
  have hq_lt : x / 10 ^ m < 10 ^ ℓ := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
    rw [← pow_add]
    exact hx_lt
  have hq_len : (D (x / 10 ^ m)).length = ℓ := by
    have hle : (Nat.digits 10 (x / 10 ^ m)).length ≤ ℓ :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hq_lt
    have hge : ℓ ≤ (Nat.digits 10 (x / 10 ^ m)).length := by
      by_contra! hlt
      have h1 : (Nat.digits 10 (x / 10 ^ m)).length ≤ ℓ - 1 := by omega
      have h2 : x / 10 ^ m < 10 ^ (ℓ - 1) :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp h1
      omega
    simpa [D] using le_antisymm hle hge
  have hr_lt : x % 10 ^ m < 10 ^ m := Nat.mod_lt x (by positivity)
  have hr_len : (Nat.digits 10 (x % 10 ^ m)).length ≤ m :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hr_lt
  have happ := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := m - (Nat.digits 10 (x % 10 ^ m)).length) (n := x % 10 ^ m) (by decide) hq_pos
  rw [Nat.add_sub_of_le hr_len, Nat.mod_add_div] at happ
  refine ⟨hq_pos, hq_len, ?_⟩
  dsimp only [D]
  rw [← happ, List.reverse_append, List.reverse_append, List.reverse_replicate,
    List.length_reverse, List.append_assoc]

/-- Set of integers with exact decimal length `n` avoiding `w` as a contiguous infix. -/
noncomputable def avoidExactLen (w : List ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun x => (D x).length = n ∧ ¬ w <:+: D x)

/-- **Exact block-avoidance cardinality bound**:
for any nonempty decimal word `w` (`0 < w.length`, digits `< 10`),
`(avoidExactLen w (q * w.length + r)).card ≤ 10 ^ r * (10 ^ w.length - 1) ^ q`. -/
theorem card_avoid_word_exact_len_le {w : List ℕ} (hne : 0 < w.length) (hw : ∀ d ∈ w, d < 10)
    (q r : ℕ) :
    (avoidExactLen w (q * w.length + r)).card ≤ 10 ^ r * (10 ^ w.length - 1) ^ q := by
  let m := w.length
  induction q with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, pow_zero, Nat.mul_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ q ih =>
    have hstep_eq : (q + 1) * m + r = (q * m + r) + m := by ring
    change (avoidExactLen w ((q + 1) * m + r)).card ≤ 10 ^ r * (10 ^ m - 1) ^ (q + 1)
    rw [hstep_eq]
    by_cases h0 : q * m + r = 0
    · have hq0 : q = 0 := by
        by_contra hqn
        have : 1 ≤ q * m := Nat.mul_pos (Nat.pos_of_ne_zero hqn) hne
        omega
      have hr0 : r = 0 := by omega
      subst hq0; subst hr0
      simp only [Nat.zero_mul, Nat.zero_add, pow_zero, one_mul, pow_one]
      have hsub : avoidExactLen w m ⊆ Finset.Ico (10 ^ (m - 1)) (10 ^ m) := by
        intro x hx
        obtain ⟨hx_rng, hlen, _⟩ := Finset.mem_filter.mp hx
        have hx_lt : x < 10 ^ m := Finset.mem_range.mp hx_rng
        have hx_ge : 10 ^ (m - 1) ≤ x := by
          by_contra! hlt
          have h1 : (Nat.digits 10 x).length ≤ m - 1 :=
            (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hlt
          have h2 : (D x).length ≤ m - 1 := by simpa [D] using h1
          omega
        exact Finset.mem_Ico.mpr ⟨hx_ge, hx_lt⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      have h1 : 1 ≤ 10 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    · have hℓ_pos : 1 ≤ q * m + r := by omega
      let vw := Nat.ofDigits 10 w.reverse
      have hvw_lt : vw < 10 ^ m := by
        have h1 := ofDigits_lt_pow_len (u := w.reverse) (fun d hd => hw d (List.mem_reverse.mp hd))
        simpa [vw, m, List.length_reverse] using h1
      let Rem := (Finset.range (10 ^ m)).erase vw
      let Img := (avoidExactLen w (q * m + r) ×ˢ Rem).image (fun p => 10 ^ m * p.1 + p.2)
      have hsub : avoidExactLen w ((q * m + r) + m) ⊆ Img := by
        intro x hx
        obtain ⟨_, hlen, hno⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hq_len, hsplit⟩ := digits_exact_len_split hℓ_pos hne hlen
        have hq_lt : x / 10 ^ m < 10 ^ (q * m + r) := by
          have h1 : (Nat.digits 10 (x / 10 ^ m)).length ≤ q * m + r := by
            simpa [D] using hq_len.le
          exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp h1
        have hq_no : ¬ w <:+: D (x / 10 ^ m) := by
          intro hinf
          obtain ⟨s, t, hst⟩ := hinf
          apply hno
          refine ⟨s, t ++ (List.replicate (m - (D (x % 10 ^ m)).length) 0 ++ D (x % 10 ^ m)), ?_⟩
          dsimp only [m]
          rw [hsplit, ← hst]
          simp [List.append_assoc]
        have hq_mem : x / 10 ^ m ∈ avoidExactLen w (q * m + r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_len, hq_no⟩
        have hr_ne : x % 10 ^ m ≠ vw := by
          intro heq
          apply hno
          refine ⟨D (x / 10 ^ m), [], ?_⟩
          rw [List.append_nil, hsplit, List.append_assoc]
          congr 1
          dsimp only [m] at heq
          rw [heq]
          exact (pad_D_ofDigits_eq hw).symm
        have hr_mem : x % 10 ^ m ∈ Rem :=
          Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩
        refine Finset.mem_image.mpr ⟨(x / 10 ^ m, x % 10 ^ m),
          Finset.mem_product.mpr ⟨hq_mem, hr_mem⟩, ?_⟩
        exact Nat.div_add_mod x (10 ^ m)
      have hRem_card : Rem.card = 10 ^ m - 1 := by
        dsimp only [Rem]
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hvw_lt), Finset.card_range]
      have hcard : (avoidExactLen w ((q * m + r) + m)).card ≤
          (avoidExactLen w (q * m + r)).card * (10 ^ m - 1) := by
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_product, hRem_card]
      calc
        (avoidExactLen w ((q * m + r) + m)).card
            ≤ (avoidExactLen w (q * m + r)).card * (10 ^ m - 1) := hcard
        _ ≤ (10 ^ r * (10 ^ m - 1) ^ q) * (10 ^ m - 1) := Nat.mul_le_mul_right _ ih
        _ = 10 ^ r * (10 ^ m - 1) ^ (q + 1) := by rw [pow_succ, Nat.mul_assoc]

private theorem bernoulli_step_nat (u : ℕ) (hu : 0 < u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have aux (n : ℕ) : (u + n) * u ^ n ≤ u * (u + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (u + (n + 1)) * u ^ (n + 1) ≤ (u + 1) * ((u + n) * u ^ n) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (n * u ^ n)]
      have h2 : (u + 1) * ((u + n) * u ^ n) ≤ (u + 1) * (u * (u + 1) ^ n) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (u + 1) * (u * (u + 1) ^ n) = u * (u + 1) ^ (n + 1) := by
        rw [pow_succ]; ring
      exact h1.trans (h2.trans_eq h3)
  have h := aux u
  have h2u : (u + u) * u ^ u = u * (2 * u ^ u) := by ring
  rw [h2u] at h
  exact Nat.le_of_mul_le_mul_left h hu

private theorem sq_le_two_pow_tail {t : ℕ} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ]
    nlinarith

/-- **Universal word-avoidance zero-density theorem**:
for any nonempty decimal word `w` (`∀ d ∈ w, d < 10`), the set of `x < 10^n` avoiding `w`
has asymptotic density `0` in `[0, 10^n)`. -/
theorem avoid_word_zero_density {w : List ℕ} (hne : 0 < w.length) (hw : ∀ d ∈ w, d < 10) :
    ∀ L : ℕ, ∃ N, ∀ n ≥ N,
      L * ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: D x)).card ≤ 10 ^ n := by
  let m := w.length
  let u := 10 ^ m - 1
  have hm_pos : 1 ≤ m := hne
  have h10m : 10 ≤ 10 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hm_pos
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = 10 ^ m := by dsimp only [u]; omega
  have h2u : 2 * u ^ u ≤ (10 ^ m) ^ u := by
    rw [← hu1]; exact bernoulli_step_nat u hu_pos
  intro L
  let L' := max L 1
  let K0 := 2 * m * u * (4 * L' * 2 * m * u + 8)
  refine ⟨K0, fun n hn => ?_⟩
  let S := (Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: D x)
  let Low := Finset.range (10 ^ (n / 2))
  let High := (Finset.Icc (n / 2 + 1) n).biUnion (avoidExactLen w)
  have hsub : S ⊆ Low ∪ High := by
    intro x hx
    obtain ⟨hx_rng, hno⟩ := Finset.mem_filter.mp hx
    have hx_lt : x < 10 ^ n := Finset.mem_range.mp hx_rng
    have hlen_le : (D x).length ≤ n := by
      simpa [D] using (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx_lt
    by_cases hlow : (D x).length ≤ n / 2
    · apply Finset.mem_union_left
      have h1 : (Nat.digits 10 x).length ≤ n / 2 := by simpa [D] using hlow
      exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mp h1)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(D x).length, Finset.mem_Icc.mpr ⟨by omega, hlen_le⟩, ?_⟩
      have hx_len_lt : x < 10 ^ (D x).length := by
        simpa [D] using (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp le_rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_len_lt, rfl, hno⟩
  have hLow_bound : 2 * L' * Low.card ≤ 10 ^ n := by
    rw [Finset.card_range]
    have hhalf : n / 2 + (n - n / 2) = n := by omega
    have hrem : 2 * L' ≤ n - n / 2 := by
      dsimp only [K0] at hn
      have h1 : 1 ≤ 2 * m * u := by have := Nat.mul_pos hm_pos hu_pos; nlinarith
      have h2 : 4 * L' ≤ 4 * L' * 2 * m * u + 8 := by nlinarith
      have h4L : 4 * L' ≤ n := h2.trans ((Nat.le_mul_of_pos_left _ h1).trans hn)
      omega
    have hpow : 2 * L' ≤ 10 ^ (n - n / 2) :=
      hrem.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
    calc
      2 * L' * 10 ^ (n / 2) ≤ 10 ^ (n - n / 2) * 10 ^ (n / 2) := Nat.mul_le_mul_right _ hpow
      _ = 10 ^ n := by rw [← pow_add, show n - n / 2 + n / 2 = n by omega]
  let Q0 := n / (2 * m)
  have hHigh_each : ∀ ℓ ∈ Finset.Icc (n / 2 + 1) n,
      (10 ^ m) ^ Q0 * (avoidExactLen w ℓ).card ≤ u ^ Q0 * 10 ^ n := by
    intro ℓ hℓ
    have hℓ_ge : n / 2 + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓ_le : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    let q := ℓ / m
    let r := ℓ % m
    have hℓ_eq : q * m + r = ℓ := by
      dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod ℓ m
    have hQ0_le_q : Q0 ≤ q := by
      have h1 : Q0 * (2 * m) ≤ n := Nat.div_mul_le_self n (2 * m)
      have h1' : 2 * (Q0 * m) = Q0 * (2 * m) := by ring
      have h2 : Q0 * m ≤ n / 2 := by omega
      have h3 : Q0 * m ≤ ℓ := by omega
      exact (Nat.le_div_iff_mul_le hm_pos).mpr h3
    have hcard := card_avoid_word_exact_len_le hne hw q r
    rw [hℓ_eq] at hcard
    let t := q - Q0
    have hq_eq : Q0 + t = q := by omega
    have hu_le : u ≤ 10 ^ m := by dsimp only [u]; omega
    have h1 : (avoidExactLen w ℓ).card ≤ 10 ^ (r + t * m) * u ^ Q0 := by
      calc
        (avoidExactLen w ℓ).card ≤ 10 ^ r * u ^ (Q0 + t) := by simpa [u, hq_eq] using hcard
        _ = 10 ^ r * (u ^ Q0 * u ^ t) := by rw [pow_add]
        _ ≤ 10 ^ r * (u ^ Q0 * (10 ^ m) ^ t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu_le t))
        _ = (10 ^ r * 10 ^ (t * m)) * u ^ Q0 := by rw [← pow_mul, Nat.mul_comm m t]; ring
        _ = 10 ^ (r + t * m) * u ^ Q0 := by rw [← pow_add]
    calc
      (10 ^ m) ^ Q0 * (avoidExactLen w ℓ).card
          ≤ (10 ^ m) ^ Q0 * (10 ^ (r + t * m) * u ^ Q0) := Nat.mul_le_mul_left _ h1
      _ = u ^ Q0 * (10 ^ (Q0 * m) * 10 ^ (r + t * m)) := by
            rw [← pow_mul, Nat.mul_comm m Q0]; ring
      _ = u ^ Q0 * 10 ^ ℓ := by
            rw [← pow_add, show Q0 * m + (r + t * m) = (Q0 + t) * m + r by ring, hq_eq, hℓ_eq]
      _ ≤ u ^ Q0 * 10 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hℓ_le)
  have hHigh_mul : (10 ^ m) ^ Q0 * High.card ≤ (n + 1) * u ^ Q0 * 10 ^ n := by
    have hsum : High.card ≤ ∑ ℓ ∈ Finset.Icc (n / 2 + 1) n, (avoidExactLen w ℓ).card :=
      Finset.card_biUnion_le
    calc
      (10 ^ m) ^ Q0 * High.card
          ≤ (10 ^ m) ^ Q0 * ∑ ℓ ∈ Finset.Icc (n / 2 + 1) n, (avoidExactLen w ℓ).card :=
            Nat.mul_le_mul_left _ hsum
      _ = ∑ ℓ ∈ Finset.Icc (n / 2 + 1) n, (10 ^ m) ^ Q0 * (avoidExactLen w ℓ).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _ℓ ∈ Finset.Icc (n / 2 + 1) n, u ^ Q0 * 10 ^ n := Finset.sum_le_sum hHigh_each
      _ = (Finset.Icc (n / 2 + 1) n).card * (u ^ Q0 * 10 ^ n) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n + 1) * (u ^ Q0 * 10 ^ n) := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
      _ = (n + 1) * u ^ Q0 * 10 ^ n := by ring
  let q2 := Q0 / u
  let rem2 := Q0 % u
  have hQ0_eq : u * q2 + rem2 = Q0 := by dsimp only [q2, rem2]; exact Nat.div_add_mod Q0 u
  have hq2_ge : 4 * L' * 2 * m * u + 8 ≤ q2 := by
    have h1 : 2 * m * u * (4 * L' * 2 * m * u + 8) ≤ n := hn
    have h2 : u * (4 * L' * 2 * m * u + 8) ≤ Q0 := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      have heq : u * (4 * L' * 2 * m * u + 8) * (2 * m) =
          2 * m * u * (4 * L' * 2 * m * u + 8) := by ring
      omega
    exact (Nat.le_div_iff_mul_le hu_pos).mpr (by rw [Nat.mul_comm]; exact h2)
  have h2q2_pow : 2 ^ q2 * u ^ Q0 ≤ (10 ^ m) ^ Q0 := by
    have hbase : 2 ^ q2 * u ^ (u * q2) ≤ (10 ^ m) ^ (u * q2) := by
      calc
        2 ^ q2 * u ^ (u * q2) = 2 ^ q2 * (u ^ u) ^ q2 := by rw [pow_mul]
        _ = (2 * u ^ u) ^ q2 := by rw [mul_pow]
        _ ≤ ((10 ^ m) ^ u) ^ q2 := Nat.pow_le_pow_left h2u q2
        _ = (10 ^ m) ^ (u * q2) := by rw [← pow_mul]
    have hrem_pow : u ^ rem2 ≤ (10 ^ m) ^ rem2 := Nat.pow_le_pow_left (by dsimp only [u]; omega) rem2
    rw [← hQ0_eq, pow_add, pow_add]
    calc
      2 ^ q2 * (u ^ (u * q2) * u ^ rem2) = (2 ^ q2 * u ^ (u * q2)) * u ^ rem2 := by ring
      _ ≤ (10 ^ m) ^ (u * q2) * (10 ^ m) ^ rem2 := Nat.mul_le_mul hbase hrem_pow
  have hn_le_q2 : n + 1 ≤ 2 * m * u * (q2 + 2) := by
    have hQ0_lt : n < (Q0 + 1) * (2 * m) := by
      have hdiv := Nat.lt_div_mul_add (a := n) (b := 2 * m) (by positivity)
      change n < Q0 * (2 * m) + 2 * m at hdiv
      have hadd : Q0 * (2 * m) + 2 * m = (Q0 + 1) * (2 * m) := by ring
      omega
    have hQ0_le : Q0 + 1 ≤ u * (q2 + 1) := by
      have : rem2 < u := Nat.mod_lt Q0 hu_pos
      nlinarith
    have h1 : (Q0 + 1) * (2 * m) ≤ u * (q2 + 1) * (2 * m) := Nat.mul_le_mul_right _ hQ0_le
    nlinarith
  have hlin_le_2q2 : 2 * L' * (n + 1) ≤ 2 ^ q2 := by
    have hsq := sq_le_two_pow_tail (t := q2) (by omega)
    have h1 : 2 * L' * (n + 1) ≤ 2 * L' * (2 * m * u * (q2 + 2)) :=
      Nat.mul_le_mul_left _ hn_le_q2
    have h2 : 2 * L' * (2 * m * u * (q2 + 2)) ≤ q2 * q2 := by
      have hcoef : 4 * L' * m * u + 8 ≤ q2 := by nlinarith
      nlinarith
    exact (h1.trans h2).trans hsq
  have hHigh_bound : 2 * L' * High.card ≤ 10 ^ n := by
    have h1 : (10 ^ m) ^ Q0 * (2 * L' * High.card) ≤ (10 ^ m) ^ Q0 * 10 ^ n := by
      calc
        (10 ^ m) ^ Q0 * (2 * L' * High.card)
            = 2 * L' * ((10 ^ m) ^ Q0 * High.card) := by ring
        _ ≤ 2 * L' * ((n + 1) * u ^ Q0 * 10 ^ n) := Nat.mul_le_mul_left _ hHigh_mul
        _ = (2 * L' * (n + 1)) * u ^ Q0 * 10 ^ n := by ring
        _ ≤ 2 ^ q2 * u ^ Q0 * 10 ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin_le_2q2)
        _ ≤ (10 ^ m) ^ Q0 * 10 ^ n := Nat.mul_le_mul_right _ h2q2_pow
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hS_le : S.card ≤ Low.card + High.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hL_le : L ≤ L' := le_max_left L 1
  have h2L'_S : 2 * L' * S.card ≤ 2 * L' * Low.card + 2 * L' * High.card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (2 * L') hS_le
  have h2_eq : 2 * L' * S.card = 2 * (L' * S.card) := by ring
  have hL'_S : L' * S.card ≤ 10 ^ n := by omega
  exact (Nat.mul_le_mul_right _ hL_le).trans hL'_S

/-- Repeating any nonempty word `w` `L0 + 1` times forces an occurrence strictly past `L0`. -/
theorem not_tail_infix_implies_not_rep_infix {w l : List ℕ} {L0 : ℕ} (hne : 0 < w.length)
    (hno : ¬ w <:+: l.drop L0) :
    ¬ (List.replicate (L0 + 1) w).flatten <:+: l := by
  rintro ⟨pre, suf, heq⟩
  apply hno
  have hrep : (List.replicate (L0 + 1) w).flatten = (List.replicate L0 w).flatten ++ w := by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  rw [hrep, ← List.append_assoc] at heq
  have hlen_pre : L0 ≤ (pre ++ (List.replicate L0 w).flatten).length := by
    rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have : L0 ≤ L0 * w.length := Nat.le_mul_of_pos_right L0 hne
    omega
  have hdrop : l.drop L0 =
      ((pre ++ (List.replicate L0 w).flatten).drop L0) ++ w ++ suf := by
    rw [← heq, List.append_assoc, List.drop_append_of_le_length hlen_pre, List.append_assoc]
  exact ⟨(pre ++ (List.replicate L0 w).flatten).drop L0, suf, hdrop.symm⟩

/-- **Tail word-avoidance zero-density theorem**:
avoiding a nonempty decimal word `w` past ANY fixed left-index `L0` still forces asymptotic density `0`. -/
theorem avoid_tail_word_zero_density {w : List ℕ} (hne : 0 < w.length) (hw : ∀ d ∈ w, d < 10)
    (L0 : ℕ) :
    ∀ L : ℕ, ∃ N, ∀ n ≥ N,
      L * ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L0)).card ≤ 10 ^ n := by
  let w' := (List.replicate (L0 + 1) w).flatten
  have hw'_ne : 0 < w'.length := by
    dsimp only [w']
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_pos (Nat.succ_pos L0) hne
  have hw'_dig : ∀ d ∈ w', d < 10 := by
    intro d hd
    dsimp only [w'] at hd
    rw [List.mem_flatten] at hd
    obtain ⟨u, hu, hdu⟩ := hd
    rw [(List.mem_replicate.mp hu).2] at hdu
    exact hw d hdu
  intro L
  obtain ⟨N, hN⟩ := avoid_word_zero_density hw'_ne hw'_dig L
  refine ⟨N, fun n hn => ?_⟩
  have hsub : (Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L0) ⊆
      (Finset.range (10 ^ n)).filter (fun x => ¬ w' <:+: D x) := by
    intro x hx
    obtain ⟨hx_rng, hno⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx_rng, not_tail_infix_implies_not_rep_infix hne hno⟩
  exact (Nat.mul_le_mul_left L (Finset.card_le_card hsub)).trans (hN n hn)

/-! ### Part 2: Positive lower prefix density forces infinite tail word recurrence & disjunctivity -/

/-- **Positive lower prefix density forces every decimal word to appear in `(D (a i)).drop L0`
for infinitely many `i`** (on ANY sequence `a : ℕ → ℕ`). -/
theorem pos_density_implies_tail_infix_io {a : ℕ → ℕ} {c : ℕ}
    (hc : 0 < c) (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    {w : List ℕ} (hw : ∀ d ∈ w, d < 10) (L0 N : ℕ) :
    ∃ i ≥ N, w <:+: (D (a i)).drop L0 := by
  cases w with
  | nil => exact ⟨N, le_rfl, List.nil_infix⟩
  | cons d0 w0 =>
    let w := d0 :: w0
    have hne : 0 < w.length := List.length_pos_iff.mpr (List.cons_ne_nil d0 w0)
    by_contra hno
    push Not at hno
    let S := max 12 N
    let L_early := (Finset.range S).sup (fun i => (D (a i)).length)
    obtain ⟨K, hK⟩ := avoid_tail_word_zero_density hne hw L0 (2 * c)
    let n := max K (L_early + 2 * c * S + 1)
    have hAvoid := hK n (le_max_left K _)
    have hSub : prefSet (postSeedPref a) n ⊆
        Finset.range (10 ^ L_early) ∪
          (Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L0) := by
      intro x hx
      obtain ⟨hx_rng, i, hi12, hpre⟩ := Finset.mem_filter.mp hx
      by_cases hiS : i < S
      · apply Finset.mem_union_left
        have hlen_x : (D x).length ≤ (D (a i)).length := hpre.length_le
        have hlen_ai : (D (a i)).length ≤ L_early :=
          Finset.le_sup (f := fun j => (D (a j)).length) (Finset.mem_range.mpr hiS)
        have hdig : (Nat.digits 10 x).length ≤ L_early := by
          have : (D x).length ≤ L_early := hlen_x.trans hlen_ai
          simpa [D] using this
        exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mp hdig)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hx_rng, ?_⟩
        intro hinf
        apply hno i (by dsimp only [S] at hiS; omega)
        obtain ⟨u, hu⟩ := hpre
        have hdrop : (D x).drop L0 <+: (D (a i)).drop L0 := by
          dsimp only [D]
          rw [← hu]
          by_cases hL0 : L0 ≤ (Nat.digits 10 x).reverse.length
          · rw [List.drop_append_of_le_length hL0]
            exact ⟨u, rfl⟩
          · rw [List.drop_eq_nil_of_le (by omega)]
            exact List.nil_prefix
        exact hinf.trans hdrop.isInfix
    have hEarly : 2 * c * (Finset.range (10 ^ L_early)).card < 10 ^ n := by
      rw [Finset.card_range]
      have hpow_lt : 2 * c < 10 ^ (n - L_early) := by
        have hS1 : 1 ≤ S := by dsimp only [S]; omega
        have h2cS : 2 * c ≤ 2 * c * S := Nat.le_mul_of_pos_right _ hS1
        have h1 : 2 * c ≤ n - L_early := by dsimp only [n]; omega
        exact lt_of_le_of_lt h1 (Nat.lt_pow_self (by decide : 1 < 10))
      calc
        2 * c * 10 ^ L_early < 10 ^ (n - L_early) * 10 ^ L_early :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (by positivity)
        _ = 10 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by dsimp only [n]; omega)]
    have hA_le : (prefSet (postSeedPref a) n).card ≤
        (Finset.range (10 ^ L_early)).card +
        ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L0)).card :=
      (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have hdens_n := hdens n
    have h2c : 2 * c * (prefSet (postSeedPref a) n).card ≤
        2 * c * (Finset.range (10 ^ L_early)).card +
        2 * c * ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L0)).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (2 * c) hA_le
    have h2c_eq : 2 * c * (prefSet (postSeedPref a) n).card =
        2 * (c * (prefSet (postSeedPref a) n).card) := by ring
    omega

/-- **Positive lower prefix density forces infinite term-level word recurrence**:
every decimal word `w` appears as an infix of `D (a i)` for infinitely many `i`. -/
theorem pos_density_implies_term_infix_io {a : ℕ → ℕ} {c : ℕ}
    (hc : 0 < c) (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    {w : List ℕ} (hw : ∀ d ∈ w, d < 10) (N : ℕ) :
    ∃ i ≥ N, w <:+: D (a i) := by
  obtain ⟨i, hi, hinf⟩ := pos_density_implies_tail_infix_io hc hdens hw 0 N
  exact ⟨i, hi, by simpa using hinf⟩

/-- **Positive lower prefix density forces raw-stream disjunctivity** of `digitStr a`. -/
theorem pos_density_implies_raw_disjunctive {a : ℕ → ℕ} {c : ℕ}
    (hc : 0 < c) (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    {w : List ℕ} (hw : ∀ d ∈ w, d < 10) :
    ∃ n, w <:+: digitStr a n := by
  obtain ⟨i, _, hinf⟩ := pos_density_implies_term_infix_io hc hdens hw 0
  refine ⟨i + 1, ?_⟩
  have hstep : digitStr a (i + 1) = digitStr a i ++ D (a i) := by
    simp [digitStr, D, List.range_succ]
  rw [hstep]
  exact hinf.trans (List.suffix_append (digitStr a i) (D (a i))).isInfix

/-! ### Part 3: Unbounded `10 ^ r ∣ a i` on OEIS A301743 under `FullGrowth` or positive density -/

/-- **Guarded-cut zero-run obstruction**:
on OEIS A301743, if `∀ i ≥ N, ¬ 10 ^ r ∣ a i` (`r ≥ 1`), then past left-index
`L := (Finset.range (max 12 N)).sup (fun t => (D (a t)).length)`, NO term `a i`
(`i ≥ max 12 N`) contains `List.replicate r 0 ++ [1]` in `(D (a i)).drop L`. -/
theorem eventual_not_dvd_pow10_forbids_zero_run_tail {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {r N : ℕ} (hr : 1 ≤ r) (hnd : ∀ i ≥ N, ¬ 10 ^ r ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ¬ (List.replicate r 0 ++ [1]) <:+: (D (a i)).drop L := by
  intro S L i hi hinf
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨pre, suf, heq⟩ := hinf
  have hL_le : L ≤ (D (a i)).length := by
    by_contra! hgt
    have hnil : (D (a i)).drop L = [] := List.drop_eq_nil_of_le hgt.le
    rw [hnil] at heq
    have hlen := congrArg List.length heq
    simp at hlen
  let prefFull := (D (a i)).take L ++ pre ++ List.replicate r 0
  have hfull : D (a i) = prefFull ++ 1 :: suf := by
    have htk := List.take_append_drop L (D (a i))
    rw [← htk, ← heq]
    dsimp only [prefFull]
    simp [List.append_assoc]
  have hpref_ne : prefFull ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    dsimp only [prefFull] at hlen
    simp at hlen
    omega
  have hhead_ne : prefFull.head hpref_ne ≠ 0 := by
    have hhead_ai : (D (a i)).head (by rw [hfull]; simp) ≠ 0 := by
      have hpos := hv.1 i
      have hne_dig : Nat.digits 10 (a i) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
      have hlast : (Nat.digits 10 (a i)).getLast hne_dig ≠ 0 :=
        Nat.getLast_digit_ne_zero 10 hpos.ne'
      simpa [D, List.head_reverse] using hlast
    have h1 : prefFull.head hpref_ne = (D (a i)).head (by rw [hfull]; simp) := by
      have : (prefFull ++ 1 :: suf).head (by simp [hpref_ne]) = prefFull.head hpref_ne :=
        List.head_append_of_ne_nil hpref_ne
      simpa [hfull] using this.symm
    rwa [h1]
  have hdig_lt : ∀ d ∈ prefFull, d < 10 := by
    intro d hd
    have hd_ai : d ∈ D (a i) := by rw [hfull]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd_ai)
  let m := Nat.ofDigits 10 prefFull.reverse
  have hDm : D m = prefFull := by
    dsimp only [D, m]
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun d hd => hdig_lt d (List.mem_reverse.mp hd)) ?_,
      List.reverse_reverse]
    intro hne_rev
    rw [List.getLast_eq_head_reverse hne_rev]
    simpa using hhead_ne
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hDm
    exact hpref_ne (by simpa [D] using hDm.symm)
  have hcut_eq : (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ 1 :: suf := by
    simpa [D, hDm] using hfull
  obtain ⟨j, _, hj⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut
    ha hv (show 12 ≤ i by dsimp only [S] at hi; omega) hm_pos (by decide : 1 ≠ 0) hcut_eq
  have hj_ge : S ≤ j := by
    by_contra! hj_lt
    have hlen_j : (D (a j)).length ≤ L :=
      Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hj_lt)
    have hlen_m : (D m).length = L + pre.length + r := by
      rw [hDm]
      dsimp only [prefFull]
      rw [List.length_append, List.length_append, List.length_take_of_le hL_le, List.length_replicate]
    rw [hj] at hlen_j
    omega
  have hdvd : 10 ^ r ∣ m := by
    have hm_rev : Nat.digits 10 m = List.replicate r 0 ++ ((D (a i)).take L ++ pre).reverse := by
      have h1 : (D m).reverse = Nat.digits 10 m := List.reverse_reverse _
      rw [← h1, hDm]
      dsimp only [prefFull]
      rw [List.reverse_append, List.reverse_replicate]
    have hval := Nat.ofDigits_digits 10 m
    rw [hm_rev] at hval
    have hof : ∀ k (t : List ℕ), Nat.ofDigits 10 (List.replicate k 0 ++ t) = 10 ^ k * Nat.ofDigits 10 t := by
      intro k t
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ihk, pow_succ']
        ring
    rw [hof] at hval
    exact ⟨Nat.ofDigits 10 ((D (a i)).take L ++ pre).reverse, hval.symm⟩
  rw [← hj] at hdvd
  exact hnd j (by dsimp only [S] at hj_ge; omega) hdvd

/-- **Eventual `¬ (10 ^ r ∣ a i)` forces asymptotic prefix density `0` on OEIS A301743** (for ANY `r ≥ 1`). -/
theorem eventual_not_dvd_pow10_implies_zero_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {r N : ℕ} (hr : 1 ≤ r) (hnd : ∀ i ≥ N, ¬ 10 ^ r ∣ a i) :
    ∀ M : ℕ, ∃ K, ∀ n ≥ K, M * (prefSet (postSeedPref a) n).card ≤ 10 ^ n := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  let w := List.replicate r 0 ++ [1]
  have hw_ne : 0 < w.length := by dsimp only [w]; simp
  have hw_dig : ∀ d ∈ w, d < 10 := by
    intro d hd
    dsimp only [w] at hd
    rw [List.mem_append] at hd
    rcases hd with h0 | h1
    · rw [(List.mem_replicate.mp h0).2]; decide
    · rw [List.mem_singleton.mp h1]; decide
  have hforb := eventual_not_dvd_pow10_forbids_zero_run_tail ha hr hnd
  intro M
  let M' := max M 1
  obtain ⟨K0, hK0⟩ := avoid_tail_word_zero_density hw_ne hw_dig L (2 * M')
  refine ⟨max K0 (L + 2 * M' + 1), fun n hn => ?_⟩
  have hsub : prefSet (postSeedPref a) n ⊆
      Finset.range (10 ^ L) ∪ (Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L) := by
    intro x hx
    obtain ⟨hx_rng, i, hi12, hpre⟩ := Finset.mem_filter.mp hx
    by_cases hiS : i < S
    · apply Finset.mem_union_left
      have hlen_x : (D x).length ≤ (D (a i)).length := hpre.length_le
      have hlen_ai : (D (a i)).length ≤ L :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hiS)
      have hdig : (Nat.digits 10 x).length ≤ L := by
        have : (D x).length ≤ L := hlen_x.trans hlen_ai
        simpa [D] using this
      exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mp hdig)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hx_rng, ?_⟩
      intro hinf
      apply hforb i (by omega)
      obtain ⟨u, hu⟩ := hpre
      have hdrop : (D x).drop L <+: (D (a i)).drop L := by
        dsimp only [D]
        rw [← hu]
        by_cases hL : L ≤ (Nat.digits 10 x).reverse.length
        · rw [List.drop_append_of_le_length hL]; exact ⟨u, rfl⟩
        · rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_prefix
      exact hinf.trans hdrop.isInfix
  have hEarly : 2 * M' * (Finset.range (10 ^ L)).card ≤ 10 ^ n := by
    rw [Finset.card_range]
    have hpow : 2 * M' ≤ 10 ^ (n - L) :=
      (show 2 * M' ≤ n - L by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
    calc
      2 * M' * 10 ^ L ≤ 10 ^ (n - L) * 10 ^ L := Nat.mul_le_mul_right _ hpow
      _ = 10 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hTail := hK0 n ((le_max_left K0 _).trans hn)
  have hCard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2M' : 2 * M' * (prefSet (postSeedPref a) n).card ≤
      2 * M' * (Finset.range (10 ^ L)).card +
      2 * M' * ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L)).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (2 * M') hCard
  have h2eq : 2 * M' * (prefSet (postSeedPref a) n).card =
      2 * (M' * (prefSet (postSeedPref a) n).card) := by ring
  have hM'bound : M' * (prefSet (postSeedPref a) n).card ≤ 10 ^ n := by omega
  exact (Nat.mul_le_mul_right _ (le_max_left M 1)).trans hM'bound

/-- **Positive lower prefix density forces unbounded trailing zeroes `10 ^ r ∣ a i` on OEIS A301743**. -/
theorem pos_density_implies_v10_unbounded {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    (r N : ℕ) : ∃ i ≥ N, 10 ^ r ∣ a i := by
  cases r with
  | zero => exact ⟨N, le_rfl, by simp⟩
  | succ r =>
    by_contra hno
    push Not at hno
    obtain ⟨K, hK⟩ := eventual_not_dvd_pow10_implies_zero_prefix_density ha (Nat.succ_pos r) hno (2 * c)
    have h1 := hK K le_rfl
    have h2 := hdens K
    have h2c : 2 * c * (prefSet (postSeedPref a) K).card =
        2 * (c * (prefSet (postSeedPref a) K).card) := by ring
    have hpow : 1 ≤ 10 ^ K := Nat.one_le_pow _ _ (by decide)
    omega

/-- **Eventual `¬ (10 ^ r ∣ a i)` rules out `FullGrowth (Set.range a)` on OEIS A301743** (for ANY `r ≥ 1`). -/
theorem eventual_not_dvd_pow10_implies_not_fullGrowth {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {r N : ℕ} (hr : 1 ≤ r) (hnd : ∀ i ≥ N, ¬ 10 ^ r ∣ a i) :
    ¬ FullGrowth (Set.range a) := by
  intro hfg
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  let w := List.replicate r 0 ++ [1]
  have hw_ne : 0 < w.length := by dsimp only [w]; simp
  let w' := (List.replicate (L + 1) w).flatten
  have hw'_dig : ∀ d ∈ w', d < 10 := by
    intro d hd
    dsimp only [w'] at hd
    rw [List.mem_flatten] at hd
    obtain ⟨u, hu, hdu⟩ := hd
    rw [(List.mem_replicate.mp hu).2] at hdu
    dsimp only [w] at hdu
    rw [List.mem_append] at hdu
    rcases hdu with h0 | h1
    · rw [(List.mem_replicate.mp h0).2]; decide
    · rw [List.mem_singleton.mp h1]; decide
  obtain ⟨i, hi, hinf⟩ := Sum301.DigitSumSigBounds.fullGrowth_implies_term_infix_io ha hfg w' hw'_dig S
  have hforb := eventual_not_dvd_pow10_forbids_zero_run_tail ha hr hnd i hi
  exact not_tail_infix_implies_not_rep_infix hw_ne hforb hinf

/-- **`FullGrowth (Set.range a)` forces unbounded trailing zeroes `10 ^ r ∣ a i` on OEIS A301743**. -/
theorem fullGrowth_implies_v10_unbounded {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfg : FullGrowth (Set.range a)) (r N : ℕ) :
    ∃ i ≥ N, 10 ^ r ∣ a i := by
  cases r with
  | zero => exact ⟨N, le_rfl, by simp⟩
  | succ r =>
    by_contra hno
    push Not at hno
    exact eventual_not_dvd_pow10_implies_not_fullGrowth ha (Nat.succ_pos r) hno hfg

/-! ### Part 4: Universal modular exclusion for ALL `q ≥ 2` and ALL residues `c` -/

/-- **Guarded-cut pair-word obstruction for ANY modulus `q ≥ 2` and ANY residue `c`**:
if `∀ i ≥ N, a i % q = c % q`, then past left-index `L`, at least one of `[1, 1]` or `[2, 1]`
NEVER occurs in `(D (a i)).drop L` for any `i ≥ max 12 N`! -/
theorem eventual_const_mod_forbids_pair_tail {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q c N : ℕ} (hq : 2 ≤ q) (hmod : ∀ i ≥ N, a i % q = c % q) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length) + 1
    (∀ i ≥ S, ¬ [1, 1] <:+: (D (a i)).drop L) ∨
    (∀ i ≥ S, ¬ [2, 1] <:+: (D (a i)).drop L) := by
  intro S L
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hstep : ∀ d : ℕ, 1 ≤ d → d < 10 →
      (∃ i ≥ S, [d, 1] <:+: (D (a i)).drop L) → (10 * c + d) % q = c % q := by
    intro d hd1 hd10 ⟨i, hi, pre, suf, heq⟩
    have hL_le : L ≤ (D (a i)).length := by
      by_contra! hgt
      have hnil : (D (a i)).drop L = [] := List.drop_eq_nil_of_le hgt.le
      rw [hnil] at heq
      have hlen := congrArg List.length heq
      simp at hlen
    let p1 := (D (a i)).take L ++ pre
    let p2 := p1 ++ [d]
    have hfull1 : D (a i) = p1 ++ d :: 1 :: suf := by
      have htk := List.take_append_drop L (D (a i))
      rw [← htk, ← heq]
      dsimp only [p1]
      simp [List.append_assoc]
    have hfull2 : D (a i) = p2 ++ 1 :: suf := by
      dsimp only [p2]
      rw [hfull1]
      simp [List.append_assoc]
    have hL_pos : 1 ≤ L := by dsimp only [L]; omega
    have hp1_ne : p1 ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      dsimp only [p1] at hlen
      rw [List.length_append, List.length_take_of_le hL_le, List.length_nil] at hlen
      omega
    have hp2_ne : p2 ≠ [] := by dsimp only [p2]; simp
    have hhead_ai : (D (a i)).head (by rw [hfull1]; simp [hp1_ne]) ≠ 0 := by
      have hpos := hv.1 i
      have hne_dig : Nat.digits 10 (a i) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
      have hlast : (Nat.digits 10 (a i)).getLast hne_dig ≠ 0 :=
        Nat.getLast_digit_ne_zero 10 hpos.ne'
      simpa [D, List.head_reverse] using hlast
    have hhead1 : p1.head hp1_ne ≠ 0 := by
      have h1 : p1.head hp1_ne = (D (a i)).head (by rw [hfull1]; simp [hp1_ne]) := by
        have := List.head_append_of_ne_nil (l' := d :: 1 :: suf) (w₁ := by simp [hp1_ne]) hp1_ne
        simpa [hfull1] using this.symm
      rwa [h1]
    have hhead2 : p2.head hp2_ne ≠ 0 := by
      have h1 : p2.head hp2_ne = p1.head hp1_ne := List.head_append_of_ne_nil hp1_ne
      rwa [h1]
    have hdig1 : ∀ v ∈ p1, v < 10 := by
      intro v hv1
      have : v ∈ D (a i) := by rw [hfull1]; exact List.mem_append_left _ hv1
      exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp this)
    have hdig2 : ∀ v ∈ p2, v < 10 := by
      intro v hv2
      have : v ∈ D (a i) := by rw [hfull2]; exact List.mem_append_left _ hv2
      exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp this)
    let m1 := Nat.ofDigits 10 p1.reverse
    let m2 := Nat.ofDigits 10 p2.reverse
    have hDm1 : D m1 = p1 := by
      dsimp only [D, m1]
      rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv' => hdig1 v (List.mem_reverse.mp hv')) ?_,
        List.reverse_reverse]
      intro hne_rev
      rw [List.getLast_eq_head_reverse hne_rev]
      simpa using hhead1
    have hDm2 : D m2 = p2 := by
      dsimp only [D, m2]
      rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv' => hdig2 v (List.mem_reverse.mp hv')) ?_,
        List.reverse_reverse]
      intro hne_rev
      rw [List.getLast_eq_head_reverse hne_rev]
      simpa using hhead2
    have hm1_pos : 0 < m1 := by
      by_contra! hm0
      have hm_eq : m1 = 0 := by omega
      rw [hm_eq] at hDm1
      exact hp1_ne (by simpa [D] using hDm1.symm)
    have hm2_pos : 0 < m2 := by
      by_contra! hm0
      have hm_eq : m2 = 0 := by omega
      rw [hm_eq] at hDm2
      exact hp2_ne (by simpa [D] using hDm2.symm)
    have hm2_eq : m2 = 10 * m1 + d := by
      dsimp only [m2, m1, p2]
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
      omega
    obtain ⟨j1, _, hj1⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut
      ha hv (show 12 ≤ i by dsimp only [S] at hi; omega) hm1_pos (by omega : d ≠ 0)
      (show (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m1).reverse ++ d :: (1 :: suf) by
        change D (a i) = D m1 ++ d :: 1 :: suf
        rw [hDm1]; exact hfull1)
    obtain ⟨j2, _, hj2⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut
      ha hv (show 12 ≤ i by dsimp only [S] at hi; omega) hm2_pos (by decide : 1 ≠ 0)
      (show (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m2).reverse ++ 1 :: suf by
        change D (a i) = D m2 ++ 1 :: suf
        rw [hDm2]; exact hfull2)
    have hj1_ge : S ≤ j1 := by
      by_contra! hlt
      have hlen_j : (D (a j1)).length ≤ (Finset.range S).sup (fun t => (D (a t)).length) :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
      have hlen_m1 : L ≤ (D m1).length := by
        rw [hDm1]; dsimp only [p1]
        rw [List.length_append, List.length_take_of_le hL_le]; omega
      rw [hj1] at hlen_j
      dsimp only [L] at hlen_m1
      omega
    have hj2_ge : S ≤ j2 := by
      by_contra! hlt
      have hlen_j : (D (a j2)).length ≤ (Finset.range S).sup (fun t => (D (a t)).length) :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
      have hlen_m2 : L + 1 ≤ (D m2).length := by
        rw [hDm2]; dsimp only [p2, p1]
        rw [List.length_append, List.length_append, List.length_take_of_le hL_le,
          List.length_singleton]; omega
      rw [hj2] at hlen_j
      dsimp only [L] at hlen_m2
      omega
    have h1 : m1 % q = c % q := by rw [← hj1]; exact hmod j1 (by dsimp only [S] at hj1_ge; omega)
    have h2 : m2 % q = c % q := by rw [← hj2]; exact hmod j2 (by dsimp only [S] at hj2_ge; omega)
    rw [hm2_eq] at h2
    have hcong : (10 * m1 + d) % q = (10 * c + d) % q := by
      rw [Nat.add_mod, Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.add_mod]
    exact hcong.symm.trans h2
  by_contra hboth
  push Not at hboth
  have hc1 := hstep 1 (by decide) (by decide) hboth.1
  have hc2 := hstep 2 (by decide) (by decide) hboth.2
  have hdiff : (10 * c + 2) % q = (10 * c + 1) % q := hc2.trans hc1.symm
  have h1mod : 1 % q = 0 := by
    have h1 : (10 * c + 1 + 1) % q = (10 * c + 1) % q := by simpa [Nat.add_assoc] using hdiff
    have hlt : 1 < q := by omega
    by_cases hrem : (10 * c + 1) % q + 1 < q
    · rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hrem] at h1
      omega
    · have heq_q : (10 * c + 1) % q + 1 = q := by
        have := Nat.mod_lt (10 * c + 1) (by omega : 0 < q)
        omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, heq_q, Nat.mod_self] at h1
      omega
  rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at h1mod
  omega

/-- **Universal modular density collapse**:
on OEIS A301743, for EVERY `q ≥ 2` and EVERY residue `c`, eventual `a i % q = c % q`
forces asymptotic prefix density `0` (`∀ M, ∃ K, ∀ n ≥ K, M * |prefSet (postSeedPref a) n| ≤ 10 ^ n`). -/
theorem eventual_const_mod_implies_zero_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q c N : ℕ} (hq : 2 ≤ q) (hmod : ∀ i ≥ N, a i % q = c % q) :
    ∀ M : ℕ, ∃ K, ∀ n ≥ K, M * (prefSet (postSeedPref a) n).card ≤ 10 ^ n := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length) + 1
  have hpair := eventual_const_mod_forbids_pair_tail ha hq hmod
  have hzero_of_forb : ∀ w : List ℕ, 0 < w.length → (∀ d ∈ w, d < 10) →
      (∀ i ≥ S, ¬ w <:+: (D (a i)).drop L) →
      ∀ M : ℕ, ∃ K, ∀ n ≥ K, M * (prefSet (postSeedPref a) n).card ≤ 10 ^ n := by
    intro w hw_ne hw_dig hforb M
    let M' := max M 1
    obtain ⟨K0, hK0⟩ := avoid_tail_word_zero_density hw_ne hw_dig L (2 * M')
    refine ⟨max K0 (L + 2 * M' + 1), fun n hn => ?_⟩
    have hsub : prefSet (postSeedPref a) n ⊆
        Finset.range (10 ^ L) ∪ (Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L) := by
      intro x hx
      obtain ⟨hx_rng, i, hi12, hpre⟩ := Finset.mem_filter.mp hx
      by_cases hiS : i < S
      · apply Finset.mem_union_left
        have hlen_x : (D x).length ≤ (D (a i)).length := hpre.length_le
        have hlen_ai : (D (a i)).length ≤ L := by
          have h1 : (D (a i)).length ≤ (Finset.range S).sup (fun t => (D (a t)).length) :=
            Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hiS)
          dsimp only [L]; omega
        have hdig : (Nat.digits 10 x).length ≤ L := by
          have : (D x).length ≤ L := hlen_x.trans hlen_ai
          simpa [D] using this
        exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mp hdig)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hx_rng, ?_⟩
        intro hinf
        apply hforb i (by omega)
        obtain ⟨u, hu⟩ := hpre
        have hdrop : (D x).drop L <+: (D (a i)).drop L := by
          dsimp only [D]
          rw [← hu]
          by_cases hL : L ≤ (Nat.digits 10 x).reverse.length
          · rw [List.drop_append_of_le_length hL]; exact ⟨u, rfl⟩
          · rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_prefix
        exact hinf.trans hdrop.isInfix
    have hEarly : 2 * M' * (Finset.range (10 ^ L)).card ≤ 10 ^ n := by
      rw [Finset.card_range]
      have hpow : 2 * M' ≤ 10 ^ (n - L) :=
        (show 2 * M' ≤ n - L by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
      calc
        2 * M' * 10 ^ L ≤ 10 ^ (n - L) * 10 ^ L := Nat.mul_le_mul_right _ hpow
        _ = 10 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hTail := hK0 n ((le_max_left K0 _).trans hn)
    have hCard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2M' : 2 * M' * (prefSet (postSeedPref a) n).card ≤
        2 * M' * (Finset.range (10 ^ L)).card +
        2 * M' * ((Finset.range (10 ^ n)).filter (fun x => ¬ w <:+: (D x).drop L)).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (2 * M') hCard
    have h2eq : 2 * M' * (prefSet (postSeedPref a) n).card =
        2 * (M' * (prefSet (postSeedPref a) n).card) := by ring
    have hM'bound : M' * (prefSet (postSeedPref a) n).card ≤ 10 ^ n := by omega
    exact (Nat.mul_le_mul_right _ (le_max_left M 1)).trans hM'bound
  rcases hpair with h11 | h21
  · exact hzero_of_forb [1, 1] (by decide) (by intro d hd; simp at hd; omega) h11
  · exact hzero_of_forb [2, 1] (by decide) (by intro d hd; simp at hd; omega) h21

/-- **Positive lower prefix density rules out eventual `a i % q = c % q` for ALL `q ≥ 2`, `c : ℕ`**. -/
theorem pos_density_rules_out_eventual_const_mod {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c0 : ℕ} (hdens : ∀ n, 10 ^ n ≤ c0 * (prefSet (postSeedPref a) n).card)
    {q c : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    ∃ i ≥ N, a i % q ≠ c % q := by
  by_contra hno
  push Not at hno
  obtain ⟨K, hK⟩ := eventual_const_mod_implies_zero_prefix_density ha hq hno (2 * c0)
  have h1 := hK K le_rfl
  have h2 := hdens K
  have h2c : 2 * c0 * (prefSet (postSeedPref a) K).card =
      2 * (c0 * (prefSet (postSeedPref a) K).card) := by ring
  have hpow : 1 ≤ 10 ^ K := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Universal modular `FullGrowth` exclusion**:
on OEIS A301743, for EVERY `q ≥ 2` and EVERY residue `c`, eventual `a i % q = c % q`
rules out `FullGrowth (Set.range a)`. -/
theorem eventual_const_mod_implies_not_fullGrowth {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q c N : ℕ} (hq : 2 ≤ q) (hmod : ∀ i ≥ N, a i % q = c % q) :
    ¬ FullGrowth (Set.range a) := by
  intro hfg
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length) + 1
  have hpair := eventual_const_mod_forbids_pair_tail ha hq hmod
  have hcontra : ∀ w : List ℕ, 0 < w.length → (∀ d ∈ w, d < 10) →
      (∀ i ≥ S, ¬ w <:+: (D (a i)).drop L) → False := by
    intro w hw_ne hw_dig hforb
    let w' := (List.replicate (L + 1) w).flatten
    have hw'_dig : ∀ d ∈ w', d < 10 := by
      intro d hd
      dsimp only [w'] at hd
      rw [List.mem_flatten] at hd
      obtain ⟨u, hu, hdu⟩ := hd
      rw [(List.mem_replicate.mp hu).2] at hdu
      exact hw_dig d hdu
    obtain ⟨i, hi, hinf⟩ := Sum301.DigitSumSigBounds.fullGrowth_implies_term_infix_io ha hfg w' hw'_dig S
    exact not_tail_infix_implies_not_rep_infix hw_ne (hforb i hi) hinf
  rcases hpair with h11 | h21
  · exact hcontra [1, 1] (by decide) (by intro d hd; simp at hd; omega) h11
  · exact hcontra [2, 1] (by decide) (by intro d hd; simp at hd; omega) h21

/-- **`FullGrowth (Set.range a)` rules out eventual `a i % q = c % q` for ALL `q ≥ 2`, `c : ℕ`**. -/
theorem fullGrowth_rules_out_eventual_const_mod {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfg : FullGrowth (Set.range a)) {q c : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    ∃ i ≥ N, a i % q ≠ c % q := by
  by_contra hno
  push Not at hno
  exact eventual_const_mod_implies_not_fullGrowth ha hq hno hfg

end Sum301.TailWordAvoidance
