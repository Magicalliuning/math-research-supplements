import NzLengthTradeoff

/-!
# Unconditional queue-head prefix exposure, exact guarded-cut multiplicity bounds,
and minimal-missing queue characterization on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Proves a sharp, completely unconditional pigeonhole bridge between queue heads `D r_n`
(`Lag a (n + 1) r_n`), term prefixes `D (a (n + 1))`, and membership in `Set.range a`:

1. **Exact guarded-prefix counting (`card_guarded_prefix_lengths_eq`,
   `card_strict_guarded_prefix_lengths_eq`)**:
   Every nonzero-headed decimal word `v = e :: u` (`e ≠ 0`) has **exactly** `nzList v - 1`
   strict guarded prefixes (prefixes `p ≠ []` with `v = p ++ m`, `m ≠ []`, `m` not starting
   with `0`).
2. **Unconditional queue-head prefix exposure (`queue_prefix_unexposed_card_le`,
   `queue_prefix_hits_expose_term_prefix`, `queue_prefix_io_exposes_term_prefix_io`)**:
   If `v = e :: u` (`e ≠ 0`) appears as a prefix of `D r_n` (`Lag a (n + 1) r_n`, `n ≥ 11`)
   at `K` distinct steps `n ∈ S`, then at most `nzList v - 1` of those steps fail to expose
   `v <+: D (a (n + 1))`. Consequently:
   - `nzList v` queue-head hits force `∃ n ∈ S, v <+: D (a (n + 1))`;
   - Infinitely many queue-head hits of `v` force infinitely many term-prefix hits of `v`;
   - Any single queue-head hit plus queue-head recurrence on unexposed hits forces
     `∃ n ≥ 11, v <+: D (a (n + 1))` (`queue_head_recurrence_exposes_term_prefix`).
3. **Exact guarded-cut multiplicity ceiling for missing integers (`missing_val_guarded_cut_card_le`,
   `guarded_cut_hits_force_membership`, `single_nz_guarded_cut_immediate`,
   `all_guarded_cuts_nz_times_implies_surjective`)**:
   - Every missing `x > 0` (`∀ i, a i ≠ x`) can be a valid guarded cut `Cut r_n x` (`n ≥ 11`)
     at most `nz x - 1` times across all `n ≥ 11`!
   - In particular, any single-nonzero-digit integer `x = d * 10^t` (`nz x = 1`) that appears
     as a guarded cut of `r_n` even ONCE must satisfy `∃ i ≤ n + 1, a i = x`.
   - If every `x > 0` is a guarded cut of `r_n` at least `nz x` times, then `a` is surjective
     onto `ℕ+`.
4. **Minimal missing integer queue-head characterization (`missing_forbids_nonzero_prefixed_extension`,
   `minimal_missing_never_guarded_cut_late`)**:
   Once all proper guarded prefixes of a missing `m > 0` have appeared by `N`, for every
   `n ≥ max 11 N` with `Lag a (n + 1) r`: `¬ Cut r m`, and every queue-head appearance
   `D m <+: D r` MUST be followed by `0` in both `D r` and `D (a (n + 1))`.
-/

namespace Sum301.QueueExposure

open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.LengthVariation Sum301.ResidueSparsity
open Sum301.NzLengthTradeoff Sum301.Transport
open scoped Classical

/-- Number of nonzero entries in a digit list. -/
def nzList (v : List ℕ) : ℕ := (v.filter (· ≠ 0)).length

theorem nzList_D (x : ℕ) : nzList (D x) = nz x := (nz_eq_D x).symm

theorem nzList_cons_ne_zero {e : ℕ} (he : e ≠ 0) (u : List ℕ) :
    nzList (e :: u) = 1 + nzList u := by
  unfold nzList
  rw [List.filter_cons, if_pos (decide_eq_true he), List.length_cons]
  omega

private theorem D_injective {x y : ℕ} (h : D x = D y) : x = y := by
  have hdig : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective h
  rw [← Nat.ofDigits_digits 10 x, ← Nat.ofDigits_digits 10 y, hdig]

private theorem D_pos_cons {x : ℕ} (hx : 0 < x) : ∃ e u, D x = e :: u ∧ e ≠ 0 := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hlast := Nat.getLast_digit_ne_zero 10 hx.ne'
  rw [List.getLast_eq_head_reverse hne] at hlast
  cases hD : D x with
  | nil =>
    exfalso
    have : (Nat.digits 10 x).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    exact this hD
  | cons e u =>
    refine ⟨e, u, rfl, ?_⟩
    have hhead : (Nat.digits 10 x).reverse.head (List.reverse_ne_nil_iff.mpr hne) = e := by
      change (D x).head _ = e
      simp [hD]
    rw [← hhead]
    exact hlast

private theorem lag_D_eq {a : ℕ → ℕ} {n r r' : ℕ}
    (h1 : Lag a (n + 1) r) (h2 : Lag a (n + 1) r') : D r = D r' := by
  unfold Lag at h1 h2
  exact List.append_cancel_left (h1.symm.trans h2)

private theorem lt_of_D_len_lt {x y : ℕ} (h : (D x).length < (D y).length) : x < y := by
  by_contra! hle
  have hlen : (D y).length ≤ (D x).length := len_mono hle
  omega

/-! ### Part 1: Exact counting of guarded prefix lengths -/

/-- The finite set of all guarded split positions `k < v.length` (including `k = 0` when
the head of `v` is nonzero) has cardinality **exactly** `nzList v`. -/
theorem card_guarded_prefix_lengths_eq (v : List ℕ) :
    ((Finset.range v.length).filter
      (fun k => ∃ p m, v = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)).card =
      nzList v := by
  induction v with
  | nil =>
    simp [nzList]
  | cons d w ih =>
    let P := fun (l : List ℕ) (k : ℕ) =>
      ∃ p m, l = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t
    let S := (Finset.range (d :: w).length).filter (P (d :: w))
    let Sw := (Finset.range w.length).filter (P w)
    have hPsucc : ∀ j, P (d :: w) (j + 1) ↔ P w j := by
      intro j
      constructor
      · rintro ⟨p, m, hpm, hplen, hmne, hm0⟩
        cases p with
        | nil => simp at hplen
        | cons d' p' =>
          have hcons := List.cons.inj hpm
          exact ⟨p', m, hcons.2, by simpa using hplen, hmne, hm0⟩
      · rintro ⟨p', m, hpm, hplen, hmne, hm0⟩
        exact ⟨d :: p', m, by simp [hpm], by simp [hplen], hmne, hm0⟩
    have hP0 : P (d :: w) 0 ↔ d ≠ 0 := by
      constructor
      · rintro ⟨p, m, hpm, hplen, _, hm0⟩
        have hp : p = [] := List.eq_nil_of_length_eq_zero hplen
        subst hp
        simp only [List.nil_append] at hpm
        intro hd0
        subst hd0
        exact hm0 w hpm.symm
      · intro hd0
        refine ⟨[], d :: w, rfl, rfl, List.cons_ne_nil d w, ?_⟩
        intro t ht
        exact hd0 (List.cons.inj ht).1
    have hcard_img : (Sw.image Nat.succ).card = Sw.card :=
      Finset.card_image_of_injective Sw Nat.succ_injective
    have hnot0 : (0 : ℕ) ∉ Sw.image Nat.succ := by
      simp
    by_cases hd0 : d = 0
    · have hSeq : S = Sw.image Nat.succ := by
        ext k
        simp only [S, Sw, Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.length_cons]
        cases k with
        | zero =>
          constructor
          · intro ⟨_, h0⟩; exact False.elim ((hP0.mp h0) hd0)
          · rintro ⟨_, _, h⟩; omega
        | succ j =>
          constructor
          · intro ⟨hjt, hPj⟩
            exact ⟨j, ⟨by omega, (hPsucc j).mp hPj⟩, rfl⟩
          · rintro ⟨j', ⟨hj', hPj'⟩, heq⟩
            have : j' = j := Nat.succ.inj heq
            subst this
            exact ⟨by omega, (hPsucc j').mpr hPj'⟩
      have hnz : nzList (d :: w) = nzList w := by
        subst hd0
        simp [nzList]
      change S.card = nzList (d :: w)
      rw [hSeq, hcard_img, hnz]
      exact ih
    · have hSeq : S = insert 0 (Sw.image Nat.succ) := by
        ext k
        simp only [S, Sw, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
          Finset.mem_image, List.length_cons]
        cases k with
        | zero =>
          constructor
          · intro _; exact Or.inl rfl
          · intro _; exact ⟨by omega, hP0.mpr hd0⟩
        | succ j =>
          constructor
          · intro ⟨hjt, hPj⟩
            exact Or.inr ⟨j, ⟨by omega, (hPsucc j).mp hPj⟩, rfl⟩
          · rintro (h0 | ⟨j', ⟨hj', hPj'⟩, heq⟩)
            · omega
            · have : j' = j := Nat.succ.inj heq
              subst this
              exact ⟨by omega, (hPsucc j').mpr hPj'⟩
      have hnz : nzList (d :: w) = 1 + nzList w := nzList_cons_ne_zero hd0 w
      change S.card = nzList (d :: w)
      rw [hSeq, Finset.card_insert_of_notMem hnot0, hcard_img, hnz, ih]
      omega

/-- Every nonzero-headed decimal word `v = e :: u` (`e ≠ 0`) has **exactly** `nzList v - 1`
strict guarded prefix lengths (`1 ≤ k < v.length`). -/
theorem card_strict_guarded_prefix_lengths_eq {e : ℕ} (he : e ≠ 0) (u : List ℕ) :
    ((Finset.Ico 1 (e :: u).length).filter
      (fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)).card =
      nzList (e :: u) - 1 := by
  let P := fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t
  have hfull := card_guarded_prefix_lengths_eq (e :: u)
  have hP0 : P 0 := ⟨[], e :: u, rfl, rfl, List.cons_ne_nil e u, fun t ht => he (List.cons.inj ht).1⟩
  have hsplit : (Finset.range (e :: u).length).filter P =
      insert 0 ((Finset.Ico 1 (e :: u).length).filter P) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      List.length_cons]
    cases k with
    | zero =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨by omega, hP0⟩
    | succ j =>
      constructor
      · intro ⟨hj, hP⟩; exact Or.inr ⟨⟨by omega, hj⟩, hP⟩
      · rintro (h0 | ⟨⟨_, hj⟩, hP⟩)
        · omega
        · exact ⟨hj, hP⟩
  have hnot0 : (0 : ℕ) ∉ (Finset.Ico 1 (e :: u).length).filter P := by simp
  have hcard : ((Finset.range (e :: u).length).filter P).card =
      1 + ((Finset.Ico 1 (e :: u).length).filter P).card := by
    rw [hsplit, Finset.card_insert_of_notMem hnot0]
    omega
  change ((Finset.range (e :: u).length).filter P).card = nzList (e :: u) at hfull
  change ((Finset.Ico 1 (e :: u).length).filter P).card = nzList (e :: u) - 1
  omega

/-! ### Part 2: Unconditional queue-head prefix exposure on OEIS A301743 -/

/-- **Unconditional unexposed queue-head hit bound**:
if `v = e :: u` (`e ≠ 0`), at most `nzList v - 1` steps `n ≥ 11` can simultaneously have
`v <+: D r_n` (`Lag a (n + 1) r_n`) and `¬ (v <+: D (a (n + 1)))`. -/
theorem queue_prefix_unexposed_card_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 11 ≤ n ∧ (∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r) ∧
      ¬ ((e :: u) <+: D (a (n + 1)))) :
    S.card ≤ nzList (e :: u) - 1 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let G := (Finset.Ico 1 (e :: u).length).filter
    (fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)
  let f : ℕ → ℕ := fun n => (D (a (n + 1))).length
  have hpref : ∀ n ∈ S, D (a (n + 1)) <+: e :: u := by
    intro n hn
    obtain ⟨hn11, ⟨r, hlag, hvpre⟩, hnot⟩ := hS n hn
    obtain ⟨r', hlag', _, ⟨_, _, ⟨rest, hrest, _⟩⟩, _⟩ := (actual_queue ha).1.2 n hn11
    have hr_eq : D r = D r' := lag_D_eq hlag hlag'
    have hapre : D (a (n + 1)) <+: D r := by
      rw [hr_eq]
      exact ⟨rest, hrest.symm⟩
    rcases List.prefix_or_prefix_of_prefix hvpre hapre with h | h
    · exact False.elim (hnot h)
    · exact h
  have hsub : S.image f ⊆ G := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hn11, ⟨r, hlag, ⟨tail, htail⟩⟩, hnot⟩ := hS n hn
    obtain ⟨r', hlag', _, ⟨hapos, _, ⟨rest, hrest, hrest0⟩⟩, _⟩ := (actual_queue ha).1.2 n hn11
    have hr_eq : D r = D r' := lag_D_eq hlag hlag'
    obtain ⟨m, hm⟩ := hpref n hn
    have hm_ne : m ≠ [] := by
      intro hm0
      subst hm0
      rw [List.append_nil] at hm
      exact hnot ⟨[], by rw [List.append_nil]; exact hm.symm⟩
    have hm0 : ∀ t, m ≠ 0 :: t := by
      intro t hmt
      have heq1 : D (a (n + 1)) ++ rest = D r := by rw [hr_eq]; exact hrest.symm
      have heq2 : D (a (n + 1)) ++ (m ++ tail) = D r := by
        rw [← List.append_assoc, hm, htail]
      have hrest_eq : rest = m ++ tail := List.append_cancel_left (heq1.trans heq2.symm)
      rw [hmt, List.cons_append] at hrest_eq
      exact hrest0 (t ++ tail) hrest_eq
    have hp_pos : 1 ≤ (D (a (n + 1))).length := by
      obtain ⟨e', u', hD', _⟩ := D_pos_cons hapos
      rw [hD', List.length_cons]
      omega
    have hp_lt : (D (a (n + 1))).length < (e :: u).length := by
      have hm_pos : 0 < m.length := List.length_pos_of_ne_nil hm_ne
      have hlen := congrArg List.length hm
      rw [List.length_append] at hlen
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp_pos, hp_lt⟩,
       ⟨D (a (n + 1)), m, hm.symm, rfl, hm_ne, hm0⟩⟩
  have hinj : Set.InjOn f ↑S := by
    intro n1 hn1 n2 hn2 hlen
    have hp1 := hpref n1 hn1
    have hp2 := hpref n2 hn2
    have hDeq : D (a (n1 + 1)) = D (a (n2 + 1)) := by
      rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h | h
      · exact h.eq_of_length hlen
      · exact (h.eq_of_length hlen.symm).symm
    have haeq : a (n1 + 1) = a (n2 + 1) := D_injective hDeq
    have hidx : n1 + 1 = n2 + 1 := hv.2.1 haeq
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (le_of_eq (card_strict_guarded_prefix_lengths_eq he u))

/-- **Quantitative queue-head prefix exposure**:
among any `S` of steps `n ≥ 11` where `e :: u <+: D r_n` (`e ≠ 0`), at least
`S.card - (nzList (e :: u) - 1)` steps expose `e :: u <+: D (a (n + 1))`. -/
theorem queue_prefix_hits_expose_term_prefix {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r) :
    S.card - (nzList (e :: u) - 1) ≤
      (S.filter (fun n => (e :: u) <+: D (a (n + 1)))).card := by
  let Bad := S.filter (fun n => ¬ ((e :: u) <+: D (a (n + 1))))
  let Good := S.filter (fun n => (e :: u) <+: D (a (n + 1)))
  have hsplit : Good.card + Bad.card = S.card :=
    card_filter_add_not S (fun n => (e :: u) <+: D (a (n + 1)))
  have hbad : Bad.card ≤ nzList (e :: u) - 1 := by
    apply queue_prefix_unexposed_card_le ha he u
    intro n hn
    obtain ⟨hnS, hnot⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn11, hr⟩ := hS n hnS
    exact ⟨hn11, hr, hnot⟩
  change S.card - (nzList (e :: u) - 1) ≤ Good.card
  omega

/-- **Existence form**: `nzList (e :: u)` queue-head hits of `e :: u` (`e ≠ 0`) force at least
one term-prefix hit `e :: u <+: D (a (n + 1))`. -/
theorem queue_prefix_nz_hits_expose_term_prefix {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r)
    (hcard : nzList (e :: u) ≤ S.card) :
    ∃ n ∈ S, (e :: u) <+: D (a (n + 1)) := by
  have hpos : 1 ≤ nzList (e :: u) := by rw [nzList_cons_ne_zero he u]; omega
  have hgood := queue_prefix_hits_expose_term_prefix ha he u hS
  have hne : (S.filter (fun n => (e :: u) <+: D (a (n + 1)))).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨n, hn⟩ := hne
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- **Infinitely many queue-head hits force infinitely many term-prefix hits**:
if `e :: u` (`e ≠ 0`) appears as a prefix of `D r_n` for arbitrarily large `n`, then
`e :: u <+: D (a (n + 1))` holds for arbitrarily large `n`. -/
theorem queue_prefix_io_exposes_term_prefix_io {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ)
    (hio : ∀ N, ∃ n ≥ N, ∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r) :
    ∀ N, ∃ n ≥ N, (e :: u) <+: D (a (n + 1)) := by
  intro N
  have hex_set : ∀ k, ∃ S : Finset ℕ, S.card = k ∧
      ∀ n ∈ S, max N 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r := by
    intro k
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hScard, hSprop⟩ := ih
      let M := max (max N 11) (S.sup id + 1)
      obtain ⟨n, hnM, hr⟩ := hio M
      have hn_not : n ∉ S := by
        intro hmem
        have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
        have hgt : S.sup id + 1 ≤ n := (le_max_right _ _).trans hnM
        omega
      refine ⟨insert n S, by rw [Finset.card_insert_of_notMem hn_not, hScard], ?_⟩
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · exact ⟨(le_max_left _ _).trans hnM, hr⟩
      · exact hSprop m hmS
  obtain ⟨S, hScard, hSprop⟩ := hex_set (nzList (e :: u))
  obtain ⟨n, hnS, hpre⟩ := queue_prefix_nz_hits_expose_term_prefix ha he u
    (fun m hm => ⟨(le_max_right N 11).trans (hSprop m hm).1, (hSprop m hm).2⟩)
    (by omega)
  exact ⟨n, (le_max_left N 11).trans (hSprop n hnS).1, hpre⟩

/-- **Single queue-head hit + queue-head recurrence on unexposed hits forces term-prefix exposure**. -/
theorem queue_head_recurrence_exposes_term_prefix {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ)
    (hhit : ∃ n₀ ≥ 11, ∃ r, Lag a (n₀ + 1) r ∧ (e :: u) <+: D r)
    (hrec : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (e :: u) <+: D r →
      ¬ ((e :: u) <+: D (a (n + 1))) →
      ∃ n' > n, ∃ r', Lag a (n' + 1) r' ∧ (e :: u) <+: D r') :
    ∃ n ≥ 11, (e :: u) <+: D (a (n + 1)) := by
  by_contra hno
  push Not at hno
  have hchain : ∀ k, ∃ n ≥ 11, (∃ r, Lag a (n + 1) r ∧ (e :: u) <+: D r) ∧
      ∃ S : Finset ℕ, S.card = k + 1 ∧ (∀ m ∈ S, m ≤ n) ∧
        ∀ m ∈ S, 11 ≤ m ∧ ∃ r, Lag a (m + 1) r ∧ (e :: u) <+: D r := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n₀, hn0, hr0⟩ := hhit
      refine ⟨n₀, hn0, hr0, {n₀}, by simp, fun m hm => by simp at hm; omega, ?_⟩
      intro m hm
      simp at hm; subst hm
      exact ⟨hn0, hr0⟩
    | succ k ih =>
      obtain ⟨n, hn11, ⟨r, hlag, hpre⟩, S, hScard, hSle, hSprop⟩ := ih
      obtain ⟨n', hn'gt, hr'⟩ := hrec n hn11 r hlag hpre (hno n hn11)
      have hn'_not : n' ∉ S := by
        intro hmem
        have := hSle n' hmem
        omega
      refine ⟨n', by omega, hr', insert n' S,
        by rw [Finset.card_insert_of_notMem hn'_not, hScard], ?_, ?_⟩
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmS
        · exact le_rfl
        · exact (hSle m hmS).trans (by omega)
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmS
        · exact ⟨by omega, hr'⟩
        · exact hSprop m hmS
  obtain ⟨_, _, _, S, hScard, _, hSprop⟩ := hchain (nzList (e :: u))
  obtain ⟨n, hnS, hpre⟩ := queue_prefix_nz_hits_expose_term_prefix ha he u hSprop (by omega)
  exact hno n (hSprop n hnS).1 hpre

/-! ### Part 3: Exact guarded-cut multiplicity bounds for missing integers -/

/-- **Unconditional guarded-cut ceiling for missing integers**:
if `x > 0` never appears in `a` (`∀ i, a i ≠ x`), then `x` can be a valid guarded cut
`Cut r_n x` (`Lag a (n + 1) r_n`, `n ≥ 11`) at most `nz x - 1` times in total! -/
theorem missing_val_guarded_cut_card_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {x : ℕ} (hx : 0 < x) (hmiss : ∀ i, a i ≠ x) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ Cut r x) :
    S.card ≤ nz x - 1 := by
  obtain ⟨e, u, hDx, he⟩ := D_pos_cons hx
  have hnz_eq : nzList (e :: u) = nz x := by rw [← hDx, nzList_D]
  rw [← hnz_eq]
  apply queue_prefix_unexposed_card_le ha he u
  intro n hn
  obtain ⟨hn11, ⟨r, hlag, hcut⟩⟩ := hS n hn
  obtain ⟨rest, hrest, hrest0⟩ := hcut
  refine ⟨hn11, ⟨r, hlag, ⟨rest, by rw [← hDx, hrest]⟩⟩, ?_⟩
  intro hpre
  rw [← hDx] at hpre
  obtain ⟨r', hlag', _, _, hmin⟩ := (actual_queue ha).1.2 n hn11
  have hr_eq : D r = D r' := lag_D_eq hlag hlag'
  have hcut' : Cut r' x := ⟨rest, by rw [← hr_eq]; exact hrest, hrest0⟩
  have hle : a (n + 1) ≤ x := hmin x hx hcut' (fun i _ => hmiss i)
  have hlen_le : (D x).length ≤ (D (a (n + 1))).length := hpre.length_le
  rcases eq_or_lt_of_le hlen_le with heq | hlt
  · have hDeq : D x = D (a (n + 1)) := hpre.eq_of_length heq
    exact hmiss (n + 1) (D_injective hDeq).symm
  · have hgt : x < a (n + 1) := lt_of_D_len_lt hlt
    omega

/-- **Exact guarded-cut membership criterion**:
if `x > 0` is a valid guarded cut of `r_n` (`n ≥ 11`) at `nz x` distinct steps, then
`x ∈ Set.range a`. -/
theorem guarded_cut_hits_force_membership {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {x : ℕ} (hx : 0 < x) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ Cut r x)
    (hcard : nz x ≤ S.card) :
    ∃ i, a i = x := by
  by_contra hmiss
  push Not at hmiss
  have hle := missing_val_guarded_cut_card_le ha hx hmiss hS
  have hpos : 1 ≤ nz x := nz_pos hx
  omega

/-- **Single-nonzero-digit immediate capture**:
if `x > 0` has `nz x = 1` (i.e. `x = d * 10^t`, `1 ≤ d ≤ 9`), then a SINGLE guarded cut
`Cut r_n x` at any `n ≥ 11` forces `∃ i ≤ n + 1, a i = x`. -/
theorem single_nz_guarded_cut_immediate {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {x n r : ℕ} (hx : 0 < x) (hnz1 : nz x = 1) (hn : 11 ≤ n)
    (hlag : Lag a (n + 1) r) (hcut : Cut r x) :
    ∃ i ≤ n + 1, a i = x := by
  by_cases hprev : ∃ i ≤ n, a i = x
  · obtain ⟨i, hi, heq⟩ := hprev
    exact ⟨i, by omega, heq⟩
  · push Not at hprev
    obtain ⟨r', hlag', _, ⟨hapos, _, ⟨rest, hrest, hrest0⟩⟩, hmin⟩ := (actual_queue ha).1.2 n hn
    have hr_eq : D r = D r' := lag_D_eq hlag hlag'
    obtain ⟨u, hu, hu0⟩ := hcut
    have hcut' : Cut r' x := ⟨u, by rw [← hr_eq]; exact hu, hu0⟩
    have hle : a (n + 1) ≤ x := hmin x hx hcut' hprev
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨n + 1, le_rfl, heq⟩
    · exfalso
      have hapre : D (a (n + 1)) <+: D r := ⟨rest, by rw [hr_eq]; exact hrest.symm⟩
      have hxpre : D x <+: D r := ⟨u, hu.symm⟩
      have hsub : D (a (n + 1)) <+: D x := by
        rcases List.prefix_or_prefix_of_prefix hapre hxpre with h | h
        · exact h
        · rcases eq_or_lt_of_le h.length_le with hleneq | hlenlt
          · have : x = a (n + 1) := D_injective (h.eq_of_length hleneq)
            omega
          · have := lt_of_D_len_lt hlenlt
            omega
      obtain ⟨m, hm⟩ := hsub
      have hm_ne : m ≠ [] := by
        intro hm0
        subst hm0
        rw [List.append_nil] at hm
        have : a (n + 1) = x := D_injective hm
        omega
      have hm0 : ∀ t, m ≠ 0 :: t := by
        intro t hmt
        have heq1 : D (a (n + 1)) ++ rest = D r := by rw [hr_eq]; exact hrest.symm
        have heq2 : D (a (n + 1)) ++ (m ++ u) = D r := by
          rw [← List.append_assoc, hm]; exact hu.symm
        have hrest_eq : rest = m ++ u := List.append_cancel_left (heq1.trans heq2.symm)
        rw [hmt, List.cons_append] at hrest_eq
        exact hrest0 (t ++ u) hrest_eq
      obtain ⟨e, v, hDx, he⟩ := D_pos_cons hx
      have hG0 := card_strict_guarded_prefix_lengths_eq he v
      have hnz_ev : nzList (e :: v) = 1 := by rw [← hDx, nzList_D, hnz1]
      rw [hnz_ev] at hG0
      have hp_pos : 1 ≤ (D (a (n + 1))).length := by
        obtain ⟨e', v', hD', _⟩ := D_pos_cons hapos
        rw [hD', List.length_cons]; omega
      have hp_lt : (D (a (n + 1))).length < (e :: v).length := by
        have hlen := congrArg List.length hm
        rw [hDx, List.length_append] at hlen
        have := List.length_pos_of_ne_nil hm_ne
        omega
      have hmem : (D (a (n + 1))).length ∈
          (Finset.Ico 1 (e :: v).length).filter
            (fun k => ∃ p m', e :: v = p ++ m' ∧ p.length = k ∧ m' ≠ [] ∧ ∀ t, m' ≠ 0 :: t) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hp_pos, hp_lt⟩,
           ⟨D (a (n + 1)), m, by rw [← hDx, hm], rfl, hm_ne, hm0⟩⟩
      have hpos_card : 0 < ((Finset.Ico 1 (e :: v).length).filter
          (fun k => ∃ p m', e :: v = p ++ m' ∧ p.length = k ∧ m' ≠ [] ∧ ∀ t, m' ≠ 0 :: t)).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega

/-- **Direct surjectivity criterion for OEIS A301743**:
if every `x > 0` appears as a valid guarded cut `Cut r_n x` (`n ≥ 11`) at least `nz x` times,
then `a` is surjective onto `ℕ+`. -/
theorem all_guarded_cuts_nz_times_implies_surjective {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hcuts : ∀ x > 0, ∃ S : Finset ℕ,
      (∀ n ∈ S, 11 ≤ n ∧ ∃ r, Lag a (n + 1) r ∧ Cut r x) ∧ nz x ≤ S.card) :
    ∀ x > 0, ∃ i, a i = x := by
  intro x hx
  obtain ⟨S, hS, hcard⟩ := hcuts x hx
  exact guarded_cut_hits_force_membership ha hx hS hcard

/-! ### Part 4: Guarded-prefix exclusion and minimal missing integer queue-head law -/

/-- **Unconditional nonzero-extension exclusion for any missing integer**:
if `m > 0` never appears in `a` (`∀ i, a i ≠ m`), then for every `n ≥ 12` and every
nonzero digit `d ≠ 0`, `D m ++ [d]` is NEVER a prefix of `D (a n)`. -/
theorem missing_forbids_nonzero_prefixed_extension {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m n d : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) (hn : 12 ≤ n) (hd : d ≠ 0) :
    ¬ (D m ++ [d] <+: D (a n)) := by
  intro hpre
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨r, _, _, ⟨_, _, ⟨rest, hrest, _⟩⟩, hmin⟩ := (actual_queue ha).1.2 k (by omega)
    obtain ⟨tail, htail⟩ := hpre
    have hcut : Cut r m := by
      refine ⟨d :: (tail ++ rest), ?_, fun v hv => hd (List.cons.inj hv).1⟩
      change D r = D (a (k + 1)) ++ rest at hrest
      rw [hrest, ← htail]
      simp [List.append_assoc]
    have hle : a (k + 1) ≤ m := hmin m hm hcut (fun i _ => hmiss i)
    have hlen : (D m).length < (D (a (k + 1))).length := by
      have := congrArg List.length htail
      simp [List.length_append] at this
      omega
    have hgt : m < a (k + 1) := lt_of_D_len_lt hlen
    omega

/-- **Minimal missing integer queue-head characterization**:
if `m > 0` never appears in `a`, and every positive integer `y < m` has already appeared in
`{a 0, ..., a N}`, then for every `n ≥ max 11 N` and `Lag a (n + 1) r`:
1. `¬ Cut r m` (zero guarded-cut hits of `m` ever again);
2. If `D m <+: D r`, then `D m ++ [0] <+: D r` AND `D m ++ [0] <+: D (a (n + 1))`. -/
theorem minimal_missing_never_guarded_cut_late {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m N : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m)
    (hexh : ∀ y, 0 < y → y < m → ∃ i ≤ N, a i = y)
    {n r : ℕ} (hn : max 11 N ≤ n) (hlag : Lag a (n + 1) r) :
    ¬ Cut r m ∧ (D m <+: D r → D m ++ [0] <+: D r ∧ D m ++ [0] <+: D (a (n + 1))) := by
  have hn11 : 11 ≤ n := (le_max_left 11 N).trans hn
  have hnN : N ≤ n := (le_max_right 11 N).trans hn
  obtain ⟨r', hlag', _, ⟨hapos, hfresh, ⟨rest, hrest, hrest0⟩⟩, hmin⟩ := (actual_queue ha).1.2 n hn11
  have hr_eq : D r = D r' := lag_D_eq hlag hlag'
  have hge_m : m < a (n + 1) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hmiss (n + 1) heq
    · obtain ⟨i, hiN, hieq⟩ := hexh (a (n + 1)) hapos hlt
      exact hfresh i (hiN.trans hnN) hieq
  have hnotcut : ¬ Cut r m := by
    intro ⟨u, hu, hu0⟩
    have hcut' : Cut r' m := ⟨u, by rw [← hr_eq]; exact hu, hu0⟩
    have hle : a (n + 1) ≤ m := hmin m hm hcut' (fun i _ => hmiss i)
    omega
  refine ⟨hnotcut, ?_⟩
  intro hmpre
  have hapre : D (a (n + 1)) <+: D r := ⟨rest, by rw [hr_eq]; exact hrest.symm⟩
  have hm_sub_a : D m <+: D (a (n + 1)) := by
    rcases List.prefix_or_prefix_of_prefix hmpre hapre with h | h
    · exact h
    · rcases eq_or_lt_of_le h.length_le with heq | hlt
      · have : a (n + 1) = m := D_injective (h.eq_of_length heq)
        omega
      · have := lt_of_D_len_lt hlt
        omega
  obtain ⟨tail, htail⟩ := hm_sub_a
  cases tail with
  | nil =>
    rw [List.append_nil] at htail
    have : m = a (n + 1) := D_injective htail
    omega
  | cons d t =>
    have hd0 : d = 0 := by
      by_contra hdne
      have hbad : D m ++ [d] <+: D (a (n + 1)) := ⟨t, by rw [← htail]; simp [List.append_assoc]⟩
      exact missing_forbids_nonzero_prefixed_extension ha hm hmiss (by omega) hdne hbad
    subst hd0
    have hpre_a : D m ++ [0] <+: D (a (n + 1)) := ⟨t, by rw [← htail]; simp [List.append_assoc]⟩
    exact ⟨hpre_a.trans hapre, hpre_a⟩

end Sum301.QueueExposure
