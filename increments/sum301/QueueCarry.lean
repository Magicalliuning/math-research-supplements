import ZeroSparse
import NoTail
import Transport

/-!
# Unconditional queue-length telescoping, carry/descent laws, and zero-inclusive terminal rules
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
-/

namespace Sum301.QueueCarry
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open scoped Classical

/-- Exact telescoping identity for the queue remainder length on A301743:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`(D r).length + 1 = ∑ i < n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length)`. -/
theorem queue_length_telescoping {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (_hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + 1 =
      ∑ i ∈ Finset.range n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) := by
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have hD0 : (D (a 0)).length = 1 := by rw [ha0]; decide
  have hsum_terms : (digitStr a (n + 1)).length =
      1 + ∑ i ∈ Finset.range n, (D (a (i + 1))).length := by
    rw [digitStr_length_eq_sum, Finset.sum_range_succ', hD0, Nat.add_comm]
  have hsum_sums : (digitStr (sums a) n).length =
      ∑ i ∈ Finset.range n, (D (a i + a (i + 1))).length :=
    digitStr_length_eq_sum (sums a) n
  have hlag_len : (digitStr (sums a) n).length = (digitStr a (n + 1)).length + (D r).length := by
    have h : digitStr (sums a) n = digitStr a (n + 1) ++ D r := lag
    rw [h, List.length_append]
  have hadd : ∑ i ∈ Finset.range n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) +
      ∑ i ∈ Finset.range n, (D (a (i + 1))).length =
      ∑ i ∈ Finset.range n, (D (a i + a (i + 1))).length := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (len_mono (Nat.le_add_left (a (i + 1)) (a i)))
  omega

/-- Quantitative unconditional logarithmic lower bound on cumulative
digit-length excess (carries plus descents) up to index `n`. -/
theorem queue_carry_log_lower {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    Nat.log 10 n + 2 ≤
      ∑ i ∈ Finset.range n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) := by
  obtain ⟨r, lag, hr, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hlog : Nat.log 10 n < (D r).length := by
    have hpow : 10 ^ Nat.log 10 n ≤ n := Nat.pow_log_le_self 10 (by omega)
    simp only [D, List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) r).mpr (hpow.trans (by omega : n ≤ r))
  have htel := queue_length_telescoping ha hn lag
  omega

/-- Unconditionally, `a i + a (i + 1)` strictly exceeds `a (i + 1)` in decimal length
for infinitely many indices `i`. (Removes the surjectivity assumption of Inventory.late_carry.) -/
theorem infinitely_many_overflows {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, (D (a (i + 1))).length < (D (a i + a (i + 1))).length := by
  by_contra! h
  let S0 := ∑ i ∈ Finset.range N, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length)
  let n := max 11 (max N (10^S0))
  have hlog : S0 ≤ Nat.log 10 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 10) (by omega)).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hlb := queue_carry_log_lower ha (n := n) (le_max_left 11 _)
  have hsplit : ∑ i ∈ Finset.range n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) = S0 := by
    have hNn : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hNn
    rw [hm]
    clear hlog hlb hNn hm
    induction m with
    | zero => simp [S0]
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.sum_range_succ, ih]
      have hle : (D (a (N + m) + a (N + m + 1))).length ≤ (D (a (N + m + 1))).length :=
        h (N + m) (Nat.le_add_right _ _)
      omega
  omega

/-- Unconditionally, infinitely many steps are either a descent (`a (i+1) < a i`)
or a true length-increasing carry (`max |D(a i)| |D(a(i+1))| < |D(a i + a(i+1))|`). -/
theorem infinitely_many_descents_or_carries {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a (i + 1) < a i ∨
      max (D (a i)).length (D (a (i + 1))).length < (D (a i + a (i + 1))).length := by
  obtain ⟨i, hi, hlt⟩ := infinitely_many_overflows ha N
  refine ⟨i, hi, ?_⟩
  by_cases hdesc : a (i + 1) < a i
  · exact Or.inl hdesc
  · right
    have hle : (D (a i)).length ≤ (D (a (i + 1))).length := len_mono (Nat.le_of_not_lt hdesc)
    rw [max_eq_right hle]
    exact hlt

/-- Unconditionally, the queue remainder is properly cut (`a (n+1) < r`) infinitely often. -/
theorem infinitely_many_proper_cuts {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ n ≥ N, ∃ r, Lag a (n + 1) r ∧ a (n + 1) < r := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  obtain ⟨i, hi, hne⟩ := no_fibonacci cut hv.1 (max 11 N)
  by_contra! hall
  -- Wait: use no_fibonacci on max 11 N directly by contradiction against the full tail.
  have heq_step (n : ℕ) (hn : max 11 N ≤ n) :
      ∃ r, Lag a (n + 1) r ∧ a (n + 1) = r := by
    obtain ⟨r, lag, _, hprev⟩ := lag_large ha (n := n + 1) (by omega)
    have hle : a (n + 1) ≤ r := by
      rw [ha (n + 1)]
      exact Nat.sInf_le ((actual_queue ha).2 n (by omega) r lag r
        ((hv.1 n).trans (hprev n (by omega)))
        (fun j hj => (hprev j (by omega)).ne)
        ⟨[], by simp, by simp⟩)
    have hge : r ≤ a (n + 1) := hall n (by omega) r lag
    exact ⟨r, lag, le_antisymm hle hge⟩
  have hfib (n : ℕ) (hn : max 11 N ≤ n) : a (n + 2) = a n + a (n + 1) := by
    obtain ⟨r, lag, hr⟩ := heq_step n hn
    obtain ⟨s, lag', hs⟩ := heq_step (n + 1) (by omega)
    have lag_orig := lag'
    unfold Lag at lag lag'
    change digitStr (sums a) n = digitStr a (n + 1) ++ D r at lag
    change digitStr (sums a) (n + 1) = digitStr a (n + 2) ++ D s at lag'
    rw [step (sums a) n, lag, step a (n + 1), hr, List.append_assoc, List.append_assoc] at lag'
    have hD : D (a n + a (n + 1)) = D s := List.append_cancel_left (List.append_cancel_left lag')
    have hsum_eq : a n + a (n + 1) = s := Nat.digits_inj_iff.mp (List.reverse_injective hD)
    have ha_next : a (n + 2) = s := by
      obtain ⟨s', lag'', hs'⟩ := heq_step (n + 1) (by omega)
      have heq_s : s = s' := by
        unfold Lag at lag_orig lag''
        change digitStr (sums a) (n + 1) = digitStr a (n + 2) ++ D s at lag_orig
        change digitStr (sums a) (n + 1) = digitStr a (n + 2) ++ D s' at lag''
        exact Nat.digits_inj_iff.mp (List.reverse_injective
          (List.append_cancel_left (lag_orig.symm.trans lag'')))
      exact heq_s.symm ▸ hs'
    exact ha_next.trans hsum_eq.symm
  exact hne (hfib i hi)

/-- Unconditional seed-or-alphabet law for any eventual units alphabet `R`:
for every sufficiently late adjacent sum `a i + a (i + 1)`, either its units digit
lies in `R`, or one of finitely many early terms `a l` (`l < max s N`) occurs as
its exact decimal suffix (with the digit immediately above `a l` also lying in `R`). -/
theorem sum_suffix_in_alphabet_or_seed {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    {R : ℕ → Prop} {N : ℕ} (hR : ∀ i ≥ N, R (a i % 10)) :
    ∃ I, ∀ i ≥ I,
      R ((a i + a (i + 1)) % 10) ∨
        ∃ l < max s N,
          a l = (a i + a (i + 1)) % 10^((D (a l)).length) ∧
          R (Sum301.Transport.digit (a i + a (i + 1)) (D (a l)).length) := by
  obtain ⟨A, hA⟩ := ahead ha
  obtain ⟨L, hL⟩ := late_large ha.2.1 (10^((Finset.range (max s N)).sup (fun i => (D (a i)).length) + 1))
  refine ⟨max (max s N) (max A L), ?_⟩
  intro i hi
  have h1 := hA i (by omega)
  obtain ⟨j, hj, w, d, v, hd, hsum, hterm⟩ := locate ha h1
  by_cases hw : w = []
  · subst hw
    rw [List.append_nil] at hsum
    cases j with
    | zero => omega
    | succ j' =>
      have hval := congrArg V hsum
      rw [last, last] at hval
      have hmod := congrArg (· % 10) hval
      have hsum_mod : sums a i % 10 = a j' % 10 := by
        have hlen1 : 1 ≤ (D (sums a i)).length := by
          obtain ⟨b, u, hb, _⟩ := starts (show 0 < sums a i from add_pos (ha.1 i) (ha.1 (i + 1)))
          rw [hb]; simp
        have hlen2 : 1 ≤ (D (a j')).length := by
          obtain ⟨b, u, hb, _⟩ := starts (ha.1 j')
          rw [hb]; simp
        have hp1 : 10 ∣ 10^(D (sums a i)).length := by
          simpa using Nat.pow_dvd_pow 10 hlen1
        have hp2 : 10 ∣ 10^(D (a j')).length := by
          simpa using Nat.pow_dvd_pow 10 hlen2
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
        rw [Nat.add_mod (a j'), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
        simpa [sums] using hmod
      exact Or.inl (hsum_mod.symm ▸ hR j' (by omega))
  · have hpos_w : 0 < V w := (prefix_value (ha.1 j) hw hterm).1
    have hD_w : D (V w) = w := digits_of_prefix_val (ha.1 j) hw hterm
    rw [← hD_w] at hterm
    obtain ⟨l, _, hl⟩ := cut j (by omega) (V w) d v hpos_w hd hterm
    have hval := congrArg V hsum
    rw [last, concat, ← hD_w, eval_digits, ← hl] at hval
    have hVw_mod : (a i + a (i + 1)) % 10 = a l % 10 := by
      have hmod := congrArg (· % 10) hval
      have hlen1 : 1 ≤ (D (sums a i)).length := by
        obtain ⟨b, u, hb, _⟩ := starts (show 0 < sums a i from add_pos (ha.1 i) (ha.1 (i + 1)))
        rw [hb]; simp
      have hlen2 : 1 ≤ (D (a l)).length := by
        obtain ⟨b, u, hb, _⟩ := starts (ha.1 l)
        rw [hb]; simp
      have hp1 : 10 ∣ 10^(D (sums a i)).length := by
        simpa using Nat.pow_dvd_pow 10 hlen1
      have hp2 : 10 ∣ 10^(D (a l)).length := by
        simpa using Nat.pow_dvd_pow 10 hlen2
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
      rw [Nat.add_mod (a l), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
      simpa [sums] using hmod
    by_cases hlate : max s N ≤ l
    · exact Or.inl (hVw_mod.symm ▸ hR l (by omega))
    · right
      have hle_sup : (D (a l)).length ≤
          (Finset.range (max s N)).sup (fun t => (D (a t)).length) :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr (by omega))
      have hbig : 10^((Finset.range (max s N)).sup (fun t => (D (a t)).length) + 1) ≤ sums a i :=
        (hL i (by omega)).trans (Nat.le_add_right _ _)
      have hlen_s : (Finset.range (max s N)).sup (fun t => (D (a t)).length) + 1 <
          (D (sums a i)).length := by
        have h10 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (sums a i)).mpr hbig
        simpa only [D, List.length_reverse] using h10
      have hpow_dvd : 10^(D (a l)).length ∣ 10^(D (sums a i)).length :=
        Nat.pow_dvd_pow 10 (by omega)
      refine ⟨l, by omega, ?_, ?_⟩
      · have hmod := congrArg (· % 10^(D (a l)).length) hval
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow_dvd _), Nat.add_zero,
          Nat.mod_mod, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Sum301.Transport.width (a l))] at hmod
        exact hmod.symm
      · cases j with
        | zero => omega
        | succ j' =>
          have hdig := congrArg (fun x => Sum301.Transport.digit x (D (a l)).length) hval
          rw [Sum301.Transport.low (by omega : (D (a l)).length < (D (sums a i)).length),
            show Sum301.Transport.digit (a l + 10^(D (a l)).length * V (digitStr a (j' + 1)))
              (D (a l)).length = Sum301.Transport.digit (V (digitStr a (j' + 1))) 0 by
              simpa using Sum301.Transport.chop (Sum301.Transport.width (a l)) 0] at hdig
          have hlast_mod : Sum301.Transport.digit (V (digitStr a (j' + 1))) 0 = a j' % 10 := by
            rw [last]
            have hlen2 : 1 ≤ (D (a j')).length := by
              obtain ⟨b, u, hb, _⟩ := starts (ha.1 j')
              rw [hb]; simp
            have hp2 : 10 ∣ 10^(D (a j')).length := by
              simpa using Nat.pow_dvd_pow 10 hlen2
            simp only [Sum301.Transport.digit, pow_zero, Nat.div_one]
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _),
              Nat.add_zero, Nat.mod_mod]
          rw [hlast_mod] at hdig
          exact hdig.symm ▸ hR j' (by omega)

/-- For any eventual units alphabet `R` on A301743, any late term `a i` whose
units digit lies outside the seed's nonzero-mod-10 obstruction class propagates
a constraint directly to `a i + a (i + 1)`. In particular, if `a i % 10 ∈ {0, d}`
eventually (`d ≠ 0, d ≠ 5`), then whenever `a i % 10 = d` and `a (i + 1) % 10 = d`
for late `i`, the sum `a i + a (i + 1)` must end in one of finitely many early
terms `a l` (`l < max 12 N`) with `a l % 10 = (2 * d) % 10` and the digit immediately
above `a l` lying in `{0, d}`. -/
theorem zero_d_adjacent_hits_seed {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {d N : ℕ} (hd0 : d ≠ 0) (hd5 : d ≠ 5) (hd10 : d < 10)
    (hevent : ∀ i ≥ N, a i % 10 = 0 ∨ a i % 10 = d) :
    ∃ I, ∀ i ≥ I, a i % 10 = d → a (i + 1) % 10 = d →
      ∃ l < max 12 N,
        a l = (a i + a (i + 1)) % 10^((D (a l)).length) ∧
        a l % 10 = (2 * d) % 10 ∧
        (Sum301.Transport.digit (a i + a (i + 1)) (D (a l)).length = 0 ∨
         Sum301.Transport.digit (a i + a (i + 1)) (D (a l)).length = d) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  obtain ⟨I, hI⟩ := sum_suffix_in_alphabet_or_seed cut hv (R := fun x => x = 0 ∨ x = d) hevent
  refine ⟨max I N, ?_⟩
  intro i hi h1 h2
  have hmod : (a i + a (i + 1)) % 10 = (2 * d) % 10 := by omega
  have hnot : ¬ ((a i + a (i + 1)) % 10 = 0 ∨ (a i + a (i + 1)) % 10 = d) := by omega
  obtain ⟨l, hl, heq, hdig⟩ := (hI i (by omega)).resolve_left hnot
  refine ⟨l, hl, heq, ?_, hdig⟩
  have hlen : 1 ≤ (D (a l)).length := by
    obtain ⟨b, u, hb, _⟩ := starts (hv.1 l)
    rw [hb]; simp
  rw [heq, Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 10 hlen), hmod]

/-- If `a` is eventually divisible by `5`, every sufficiently late term ending
in `5` has `5 ∣ (a i / 10)` (once past the early terms), and every late pair
with one term ending in `0` and the other in `5` either hits a finite early
term ending in `5` or forces `5 ∣ (a i / 10 + a (i + 1) / 10)`. -/
theorem div5_pair_constraint {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (h5 : ∀ i ≥ N, 5 ∣ a i) :
    ∃ K, ∀ i ≥ K,
      (a i % 10 = 5 → 5 ∣ (a i / 10)) ∧
      (((a i % 10 = 0 ∧ a (i + 1) % 10 = 5) ∨ (a i % 10 = 5 ∧ a (i + 1) % 10 = 0)) →
        5 ∣ (a i / 10 + a (i + 1) / 10) ∨
        ∃ l < K, a l = (a i + a (i + 1)) % 10^((D (a l)).length) ∧ a l % 10 = 5) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  let S := max 12 N
  let B := (Finset.range S).sup a
  obtain ⟨J, hJ⟩ := late_large hv.2.1 (10 * (B + 1))
  let K := max S J
  let H := (Finset.range K).sup (fun t => (D (a t)).length)
  obtain ⟨A, hA⟩ := ahead hv
  obtain ⟨L, hL⟩ := late_large hv.2.1 (10^(H + 2))
  refine ⟨max K (max A L), ?_⟩
  intro i hi
  constructor
  · intro hmod5
    have hbig : B < a i / 10 := by have := hJ i (by omega); omega
    obtain ⟨l, _, hl⟩ := cut_quotient cut (i := i) (t := 0) (y := a i)
      (by omega) (by simp) (by omega) (by omega)
    have hlate : S ≤ l := by
      by_contra! hlt
      have hle : a l ≤ B := Finset.le_sup (Finset.mem_range.mpr hlt)
      omega
    rw [← hl]
    exact h5 l (by omega)
  · intro hpair
    have hsum5 : (a i + a (i + 1)) % 10 = 5 := by omega
    have h1 := hA i (by omega)
    obtain ⟨j, hj, w, d, v, hd, hsum, hterm⟩ := locate hv h1
    by_cases hw : w = []
    · subst hw
      rw [List.append_nil] at hsum
      cases j with
      | zero => omega
      | succ j' =>
        have hval := congrArg V hsum
        rw [last, last] at hval
        have hj'mod : a j' % 10 = 5 := by
          have hmod := congrArg (· % 10) hval
          have hlen1 : 1 ≤ (D (sums a i)).length := by
            obtain ⟨b, u, hb, _⟩ := starts (show 0 < sums a i from add_pos (hv.1 i) (hv.1 (i + 1)))
            rw [hb]; simp
          have hlen2 : 1 ≤ (D (a j')).length := by
            obtain ⟨b, u, hb, _⟩ := starts (hv.1 j')
            rw [hb]; simp
          have hp1 : 10 ∣ 10^(D (sums a i)).length := by simpa using Nat.pow_dvd_pow 10 hlen1
          have hp2 : 10 ∣ 10^(D (a j')).length := by simpa using Nat.pow_dvd_pow 10 hlen2
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
          rw [Nat.add_mod (a j'), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
          simpa [sums, hsum5] using hmod.symm
        have hbig : B < a j' / 10 := by have := hJ j' (by omega); omega
        obtain ⟨l, _, hl⟩ := cut_quotient cut (i := j') (t := 0) (y := a j')
          (by omega) (by simp) (by omega) (by omega)
        have hlate : S ≤ l := by
          by_contra! hlt
          have hle : a l ≤ B := Finset.le_sup (Finset.mem_range.mpr hlt)
          omega
        have hd5 : 5 ∣ (a j' / 10) := hl ▸ h5 l (by omega)
        have hmod100 : (a i + a (i + 1)) % 100 = a j' % 100 := by
          have hmod := congrArg (· % 100) hval
          have hlen1 : 2 ≤ (D (sums a i)).length := by
            have hbig' : 10^2 ≤ sums a i := by
              have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ H + 2)
              have := hL i (by omega)
              unfold sums; omega
            simp only [D, List.length_reverse]
            exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hbig').le
          have hlen2 : 2 ≤ (D (a j')).length := by
            have hbig' : 100 ≤ a j' := by
              have h100 : 100 ≤ 10 * (B + 1) := by
                have h10 : 10 ≤ B := by
                  have h12 : a 1 = 109 := (actual_queue ha).1.1 1 (by decide)
                  exact (by decide : 10 ≤ 109).trans
                    (h12 ▸ Finset.le_sup (Finset.mem_range.mpr (by unfold S; omega)))
                omega
              exact h100.trans (hJ j' (by omega))
            simp only [D, List.length_reverse]
            exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hbig').le
          have hp1 : 100 ∣ 10^(D (sums a i)).length := by simpa using Nat.pow_dvd_pow 10 hlen1
          have hp2 : 100 ∣ 10^(D (a j')).length := by simpa using Nat.pow_dvd_pow 10 hlen2
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
          rw [Nat.add_mod (a j'), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
          simpa [sums] using hmod
        left
        have hdiv : (a i + a (i + 1)) / 10 = a i / 10 + a (i + 1) / 10 := by omega
        have hmod10 : ((a i + a (i + 1)) / 10) % 10 = (a j' / 10) % 10 := by omega
        have h5div : 5 ∣ (a i + a (i + 1)) / 10 := by
          apply Nat.dvd_of_mod_eq_zero
          rw [← Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10), hmod10,
            Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
          exact Nat.mod_eq_zero_of_dvd hd5
        rwa [hdiv] at h5div
    · have hpos_w : 0 < V w := (prefix_value (hv.1 j) hw hterm).1
      have hD_w : D (V w) = w := digits_of_prefix_val (hv.1 j) hw hterm
      rw [← hD_w] at hterm
      obtain ⟨l, _, hl⟩ := cut j (by omega) (V w) d v hpos_w hd hterm
      have hval := congrArg V hsum
      rw [last, concat, ← hD_w, eval_digits, ← hl] at hval
      have hl5 : a l % 10 = 5 := by
        have hmod := congrArg (· % 10) hval
        have hlen1 : 1 ≤ (D (sums a i)).length := by
          obtain ⟨b, u, hb, _⟩ := starts (show 0 < sums a i from add_pos (hv.1 i) (hv.1 (i + 1)))
          rw [hb]; simp
        have hlen2 : 1 ≤ (D (a l)).length := by
          obtain ⟨b, u, hb, _⟩ := starts (hv.1 l)
          rw [hb]; simp
        have hp1 : 10 ∣ 10^(D (sums a i)).length := by simpa using Nat.pow_dvd_pow 10 hlen1
        have hp2 : 10 ∣ 10^(D (a l)).length := by simpa using Nat.pow_dvd_pow 10 hlen2
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
        rw [Nat.add_mod (a l), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
        simpa [sums, hsum5] using hmod.symm
      by_cases hlate : K ≤ l
      · have hbig : B < a l / 10 := by have := hJ l (by omega); omega
        obtain ⟨q, _, hq⟩ := cut_quotient cut (i := l) (t := 0) (y := a l)
          (by omega) (by simp) (by omega) (by omega)
        have hqlate : S ≤ q := by
          by_contra! hlt
          have hle : a q ≤ B := Finset.le_sup (Finset.mem_range.mpr hlt)
          omega
        have hd5 : 5 ∣ (a l / 10) := hq ▸ h5 q (by omega)
        have hmod100 : (a i + a (i + 1)) % 100 = a l % 100 := by
          have hmod := congrArg (· % 100) hval
          have hlen1 : 2 ≤ (D (sums a i)).length := by
            have hbig' : 10^2 ≤ sums a i := by
              have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ H + 2)
              have := hL i (by omega)
              unfold sums; omega
            simp only [D, List.length_reverse]
            exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hbig').le
          have hlen2 : 2 ≤ (D (a l)).length := by
            have hbig' : 100 ≤ a l := by
              have h12 : a 1 = 109 := (actual_queue ha).1.1 1 (by decide)
              have h10 : 10 ≤ B := (by decide : 10 ≤ 109).trans
                (h12 ▸ Finset.le_sup (Finset.mem_range.mpr (by unfold S; omega)))
              have := hJ l (by omega); omega
            simp only [D, List.length_reverse]
            exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hbig').le
          have hp1 : 100 ∣ 10^(D (sums a i)).length := by simpa using Nat.pow_dvd_pow 10 hlen1
          have hp2 : 100 ∣ 10^(D (a l)).length := by simpa using Nat.pow_dvd_pow 10 hlen2
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
          rw [Nat.add_mod (a l), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
          simpa [sums] using hmod
        left
        have hdiv : (a i + a (i + 1)) / 10 = a i / 10 + a (i + 1) / 10 := by omega
        have hmod10 : ((a i + a (i + 1)) / 10) % 10 = (a l / 10) % 10 := by omega
        have h5div : 5 ∣ (a i + a (i + 1)) / 10 := by
          apply Nat.dvd_of_mod_eq_zero
          rw [← Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10), hmod10,
            Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
          exact Nat.mod_eq_zero_of_dvd hd5
        rwa [hdiv] at h5div
      · right
        have hle_sup : (D (a l)).length ≤ H :=
          Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr (by omega))
        have hbig : 10^(H + 2) ≤ sums a i := (hL i (by omega)).trans (Nat.le_add_right _ _)
        have hlen_s : H + 2 < (D (sums a i)).length := by
          simp only [D, List.length_reverse]
          exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hbig
        have hpow_dvd : 10^(D (a l)).length ∣ 10^(D (sums a i)).length :=
          Nat.pow_dvd_pow 10 (by omega)
        have hmod := congrArg (· % 10^(D (a l)).length) hval
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow_dvd _), Nat.add_zero,
          Nat.mod_mod, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Sum301.Transport.width (a l))] at hmod
        exact ⟨l, by omega, hmod.symm, hl5⟩

/-- Under `Valid a` and `Vanishes a` alone, the unmatched pending suffix of
`digitStr (sums a) (i + 1)` past `digitStr a j` is strictly unbounded in length. -/
theorem pending_length_unbounded_of_vanishes {a : ℕ → ℕ} (ha : Valid a)
    (van : Vanishes a) (N C : ℕ) :
    ∃ i ≥ N, ∃ j ≥ i + 1, ∃ w,
      digitStr (sums a) (i + 1) = digitStr a j ++ w ∧ C < w.length := by
  obtain ⟨i, hi, j, hj, w, _, _, _, hw, dv, hsum, hterm⟩ := deep_cuts ha van N (C + 1)
  have hp := prefix_value (ha.1 j) hw hterm
  have hle := Nat.le_of_dvd hp.1 dv
  have hlt : 10^(C + 1) < 10^w.length := hle.trans_lt hp.2
  have hCw : C + 1 < w.length := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
  exact ⟨i, hi, j, hj, w, hsum, by omega⟩

/-- Under `IsLexEarliest a` and `Vanishes a`, every sufficiently late queue
remainder `r` is itself divisible by `10^k` (and thus has length `> k`). -/
theorem queue_vanishes_of_vanishes {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (van : Vanishes a) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ r, Lag a (n + 1) r → 10^k ∣ r ∧ k < (D r).length := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨Nk, hNk⟩ := van k
  refine ⟨max 11 (Nk + 1), ?_⟩
  intro n hn r lag
  have hlag : digitStr (sums a) n = digitStr a (n + 1) ++ D r := lag
  have hsum_eq : n = (n - 1) + 1 := by omega
  have hd_sum : 10^k ∣ V (digitStr (sums a) n) := by
    rw [hsum_eq]
    exact last_dvd (a := sums a) (n := n - 1) (add_pos (hv.1 _) (hv.1 _))
      (dvd_add (hNk (n - 1) (by omega)) (by rw [← hsum_eq]; exact hNk n (by omega)))
  have hd_term : 10^k ∣ V (digitStr a (n + 1)) :=
    last_dvd (hv.1 n) (hNk n (by omega))
  have hval := congrArg V hlag
  rw [concat, eval_digits] at hval
  have hdiv : 10^k ∣ r := by
    rw [hval] at hd_sum
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd_term _)).mpr hd_sum
  obtain ⟨q, lag', hq_gt, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hreq : r = q :=
    Nat.digits_inj_iff.mp (List.reverse_injective (List.append_cancel_left (lag.symm.trans lag')))
  have hr_pos : 0 < r := by omega
  have hle : 10^k ≤ r := Nat.le_of_dvd hr_pos hdiv
  have hlen : k < (D r).length := by
    simp only [D, List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) r).mpr hle
  exact ⟨hdiv, hlen⟩

end Sum301.QueueCarry
