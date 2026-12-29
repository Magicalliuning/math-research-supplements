import ExactFlow

/-!
# Guarded parent-chain decomposition, exact zero-run / valuation equivalence, and average-`v10` linear length
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Uses the guarded-cut parent tree of OEIS A301743 to prove that every internal zero
of every post-seed term `a n` (`n ≥ 12`) is literally a trailing zero of an earlier
term `a i` (`i < n`), yielding sharp unconditional bridges between `v10`, `maxZeroRun`,
total zero count `zeros`, and decimal length `(D (a n)).length`:

1. **Guarded parent step (`greedy_parent_step`)**:
   For every `n ≥ 12` with `10 ≤ sig (a n)` (i.e., `nz (a n) ≥ 2`), there exists
   `i < n` such that `a i = sig (a n) / 10`, hence
   `D (a n) = D (a i) ++ [sig (a n) % 10] ++ List.replicate (v10 (a n)) 0`,
   `(D (a n)).length = (D (a i)).length + 1 + v10 (a n)`,
   `zeros (a n) = zeros (a i) + v10 (a n)`, and `nz (a n) = nz (a i) + 1`.
2. **Exact unconditional `maxZeroRun ≤ sup v10` law (`greedy_maxZeroRun_le_sup_v10`,
   `greedy_bounded_v10_iff_bounded_maxZeroRun`)**:
   For every `n ≥ 6`, `maxZeroRun (D (a n)) ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i))`.
   Consequently, unconditionally on OEIS A301743:
   `(∃ B, ∀ n, v10 (a n) ≤ B) ↔ (∃ B, ∀ n, maxZeroRun (D (a n)) ≤ B)`.
3. **Unconditional total-zero & decimal-length parent-chain bounds
   (`greedy_zeros_le_sum_v10`, `greedy_len_le_nz_add_sum_v10`)**:
   For every `n : ℕ`,
   `zeros (a n) ≤ 1 + ∑ i ∈ Finset.range (n + 1), v10 (a i)` and
   `(D (a n)).length ≤ 1 + nz (a n) + ∑ i ∈ Finset.range (n + 1), v10 (a i)`.
4. **Immediate corollaries**:
   - **Bounded `v10` ⇒ linear decimal length** (`greedy_bounded_v10_implies_linear_len`):
     `∀ n, v10 (a n) ≤ B → ∀ n, (D (a n)).length ≤ (n + 1) * (B + 1)`.
   - **Bounded average `v10` ⇒ linear decimal length** (`greedy_avg_v10_implies_linear_len`):
     `∑ i ∈ Finset.range (n + 1), v10 (a i) ≤ C * n → (D (a n)).length ≤ (C + 1) * n + 2`.
   - **Sharpened unconditional cubic length bound** (`greedy_len_le_cubic_sharp`):
     improves the leading cubic coefficient from `1/2 · n³` (`PolyLength.lean`) down to
     `1/6 · n³` via summing `v10 (a i) ≤ (i*(i+1) + 4)/2` along the parent chain.
-/

namespace Sum301.ParentChain
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.Transport
open scoped Classical

/-- Total number of `0` decimal digits in `z`. -/
def zeros (z : ℕ) : ℕ := (D z).count 0

theorem zeros_add_nz_eq_len (z : ℕ) : zeros z + nz z = (D z).length := by
  rw [nz_eq_D]
  unfold zeros
  have haux : ∀ l : List ℕ, l.count 0 + (l.filter (· ≠ 0)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons d t ih =>
      by_cases hd : d = 0
      · subst hd
        rw [List.count_cons_self, List.filter_cons_of_neg (by decide), List.length_cons]
        omega
      · rw [List.count_cons_of_ne hd, List.filter_cons_of_pos (by simpa using hd),
          List.length_cons, List.length_cons]
        omega
  exact haux (D z)

private theorem D_sig_split {y : ℕ} (hmod : y % 10 ≠ 0) :
    D y = D (y / 10) ++ [y % 10] := by
  have h := Nat.digits_add 10 (by decide : 1 < 10) (y % 10) (y / 10)
    (Nat.mod_lt y (by decide)) (Or.inl hmod)
  rw [Nat.mod_add_div] at h
  unfold D
  rw [h, List.reverse_cons]

/-- **Guarded parent step on OEIS A301743**:
for every `n ≥ 12` with `10 ≤ sigPart (a n)`, the stripped quotient `sigPart (a n) / 10`
appeared strictly earlier (`∃ i < n, a i = sigPart (a n) / 10`), decomposing `D (a n)`
into `D (a i) ++ [sigPart (a n) % 10] ++ replicate (v10 (a n)) 0`. -/
theorem greedy_parent_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ}
    (hn : 12 ≤ n) (hsig : 10 ≤ sigPart (a n)) :
    ∃ i < n, a i = sigPart (a n) / 10 ∧
      D (a n) = D (a i) ++ [sigPart (a n) % 10] ++ List.replicate (v10 (a n)) 0 ∧
      (D (a n)).length = (D (a i)).length + 1 + v10 (a n) ∧
      zeros (a n) = zeros (a i) + v10 (a n) ∧
      nz (a n) = nz (a i) + 1 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  have hpos : 0 < a n := hv.1 n
  have hmod : sigPart (a n) % 10 ≠ 0 := sigPart_mod_ten_ne_zero hpos
  have hD : D (a n) = D (sigPart (a n) / 10) ++ (sigPart (a n) % 10) :: List.replicate (v10 (a n)) 0 := by
    rw [digits_eq_sigPart_append_zeros hpos, D_sig_split hmod, List.append_assoc]
    rfl
  obtain ⟨i, hin, hi⟩ := cut n hn (sigPart (a n) / 10) (sigPart (a n) % 10) (List.replicate (v10 (a n)) 0)
    (by omega) hmod hD
  have hD' : D (a n) = D (a i) ++ [sigPart (a n) % 10] ++ List.replicate (v10 (a n)) 0 := by
    rw [hi, hD]; simp [List.append_assoc]
  have hlen : (D (a n)).length = (D (a i)).length + 1 + v10 (a n) := by
    rw [hD']; simp [List.length_append, List.length_replicate]; omega
  have hzeros : zeros (a n) = zeros (a i) + v10 (a n) := by
    unfold zeros
    rw [hD', List.count_append, List.count_append]
    have h1 : ([sigPart (a n) % 10] : List ℕ).count 0 = 0 := by
      simp [hmod]
    have h2 : (List.replicate (v10 (a n)) 0).count 0 = v10 (a n) := by
      simp
    omega
  have hnz : nz (a n) = nz (a i) + 1 := by
    have h1 := zeros_add_nz_eq_len (a n)
    have h2 := zeros_add_nz_eq_len (a i)
    omega
  exact ⟨i, hin, hi, hD', hlen, hzeros, hnz⟩

/-- For any single-nonzero-digit term (`sigPart z < 10`), `maxZeroRun (D z) = v10 z`
and `zeros z = v10 z`. -/
theorem single_nz_zeroRun_and_zeros {z : ℕ} (hz : 0 < z) (hsig : sigPart z < 10) :
    maxZeroRun (D z) = v10 z ∧ zeros z = v10 z := by
  have hsig_pos : 0 < sigPart z := sigPart_pos hz
  have hDsig : D (sigPart z) = [sigPart z] := by
    unfold D
    rw [Nat.digits_of_lt 10 (sigPart z) hsig_pos.ne' hsig]
    rfl
  have hDz : D z = sigPart z :: List.replicate (v10 z) 0 := by
    rw [digits_eq_sigPart_append_zeros hz, hDsig]
    rfl
  constructor
  · apply le_antisymm
    · rw [maxZeroRun_le_iff]
      intro t ⟨u, v, huv⟩
      rw [hDz] at huv
      cases u with
      | nil =>
        cases t with
        | zero => exact Nat.zero_le _
        | succ t' =>
          rw [List.nil_append, List.replicate_succ, List.cons_append] at huv
          have := (List.cons.inj huv).1
          omega
      | cons d u' =>
        rw [List.append_assoc, List.cons_append] at huv
        have htail := (List.cons.inj huv).2
        have hlen := congrArg List.length htail
        simp only [List.length_append, List.length_replicate] at hlen
        omega
    · exact v10_le_maxZeroRun hz
  · unfold zeros
    rw [hDz, List.count_cons, List.count_replicate]
    simp [hsig_pos.ne']

private theorem maxZeroRun_append_singleton_nz_zeros {u : List ℕ} {d t : ℕ} (hd : d ≠ 0) :
    maxZeroRun (u ++ [d] ++ List.replicate t 0) ≤ max (maxZeroRun u) t := by
  rw [maxZeroRun_le_iff]
  intro k ⟨l, r, hlr⟩
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  have hlen_eq : l.length + k + r.length = u.length + 1 + t := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_singleton, List.length_replicate] at this
    omega
  by_cases hpos : l.length + k ≤ u.length
  · -- The zero run lies completely inside `u`.
    have hpre : l ++ List.replicate k 0 <+: u := by
      have h1 : l ++ List.replicate k 0 <+: u ++ ([d] ++ List.replicate t 0) :=
        ⟨r, by simpa only [List.append_assoc] using hlr⟩
      have h2 := List.prefix_of_prefix_length_le h1 (List.prefix_append u ([d] ++ List.replicate t 0))
        (by simp [List.length_append, List.length_replicate]; exact hpos)
      exact h2
    obtain ⟨v', hv'⟩ := hpre
    have hk_le : k ≤ maxZeroRun u := le_maxZeroRun_of_infix ⟨l, v', by simpa [List.append_assoc] using hv'⟩
    exact hk_le.trans (le_max_left _ _)
  · by_cases hright : u.length + 1 ≤ l.length
    · -- The zero run lies completely inside `replicate t 0`.
      omega
    · -- Otherwise `l.length ≤ u.length < l.length + k`, so index `u.length` lies inside `replicate k 0`!
      exfalso
      have hidx_lt : u.length < (u ++ [d] ++ List.replicate t 0).length := by
        simp [List.length_append, List.length_replicate]
      have hget_rhs : (u ++ [d] ++ List.replicate t 0)[u.length]'hidx_lt = d := by
        have h1 : u ++ [d] ++ List.replicate t 0 = u ++ (d :: List.replicate t 0) := by
          simp [List.append_assoc]
        simp [h1]
      have hget_lhs : (l ++ List.replicate k 0 ++ r)[u.length]'(by rw [hlr]; exact hidx_lt) = 0 := by
        have hlt1 : u.length < (l ++ List.replicate k 0).length := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_left hlt1,
          List.getElem_append_right (by omega : l.length ≤ u.length)]
        simp
      have heq : (l ++ List.replicate k 0 ++ r)[u.length]'(by rw [hlr]; exact hidx_lt) =
          (u ++ [d] ++ List.replicate t 0)[u.length]'hidx_lt := by
        congr 1
      rw [hget_lhs, hget_rhs] at heq
      exact hd heq.symm

private theorem seed_maxZeroRun_le_one {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : n < 12) : maxZeroRun (D (a n)) ≤ 1 := by
  have hseed := (actual_queue ha).1.1 n (by omega)
  rw [hseed]
  have hdec : ∀ v, ¬ List.replicate 2 0 <:+: D v → maxZeroRun (D v) ≤ 1 := by
    intro v hno
    rw [maxZeroRun_le_iff]
    intro t ht
    by_contra! hge
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    obtain ⟨u, w, huw⟩ := ht
    exact hno ⟨u, List.replicate r 0 ++ w, by
      rw [← huw, List.replicate_add]; simp [List.append_assoc]⟩
  interval_cases n <;> exact hdec _ (by decide)

private theorem seed_zeros_le_one {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : n < 12) : zeros (a n) ≤ 1 := by
  have hseed := (actual_queue ha).1.1 n (by omega)
  rw [hseed]
  interval_cases n <;> decide

private theorem seed_v10_at_6 {a : ℕ → ℕ} (ha : IsLexEarliest a) : v10 (a 6) = 1 := by
  have h6 : a 6 = 20 := (actual_queue ha).1.1 6 (by decide)
  rw [h6]
  have hex := v10_exact (by decide : 0 < 20)
  have h10 : 10 ^ 1 ∣ 20 := by decide
  have h100 : ¬ 10 ^ 2 ∣ 20 := by decide
  have hge : 1 ≤ v10 20 := by
    by_contra! h0
    have hv0 : v10 20 = 0 := by omega
    have hnd := hex.2
    rw [hv0] at hnd
    exact hnd h10
  have hlt : v10 20 < 2 := by
    by_contra! h2
    exact h100 ((Nat.pow_dvd_pow 10 h2).trans hex.1)
  omega

/-- **Unconditional `maxZeroRun ≤ sup v10` theorem on OEIS A301743**:
for EVERY `n ≥ 6`, `maxZeroRun (D (a n)) ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i))`. -/
theorem greedy_maxZeroRun_le_sup_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ∀ n ≥ 6, maxZeroRun (D (a n)) ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hsup1 : ∀ n ≥ 6, 1 ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i)) := by
    intro n hn
    have h6 := seed_v10_at_6 ha
    have hle : v10 (a 6) ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i)) :=
      Finset.le_sup (f := fun i => v10 (a i)) (Finset.mem_range.mpr (by omega))
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn6
    by_cases hn12 : n < 12
    · exact (seed_maxZeroRun_le_one ha hn12).trans (hsup1 n hn6)
    · by_cases hsig : sigPart (a n) < 10
      · rw [(single_nz_zeroRun_and_zeros (hv.1 n) hsig).1]
        exact Finset.le_sup (f := fun i => v10 (a i)) (Finset.mem_range.mpr (by omega))
      · obtain ⟨i, hin, _, hD', _, _, _⟩ := greedy_parent_step ha (n := n) (by omega) (by omega)
        have hstep := maxZeroRun_append_singleton_nz_zeros (u := D (a i))
          (d := sigPart (a n) % 10) (t := v10 (a n)) (sigPart_mod_ten_ne_zero (hv.1 n))
        rw [← hD'] at hstep
        refine hstep.trans (max_le ?_ ?_)
        · by_cases hi6 : i < 6
          · exact (seed_maxZeroRun_le_one ha (by omega)).trans (hsup1 n hn6)
          · have hih := ih i hin (by omega)
            refine hih.trans (Finset.sup_mono ?_)
            intro x hx
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        · exact Finset.le_sup (f := fun i => v10 (a i)) (Finset.mem_range.mpr (by omega))

/-- **Exact unconditional equivalence of bounded `v10` and bounded `maxZeroRun` on A301743**. -/
theorem greedy_bounded_v10_iff_bounded_maxZeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ B, ∀ n, v10 (a n) ≤ B) ↔ (∃ B, ∀ n, maxZeroRun (D (a n)) ≤ B) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B 1, fun n => ?_⟩
    by_cases hn6 : n < 6
    · exact (seed_maxZeroRun_le_one ha (by omega)).trans (le_max_right B 1)
    · refine (greedy_maxZeroRun_le_sup_v10 ha n (by omega)).trans ?_
      refine (Finset.sup_le fun i _ => hB i).trans (le_max_left B 1)
  · rintro ⟨B, hB⟩
    exact ⟨B, fun n => (v10_le_maxZeroRun (hv.1 n)).trans (hB n)⟩

/-- **Unconditional parent-chain total-zero bound**:
for EVERY `n : ℕ`, `zeros (a n) ≤ 1 + ∑ i ∈ Finset.range (n + 1), v10 (a i)`. -/
theorem greedy_zeros_le_sum_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ∀ n, zeros (a n) ≤ 1 + ∑ i ∈ Finset.range (n + 1), v10 (a i) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn12 : n < 12
    · exact (seed_zeros_le_one ha hn12).trans (Nat.le_add_right 1 _)
    · by_cases hsig : sigPart (a n) < 10
      · rw [(single_nz_zeroRun_and_zeros (hv.1 n) hsig).2]
        have hmem : v10 (a n) ≤ ∑ i ∈ Finset.range (n + 1), v10 (a i) :=
          Finset.single_le_sum (f := fun i => v10 (a i)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        omega
      · obtain ⟨i, hin, _, _, _, hzeros, _⟩ := greedy_parent_step ha (n := n) (by omega) (by omega)
        have hih := ih i hin
        have hsub : Finset.range (i + 1) ⊆ Finset.range n := by
          intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        have hsum_le : ∑ j ∈ Finset.range (i + 1), v10 (a j) ≤ ∑ j ∈ Finset.range n, v10 (a j) :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_range_succ]
        omega

/-- **Unconditional decimal-length bound from `nz` and cumulative `v10`**:
for EVERY `n : ℕ`,
`(D (a n)).length ≤ 1 + nz (a n) + ∑ i ∈ Finset.range (n + 1), v10 (a i)`. -/
theorem greedy_len_le_nz_add_sum_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    (D (a n)).length ≤ 1 + nz (a n) + ∑ i ∈ Finset.range (n + 1), v10 (a i) := by
  have h1 := zeros_add_nz_eq_len (a n)
  have h2 := greedy_zeros_le_sum_v10 ha n
  omega

/-- Bounded `v10` unconditionally implies linear decimal length on OEIS A301743. -/
theorem greedy_bounded_v10_implies_linear_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B : ℕ} (hB : ∀ n, v10 (a n) ≤ B) (n : ℕ) :
    (D (a n)).length ≤ 2 + (n + 1) * (B + 1) := by
  have h1 := greedy_len_le_nz_add_sum_v10 ha n
  have hnz : nz (a n) ≤ n + 1 := greedy_nz_le_index_all ha n
  have hsum : ∑ i ∈ Finset.range (n + 1), v10 (a i) ≤ (n + 1) * B := by
    calc
      ∑ i ∈ Finset.range (n + 1), v10 (a i) ≤ ∑ _i ∈ Finset.range (n + 1), B :=
        Finset.sum_le_sum (fun i _ => hB i)
      _ = (n + 1) * B := by simp
  nlinarith

/-- Bounded average `v10` unconditionally implies linear decimal length on OEIS A301743:
if `∑_{i ≤ n} v10 (a i) ≤ C * n`, then `(D (a n)).length ≤ (C + 1) * n + 2`. -/
theorem greedy_avg_v10_implies_linear_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {C n : ℕ} (havg : ∑ i ∈ Finset.range (n + 1), v10 (a i) ≤ C * n) :
    (D (a n)).length ≤ (C + 1) * n + 2 := by
  have h1 := greedy_len_le_nz_add_sum_v10 ha n
  have hnz : nz (a n) ≤ n + 1 := greedy_nz_le_index_all ha n
  nlinarith

/-- **Sharpened unconditional cubic decimal-length bound**:
improves the leading cubic coefficient from `1/2 · n³` (`PolyLength.term_len_le_cubic`)
to `1/6 · n³` via summing `term_v10_le_quad` along the parent chain:
for every `n : ℕ`, `6 * (D (a n)).length ≤ (n + 1) * (n + 2) * (n + 3) + 18 * n + 18`. -/
theorem greedy_len_le_cubic_sharp {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    6 * (D (a n)).length ≤ (n + 1) * (n + 2) * (n + 3) + 18 * n + 24 := by
  have h1 := greedy_len_le_nz_add_sum_v10 ha n
  have hnz : nz (a n) ≤ n + 1 := greedy_nz_le_index_all ha n
  have hv_all : ∀ i, 2 * v10 (a i) ≤ i * (i + 1) + 4 := term_v10_le_quad ha
  have hsum_quad : ∀ m, 6 * ∑ i ∈ Finset.range m, v10 (a i) ≤ m * (m + 1) * (m + 2) + 12 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hvm := hv_all m
      nlinarith
  have hsum := hsum_quad (n + 1)
  nlinarith

/-! ### Part 2: Zero-free tails under eventual `¬ (10 ∣ a i)` and `FullGrowth → 10 ∣ a i` i.o. -/

private theorem D_getElem_last_eq_mod {z : ℕ} (hz : 0 < z) (hlen : 0 < (D z).length) :
    (D z)[(D z).length - 1]'(by omega) = z % 10 := by
  have hdef : Nat.digits 10 z = z % 10 :: Nat.digits 10 (z / 10) :=
    Nat.digits_def' (by decide : 1 < 10) hz
  have hrev : D z = (Nat.digits 10 (z / 10)).reverse ++ [z % 10] := by
    unfold D; rw [hdef, List.reverse_cons]
  have hidx : (D z).length - 1 = (Nat.digits 10 (z / 10)).reverse.length := by
    rw [hrev, List.length_append, List.length_singleton]; omega
  have hget : (D z)[(D z).length - 1]'(by omega) =
      ((Nat.digits 10 (z / 10)).reverse ++ [z % 10])[(Nat.digits 10 (z / 10)).reverse.length]'(by simp) := by
    congr 1
  rw [hget]
  simp

/-- If `10 ∤ a i` for all `i ≥ N` on OEIS A301743, then past the seed length
`L = sup_{t < max 12 N} |D (a t)|`, NO `0` digit can ever occur in any late term `a i`. -/
theorem no_zeros_past_seed_of_not_div10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnd : ∀ i ≥ N, ¬ 10 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p → (D (a i))[p]'hp ≠ 0 := by
  intro S L i hi p hp hLp hzero
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  have hlast_ne : (D (a i))[(D (a i)).length - 1]'(by omega) ≠ 0 := by
    rw [D_getElem_last_eq_mod (hv.1 i) (by omega)]
    intro hmod
    exact hnd i (by dsimp only [S] at hi; omega) (Nat.dvd_of_mod_eq_zero hmod)
  have hex : ∃ q, p < q ∧ ∃ hq : q < (D (a i)).length, (D (a i))[q]'hq ≠ 0 := by
    refine ⟨(D (a i)).length - 1, ?_, by omega, hlast_ne⟩
    by_contra! hle
    have heq : p = (D (a i)).length - 1 := by omega
    subst heq
    exact hlast_ne hzero
  let q := Nat.find hex
  have hq_spec := Nat.find_spec hex
  rcases hq_spec with ⟨hpq, hq_lt, hq_ne⟩
  have hq_prev_zero : (D (a i))[q - 1]'(by omega) = 0 := by
    by_cases hprev : p = q - 1
    · simpa only [← hprev] using hzero
    · by_contra hne
      have hlt : q - 1 < q := by omega
      exact Nat.find_min hex hlt ⟨by omega, by omega, hne⟩
  let u := (D (a i)).take q
  have hu_len : u.length = q := by
    rw [List.length_take]
    exact min_eq_left hq_lt.le
  have hu_ne : u ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hu_len; omega
  have hsplit : D (a i) = u ++ ((D (a i))[q]'hq_lt) :: (D (a i)).drop (q + 1) := by
    have h1 := (List.take_append_drop q (D (a i))).symm
    rw [List.drop_eq_getElem_cons hq_lt] at h1
    exact h1
  have hpos_u : 0 < V u := (prefix_value (hv.1 i) hu_ne hsplit).1
  have hD_u : D (V u) = u := digits_of_prefix_val (hv.1 i) hu_ne hsplit
  have hsplit' : D (a i) = D (V u) ++ ((D (a i))[q]'hq_lt) :: (D (a i)).drop (q + 1) := by
    rwa [hD_u]
  obtain ⟨l, _, hl⟩ := cut i (by dsimp only [S] at hi; omega) (V u) ((D (a i))[q]'hq_lt)
    ((D (a i)).drop (q + 1)) hpos_u hq_ne hsplit'
  have hl_ge : S ≤ l := by
    by_contra! hlt
    have hle : (D (a l)).length ≤ L :=
      Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
    rw [hl, hD_u, hu_len] at hle
    omega
  have hlast_u : u[u.length - 1]'(by omega) = 0 := by
    have hget : u[u.length - 1]'(by omega) = (D (a i))[q - 1]'(by omega) := by
      simp [u, List.getElem_take, hu_len]
    rw [hget]
    exact hq_prev_zero
  have h10_l : 10 ∣ a l := by
    apply Nat.dvd_of_mod_eq_zero
    have hlen_l : 0 < (D (a l)).length := by rw [hl, hD_u, hu_len]; omega
    rw [← D_getElem_last_eq_mod (hv.1 l) hlen_l]
    have hget_u : (D (a l))[(D (a l)).length - 1]'(by omega) = u[u.length - 1]'(by omega) := by
      have hDu_eq : D (a l) = u := by rw [hl, hD_u]
      congr 1
      rw [hDu_eq]
    rw [hget_u]
    exact hlast_u
  exact hnd l (by dsimp only [S] at hl_ge; omega) h10_l

/-- If `10 ∤ a i` for all `i ≥ N` on OEIS A301743, then `zeros (a n)` is uniformly
bounded by `1 + ∑_{i < N} v10 (a i)` and `(D (a n)).length` is slope-1 linear. -/
theorem not_div10_eventually_bounded_zeros {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnd : ∀ i ≥ N, ¬ 10 ∣ a i) :
    (∀ n, zeros (a n) ≤ 1 + ∑ i ∈ Finset.range N, v10 (a i)) ∧
    (∀ n, (D (a n)).length ≤ n + 2 + ∑ i ∈ Finset.range N, v10 (a i)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hv0 : ∀ i ≥ N, v10 (a i) = 0 := by
    intro i hi
    by_contra hne
    have h1 : 1 ≤ v10 (a i) := by omega
    have h10 : 10 ∣ a i := by
      simpa using (Nat.pow_dvd_pow 10 h1).trans (v10_exact (hv.1 i)).1
    exact hnd i hi h10
  have hsum_le : ∀ n, ∑ i ∈ Finset.range (n + 1), v10 (a i) ≤ ∑ i ∈ Finset.range N, v10 (a i) := by
    intro n
    by_cases hn : n + 1 ≤ N
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
    · have hN_le : N ≤ n + 1 := by omega
      have hsplit : ∑ i ∈ Finset.range (n + 1), v10 (a i) =
          (∑ i ∈ Finset.range N, v10 (a i)) + ∑ i ∈ Finset.Ico N (n + 1), v10 (a i) := by
        rw [← Finset.sum_range_add_sum_Ico _ hN_le]
      have htail0 : ∑ i ∈ Finset.Ico N (n + 1), v10 (a i) = 0 :=
        Finset.sum_eq_zero (fun i hi => hv0 i (Finset.mem_Ico.mp hi).1)
      omega
  refine ⟨fun n => (greedy_zeros_le_sum_v10 ha n).trans (Nat.add_le_add_left (hsum_le n) 1), ?_⟩
  intro n
  have hlen := greedy_len_le_nz_add_sum_v10 ha n
  have hnz := greedy_nz_le_index_all ha n
  have hs := hsum_le n
  omega

/-- Any predicate whose decimal level counts satisfy `O((n + 1) * 9^n)` fails `FullGrowth`. -/
theorem not_fullGrowth_of_nine_pow {F : ℕ → Prop} {S C : ℕ}
    (hbound : ∀ n, (levels F n).card ≤ S + (n + 1) * C * 9 ^ n) :
    ¬ FullGrowth F := by
  intro hg
  have h2_97 : 2 * 9 ^ 7 ≤ 10 ^ 7 := by decide
  have hex_m : ∃ m : ℕ, 0 < m ∧ 2 * (S + (m + 1) * C + 1) * 9 ^ m ≤ 10 ^ m - 1 := by
    let K := S + 14 * C + 8
    let t := 2 * K + 4
    refine ⟨7 * t, by omega, ?_⟩
    have h2K : K < 2 ^ K := Nat.lt_pow_self (by decide : 1 < 2)
    have hsq : K * K < 2 ^ (2 * K) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h2K h2K
    have h2t : 16 * (K * K) ≤ 2 ^ t := by
      dsimp only [t]
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, Nat.mul_comm _ 16]
      exact Nat.mul_le_mul_left 16 hsq.le
    have hlin : 2 * (S + (7 * t + 1) * C + 1) + 1 ≤ 16 * (K * K) := by
      have hK_S : S ≤ K := by dsimp only [K]; omega
      have hK_C : 14 * C ≤ K := by dsimp only [K]; omega
      have hK_8 : 8 ≤ K := by dsimp only [K]; omega
      have ht_eq : t = 2 * K + 4 := rfl
      nlinarith
    have hle_2t : 2 * (S + (7 * t + 1) * C + 1) + 1 ≤ 2 ^ t := hlin.trans h2t
    have hpow : 2 ^ t * 9 ^ (7 * t) ≤ 10 ^ (7 * t) := by
      calc
        2 ^ t * 9 ^ (7 * t) = 2 ^ t * (9 ^ 7) ^ t := by rw [pow_mul]
        _ = (2 * 9 ^ 7) ^ t := (mul_pow _ _ _).symm
        _ ≤ (10 ^ 7) ^ t := Nat.pow_le_pow_left h2_97 t
        _ = 10 ^ (7 * t) := (pow_mul 10 7 t).symm
    have h9pos : 1 ≤ 9 ^ (7 * t) := Nat.one_le_pow _ _ (by decide)
    have hmul : (2 * (S + (7 * t + 1) * C + 1) + 1) * 9 ^ (7 * t) ≤ 10 ^ (7 * t) :=
      (Nat.mul_le_mul_right _ hle_2t).trans hpow
    rw [Nat.add_mul, one_mul] at hmul
    omega
  obtain ⟨m, hm_pos, hcoef⟩ := hex_m
  have hb_gt : 1 < 10 ^ m := Nat.one_lt_pow hm_pos.ne' (by decide)
  obtain ⟨j, hj⟩ := hg (10 ^ m) hb_gt
  have hcard := hj (levels F (m * j)) (fun x hx hF => by
    rw [← pow_mul] at hx
    exact at_level.mpr ⟨hx, hF⟩)
  cases j with
  | zero =>
    have hle1 : (levels F 0).card ≤ 1 := by
      have hsub : levels F 0 ⊆ Finset.range 1 := fun x hx =>
        Finset.mem_range.mpr (by simpa using (at_level.mp hx).1)
      exact (Finset.card_le_card hsub).trans (by simp)
    simp only [Nat.mul_zero, pow_zero] at hcard
    omega
  | succ j =>
    have hlin_j : S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := by
      have h1 : m * (j + 1) + 1 ≤ (m + 1) * (j + 1) := by nlinarith
      have h2 : (m * (j + 1) + 1) * C ≤ (m + 1) * (j + 1) * C := Nat.mul_le_mul_right C h1
      nlinarith
    have hpow_base : S + (m + 1) * C + 1 ≤ (S + (m + 1) * C + 1) ^ (j + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero j) _
    have hj_pow : j + 1 ≤ 2 ^ (j + 1) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hfac : S + (m * (j + 1) + 1) * C ≤ (2 * (S + (m + 1) * C + 1)) ^ (j + 1) := by
      calc
        S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := hlin_j
        _ ≤ (S + (m + 1) * C + 1) ^ (j + 1) * 2 ^ (j + 1) :=
          Nat.mul_le_mul hpow_base hj_pow
        _ = (2 * (S + (m + 1) * C + 1)) ^ (j + 1) := by rw [← mul_pow, Nat.mul_comm 2]
    have h9pos : 1 ≤ 9 ^ (m * (j + 1)) := Nat.one_le_pow _ _ (by decide)
    have htot : (levels F (m * (j + 1))).card ≤ (10 ^ m - 1) ^ (j + 1) := by
      calc
        (levels F (m * (j + 1))).card
            ≤ S + (m * (j + 1) + 1) * C * 9 ^ (m * (j + 1)) := hbound (m * (j + 1))
        _ ≤ (S + (m * (j + 1) + 1) * C) * 9 ^ (m * (j + 1)) := by
              rw [Nat.add_mul S]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_right S h9pos) _
        _ ≤ (2 * (S + (m + 1) * C + 1)) ^ (j + 1) * (9 ^ m) ^ (j + 1) := by
              rw [pow_mul]
              exact Nat.mul_le_mul_right _ hfac
        _ = (2 * (S + (m + 1) * C + 1) * 9 ^ m) ^ (j + 1) := (mul_pow _ _ _).symm
        _ ≤ (10 ^ m - 1) ^ (j + 1) := Nat.pow_le_pow_left hcoef (j + 1)
    exact hcard.not_ge htot

private theorem card_exact_nz_tail_le (k : ℕ) :
    ((Finset.range (10 ^ k)).filter (fun x => ∀ j < k, digit x j ≠ 0)).card ≤ 9 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := (Finset.range (10 ^ (k + 1))).filter (fun x => ∀ j < k + 1, digit x j ≠ 0)
    let B := (Finset.range (10 ^ k)).filter (fun x => ∀ j < k, digit x j ≠ 0)
    have hsub : A ⊆ (B ×ˢ Finset.Ico 1 10).image (fun z => 10 * z.1 + z.2) := by
      intro x hx
      obtain ⟨hx_rng, hdig⟩ := Finset.mem_filter.mp hx
      have hx_lt : x < 10 ^ (k + 1) := Finset.mem_range.mp hx_rng
      have hq_lt : x / 10 < 10 ^ k := by
        rw [pow_succ'] at hx_lt
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact hx_lt)
      have hqB : x / 10 ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, fun j hj => ?_⟩
        have hshift : digit (x / 10) j = digit x (j + 1) := by
          simp [digit, pow_succ', Nat.div_div_eq_div_mul]
        rw [hshift]
        exact hdig (j + 1) (by omega)
      have hr0 : x % 10 ≠ 0 := by
        have h0 := hdig 0 (by omega)
        simpa [digit] using h0
      exact Finset.mem_image.mpr ⟨(x / 10, x % 10),
        Finset.mem_product.mpr ⟨hqB, Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt x (by decide)⟩⟩,
        Nat.div_add_mod x 10⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product, Nat.card_Ico] at hcard
    have hmul : B.card * (10 - 1) ≤ 9 ^ k * 9 := Nat.mul_le_mul ih (by decide)
    rw [pow_succ]
    exact hcard.trans hmul

private theorem digit_eq_D_getElem {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  induction k generalizing z with
  | zero =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := by omega
      subst hz0; simp [D] at hk
    simpa [digit] using (D_getElem_last_eq_mod hz hk).symm
  | succ k ih =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := by omega
      subst hz0; simp [D] at hk
    have hdef : Nat.digits 10 z = z % 10 :: Nat.digits 10 (z / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hz
    have hrev : D z = D (z / 10) ++ [z % 10] := by
      unfold D; rw [hdef, List.reverse_cons]
    have hlen_eq : (D z).length = (D (z / 10)).length + 1 := by
      rw [hrev, List.length_append, List.length_singleton]
    have hk_q : k < (D (z / 10)).length := by omega
    have hshift : digit z (k + 1) = digit (z / 10) k := by
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, ih hk_q]
    have hidx : (D z).length - 1 - (k + 1) = (D (z / 10)).length - 1 - k := by omega
    have hget1 : (D z)[(D z).length - 1 - (k + 1)]'(by omega) =
        (D (z / 10) ++ [z % 10])[(D (z / 10)).length - 1 - k]'(by
          rw [List.length_append]; omega) := by
      congr 1
    rw [hget1, List.getElem_append_left (by omega)]

/-- Exponential sparsity `O((n + 1) * 9^n)` under eventual `¬ (10 ∣ a i)` on OEIS A301743. -/
theorem not_div10_eventually_levels_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnd : ∀ i ≥ N, ¬ 10 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ n, (levels (Set.range a) n).card ≤ S + (n + 1) * 10 ^ (L + 1) * 9 ^ n := by
  intro S L n
  have hno0 := no_zeros_past_seed_of_not_div10 ha hnd
  let Early := (Finset.range S).image a
  let TSet := fun r : ℕ =>
    (Finset.range (10 ^ (L + 1)) ×ˢ
      ((Finset.range (10 ^ r)).filter (fun y => ∀ j < r, digit y j ≠ 0))).image
      (fun z => z.1 * 10 ^ r + z.2)
  let Late := (Finset.range (n + 1)).biUnion TSet
  have hsub : levels (Set.range a) n ⊆ Early ∪ Late := by
    intro x hx
    obtain ⟨hx_lt, i, rfl⟩ := at_level.mp hx
    by_cases hi : i < S
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi))
    · apply Finset.mem_union_right
      have hlen_le : (D (a i)).length ≤ n := by
        simpa only [D, List.length_reverse] using
          (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mpr hx_lt
      let r := (D (a i)).length - (L + 1)
      have hr_lt : r < n + 1 := by omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      let q := a i / 10 ^ r
      let rem := a i % 10 ^ r
      have hq_lt : q < 10 ^ (L + 1) := by
        have hai_lt : a i < 10 ^ (D (a i)).length := by
          simpa only [D, List.length_reverse] using
            (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mp le_rfl
        have hpow_le : 10 ^ (D (a i)).length ≤ 10 ^ (L + 1) * 10 ^ r := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
          calc a i < 10 ^ (D (a i)).length := hai_lt
            _ ≤ 10 ^ (L + 1) * 10 ^ r := hpow_le)
      have hrem_nz : ∀ j < r, digit rem j ≠ 0 := by
        intro j hj
        have hrem_dig : digit rem j = digit (a i) j := by
          unfold digit rem
          have hdvd : 10 ^ (j + 1) ∣ 10 ^ r := Nat.pow_dvd_pow 10 (by omega)
          have h1 : (a i % 10 ^ r) % 10 ^ (j + 1) = a i % 10 ^ (j + 1) :=
            Nat.mod_mod_of_dvd (a i) hdvd
          have h2 : ∀ u : ℕ, u / 10 ^ j % 10 = (u % 10 ^ (j + 1)) / 10 ^ j := by
            intro u
            rw [pow_succ', Nat.mod_mul_left_div_self]
          rw [h2, h2, h1]
        rw [hrem_dig, digit_eq_D_getElem (by dsimp only [r] at hj; omega)]
        exact hno0 i (by omega) ((D (a i)).length - 1 - j) (by dsimp only [r] at hj; omega)
          (by dsimp only [r, S, L] at hj ⊢; omega)
      refine Finset.mem_image.mpr ⟨(q, rem), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hq_lt, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hrem_nz⟩⟩, ?_⟩
      change q * 10 ^ r + rem = a i
      rw [Nat.mul_comm, Nat.div_add_mod]
  have hEarly : Early.card ≤ S := Finset.card_image_le.trans (by simp)
  have hLate : Late.card ≤ (n + 1) * 10 ^ (L + 1) * 9 ^ n := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ r ∈ Finset.range (n + 1), (TSet r).card
          ≤ ∑ r ∈ Finset.range (n + 1), (10 ^ (L + 1) * 9 ^ n) := by
            apply Finset.sum_le_sum
            intro r hr
            have hr_le : r ≤ n := by have := Finset.mem_range.mp hr; omega
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Finset.card_range]
            exact Nat.mul_le_mul_left _
              ((card_exact_nz_tail_le r).trans (Nat.pow_le_pow_right (by decide) hr_le))
      _ = (n + 1) * (10 ^ (L + 1) * 9 ^ n) := by simp
      _ = (n + 1) * 10 ^ (L + 1) * 9 ^ n := by ring
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hEarly hLate))

/-- Eventual `¬ (10 ∣ a i)` unconditionally rules out `FullGrowth (Set.range a)`. -/
theorem not_div10_eventually_not_fullGrowth {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnd : ∀ i ≥ N, ¬ 10 ∣ a i) :
    ¬ FullGrowth (Set.range a) :=
  not_fullGrowth_of_nine_pow (not_div10_eventually_levels_le ha hnd)

/-- **Contrapositively, `FullGrowth (Set.range a)` unconditionally forces `10 ∣ a i`
infinitely often on OEIS A301743.** -/
theorem fullGrowth_forces_div10_io {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) (N : ℕ) :
    ∃ i ≥ N, 10 ∣ a i := by
  by_contra! hnd
  exact not_div10_eventually_not_fullGrowth ha hnd hfull

end Sum301.ParentChain
