import QueueExposure

/-!
# Full-growth word recurrence, unconditional length/term/significant-part lower bounds,
and Kummer-carry × `v10` uncertainty laws on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Combines `ResidueSparsity`, `ParentChain`, `NonzeroFlow`, `ExactFlow`,
`LengthVariation`, and `NzLengthTradeoff` to establish four sharp unconditional
theorem families on OEIS A301743:

1. **Term-level decimal word recurrence from `FullGrowth` (`fullGrowth_implies_term_infix_io`,
   `fullGrowth_implies_raw_disjunctive`)**:
   Using `ResidueSparsity.fullGrowth_hits_every_residue` at `m = 10^(w.length + 1)` with
   residue `ofDigits 10 (1 :: w).reverse`, `FullGrowth (Set.range a)` alone forces EVERY
   finite decimal word `w` (`∀ d ∈ w, d < 10`) to occur inside `D (a i)` for infinitely many
   indices `i`, and in particular forces raw-stream disjunctivity.
2. **Unconditional decimal-length, term-sum, and `(sup v10 + 1) * ∑ nz` lower bounds
   (`greedy_sum_len_lower_uncond`, `greedy_sum_len_ico6_lower_uncond`,
   `greedy_sum_terms_lower_uncond`, `greedy_sum_len_le_sum_nz_mul_sup_v10_succ`,
   `greedy_sup_v10_mul_sum_nz_log_lower`)**:
   - Completely unconditionally from injectivity:
     `(k + 1) * (n - 10 ^ k) ≤ ∑_{i < n} (D (a i)).length` (`Ω(n log n)`) and
     `n * (n + 1) ≤ 2 * ∑_{i < n} a i`.
   - Coupling with `ParentChain.greedy_maxZeroRun_le_sup_v10` yields the unconditional
     product lower bound:
     `(k + 1) * (n - 6 - 10 ^ k) ≤ (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} nz (a i)`.
3. **Unconditional quadratic lower bound on `∑ sigPart (a i)` and `∑ sigPart × sup v10`
   uncertainty (`greedy_sigPart_fiber_le`, `greedy_sigPart_le_card`,
   `greedy_sum_sigPart_lower`, `greedy_bounded_v10_forces_quad_sum_sigPart`,
   `greedy_subquad_sigPart_forces_unbounded_v10`)**:
   Since `a i = 10^(v10 (a i)) * sigPart (a i)` and `a` is injective, each significant part
   `y` occurs at most `V_n + 1` times in `[0, n)` (`V_n = sup_{j < n} v10 (a j)`), yielding
   the exact unconditional lower bound for ALL `n : ℕ`:
   `n * n ≤ 2 * (V_n + 1) * ∑_{i < n} sigPart (a i) + (V_n + 1) * n`.
   Hence bounded `v10` forces quadratic `∑ sigPart ≥ Ω(n²)` (matching the empirical
   `∑ sigPart ≈ 2.62 * n²`), while `∑ sigPart = o(n²)` forces unbounded `v10`.
4. **Kummer-carry × `v10` × queue-length uncertainty laws
   (`greedy_queue_len_add_carries_ge_sum_nz`,
   `greedy_subpoly_v10_forces_superlinear_queue_or_carries`,
   `greedy_subpoly_v10_and_linear_queue_forces_superlinear_carries`,
   `greedy_bounded_v10_and_linear_queue_forces_log_carries`)**:
   Coupling `NonzeroFlow.queue_digitSum_conservation` with `NzLengthTradeoff` proves
   `∑_{i < n} nz (a i) ≤ 1 + 9 * (D r).length + 9 * ∑_{i < n} carries (a i) (a (i + 1))`.
   Hence under sub-polynomial `v10` and linear queue length, the average number of base-10
   Kummer carries per step `(∑_{i < n} carries (a i) (a (i + 1))) / n` diverges to `+∞`,
   and under bounded `v10 ≤ B` it grows explicitly at least logarithmically!
-/

namespace Sum301.DigitSumSigBounds

open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.LengthVariation Sum301.ResidueSparsity
open Sum301.NzLengthTradeoff Sum301.QueueExposure Sum301.Transport
open scoped Classical

/-! ### Part 1: Term-level decimal word recurrence and raw disjunctivity from `FullGrowth` -/

private theorem D_ofDigits_one_cons (w : List ℕ) (hw : ∀ d ∈ w, d < 10) :
    let r := Nat.ofDigits 10 (1 :: w).reverse
    10 ^ w.length ≤ r ∧ r < 10 ^ (w.length + 1) ∧ D r = 1 :: w := by
  intro r
  have hvalid : ∀ d ∈ (1 :: w).reverse, d < 10 := by
    intro d hd
    have hd' : d ∈ 1 :: w := List.mem_reverse.mp hd
    rcases List.mem_cons.mp hd' with rfl | hmem
    · decide
    · exact hw d hmem
  have hne : (1 :: w).reverse ≠ [] := by simp
  have hlast : (1 :: w).reverse.getLast hne ≠ 0 := by
    rw [List.getLast_reverse]
    simp
  have hdig : Nat.digits 10 r = (1 :: w).reverse :=
    Nat.digits_ofDigits 10 (by decide : 1 < 10) (1 :: w).reverse hvalid (fun _ => hlast)
  have hDr : D r = 1 :: w := by
    unfold D
    rw [hdig, List.reverse_reverse]
  have hlen : (Nat.digits 10 r).length = w.length + 1 := by
    rw [hdig, List.length_reverse, List.length_cons]
  have hge : 10 ^ w.length ≤ r := by
    have hlt : w.length < (Nat.digits 10 r).length := by omega
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) r).mp hlt
  have hlt : r < 10 ^ (w.length + 1) :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) r).mp (by omega)
  exact ⟨hge, hlt, hDr⟩

/-- **`FullGrowth` unconditionally forces every finite decimal word to appear inside
infinitely many terms `D (a i)`**. -/
theorem fullGrowth_implies_term_infix_io {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfg : FullGrowth (Set.range a))
    (w : List ℕ) (hw : ∀ d ∈ w, d < 10) :
    ∀ N, ∃ i ≥ N, w <:+: D (a i) := by
  intro N
  let r := Nat.ofDigits 10 (1 :: w).reverse
  obtain ⟨_hr_ge, hr_lt, hDr⟩ := D_ofDigits_one_cons w hw
  change r < 10 ^ (w.length + 1) at hr_lt
  change D r = 1 :: w at hDr
  let m := 10 ^ (w.length + 1)
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  obtain ⟨i, hiN, hmod⟩ := fullGrowth_hits_every_residue ha hfg hm hr_lt N
  refine ⟨i, hiN, ?_⟩
  have hlen_r : (Nat.digits 10 r).length = w.length + 1 := by
    have hlen := congrArg List.length hDr
    simpa [D] using hlen
  have hD_suffix : 1 :: w <:+ D (a i) := by
    by_cases hq : a i / m = 0
    · have hai_eq : a i = r := by
        have hdiv := Nat.div_add_mod (a i) m
        rw [hq, hmod] at hdiv
        omega
      rw [hai_eq, hDr]
    · have hq_pos : 0 < a i / m := Nat.pos_of_ne_zero hq
      have hsplit := Nat.digits_append_zeroes_append_digits (b := 10)
        (k := 0) (n := r) (m := a i / m) (by decide : 1 < 10) hq_pos
      have hpow : 10 ^ ((Nat.digits 10 r).length + 0) = m := by
        rw [Nat.add_zero, hlen_r]
      rw [hpow, ← hmod, Nat.mod_add_div, hmod] at hsplit
      have hrev : D (a i) = D (a i / m) ++ D r := by
        unfold D
        rw [← hsplit]
        simp
      rw [hrev, hDr]
      exact ⟨D (a i / m), rfl⟩
  obtain ⟨pref, hpref⟩ := hD_suffix
  exact ⟨pref ++ [1], [], by rw [← hpref]; simp [List.append_assoc]⟩

/-- **`FullGrowth` alone unconditionally implies raw-stream disjunctivity**
(`∀ w, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n`). -/
theorem fullGrowth_implies_raw_disjunctive {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfg : FullGrowth (Set.range a))
    (w : List ℕ) (hw : ∀ d ∈ w, d < 10) :
    ∃ n, w <:+: digitStr a n := by
  obtain ⟨i, _, hinfix⟩ := fullGrowth_implies_term_infix_io ha hfg w hw 0
  refine ⟨i + 1, ?_⟩
  have hstep : digitStr a (i + 1) = digitStr a i ++ D (a i) := by
    unfold digitStr D
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  obtain ⟨u, v, huv⟩ := hinfix
  exact ⟨digitStr a i ++ u, v, by rw [hstep, ← huv]; simp [List.append_assoc]⟩

/-! ### Part 2: Unconditional decimal-length, term-sum, and `(sup v10 + 1) * ∑ nz` lower bounds -/

/-- **Completely unconditional `Ω(n log n)` decimal-length lower bound from injectivity**:
for all `n, k : ℕ`, `(k + 1) * (n - 10 ^ k) ≤ ∑_{i < n} (D (a i)).length`. -/
theorem greedy_sum_len_lower_uncond {a : ℕ → ℕ} (ha : IsLexEarliest a) (n k : ℕ) :
    (k + 1) * (n - 10 ^ k) ≤ ∑ i ∈ Finset.range n, (D (a i)).length := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let Low := (Finset.range n).filter (fun i => (D (a i)).length ≤ k)
  let High := (Finset.range n).filter (fun i => ¬ (D (a i)).length ≤ k)
  have hsplit : Low.card + High.card = n := by
    have h := card_filter_add_not (Finset.range n) (fun i => (D (a i)).length ≤ k)
    rw [Finset.card_range] at h
    exact h
  have hlow_card : Low.card ≤ 10 ^ k := by
    have hinj : Set.InjOn a ↑Low := fun i _ j _ hij => hv.2.1 hij
    have hsub : Low.image a ⊆ Finset.range (10 ^ k) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hlen : (D (a i)).length ≤ k := (Finset.mem_filter.mp hi).2
      have hdig : (Nat.digits 10 (a i)).length ≤ k := by simpa [D] using hlen
      exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mp hdig)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhigh_ge : n - 10 ^ k ≤ High.card := by omega
  have hsub : High ⊆ Finset.range n := Finset.filter_subset _ _
  calc
    (k + 1) * (n - 10 ^ k) ≤ (k + 1) * High.card := Nat.mul_le_mul_left (k + 1) hhigh_ge
    _ = ∑ _i ∈ High, (k + 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ i ∈ High, (D (a i)).length := by
      apply Finset.sum_le_sum
      intro i hi
      have hgt := (Finset.mem_filter.mp hi).2
      omega
    _ ≤ ∑ i ∈ Finset.range n, (D (a i)).length := Finset.sum_le_sum_of_subset hsub

/-- Post-index-6 version of the unconditional `Ω(n log n)` decimal-length lower bound:
`(k + 1) * (n - 6 - 10 ^ k) ≤ ∑_{i ∈ [6, n)} (D (a i)).length`. -/
theorem greedy_sum_len_ico6_lower_uncond {a : ℕ → ℕ} (ha : IsLexEarliest a) (n k : ℕ) :
    (k + 1) * (n - 6 - 10 ^ k) ≤ ∑ i ∈ Finset.Ico 6 n, (D (a i)).length := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let Low := (Finset.Ico 6 n).filter (fun i => (D (a i)).length ≤ k)
  let High := (Finset.Ico 6 n).filter (fun i => ¬ (D (a i)).length ≤ k)
  have hsplit : Low.card + High.card = n - 6 := by
    have h := card_filter_add_not (Finset.Ico 6 n) (fun i => (D (a i)).length ≤ k)
    rw [Nat.card_Ico] at h
    exact h
  have hlow_card : Low.card ≤ 10 ^ k := by
    have hinj : Set.InjOn a ↑Low := fun i _ j _ hij => hv.2.1 hij
    have hsub : Low.image a ⊆ Finset.range (10 ^ k) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hlen : (D (a i)).length ≤ k := (Finset.mem_filter.mp hi).2
      have hdig : (Nat.digits 10 (a i)).length ≤ k := by simpa [D] using hlen
      exact Finset.mem_range.mpr ((Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mp hdig)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhigh_ge : n - 6 - 10 ^ k ≤ High.card := by omega
  have hsub : High ⊆ Finset.Ico 6 n := Finset.filter_subset _ _
  calc
    (k + 1) * (n - 6 - 10 ^ k) ≤ (k + 1) * High.card := Nat.mul_le_mul_left (k + 1) hhigh_ge
    _ = ∑ _i ∈ High, (k + 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ i ∈ High, (D (a i)).length := by
      apply Finset.sum_le_sum
      intro i hi
      have hgt := (Finset.mem_filter.mp hi).2
      omega
    _ ≤ ∑ i ∈ Finset.Ico 6 n, (D (a i)).length := Finset.sum_le_sum_of_subset hsub

private theorem layer_cake_sum_ge (S : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) :
    ∑ k ∈ Finset.range q, (S.filter (fun i => k < f i)).card ≤ ∑ i ∈ S, f i := by
  have hswap : ∑ k ∈ Finset.range q, (S.filter (fun i => k < f i)).card =
      ∑ i ∈ S, ((Finset.range q).filter (fun k => k < f i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_le_sum
  intro i _
  have hsub : (Finset.range q).filter (fun k => k < f i) ⊆ Finset.range (f i) := fun k hk =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem two_mul_sum_sub_eq (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (n - k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ∑ k ∈ Finset.range (m + 1), (m + 1 - k) =
        (m + 1) + ∑ k ∈ Finset.range m, (m - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      omega
    rw [hstep, Nat.mul_add, ih]
    ring

/-- **Completely unconditional quadratic lower bound on partial sums of A301743**:
for every `n : ℕ`, `n * (n + 1) ≤ 2 * ∑_{i < n} a i`. -/
theorem greedy_sum_terms_lower_uncond {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    n * (n + 1) ≤ 2 * ∑ i ∈ Finset.range n, a i := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hlc := layer_cake_sum_ge (Finset.range n) a n
  have htail : ∀ k ∈ Finset.range n, n - k ≤ ((Finset.range n).filter (fun i => k < a i)).card := by
    intro k _
    let Low := (Finset.range n).filter (fun i => a i ≤ k)
    let High := (Finset.range n).filter (fun i => k < a i)
    have hsplit : Low.card + High.card = n := by
      have h := card_filter_add_not (Finset.range n) (fun i => a i ≤ k)
      rw [Finset.card_range] at h
      have hHigh_eq : (Finset.range n).filter (fun i => ¬ a i ≤ k) = High := by
        ext i; simp [High]
      rw [hHigh_eq] at h
      exact h
    have hlow : Low.card ≤ k := by
      have hinj : Set.InjOn a ↑Low := fun i _ j _ hij => hv.2.1 hij
      have hsub : Low.image a ⊆ Finset.Ico 1 (k + 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hle : a i ≤ k := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨hv.1 i, by omega⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    change n - k ≤ High.card
    omega
  have hsum_tri := two_mul_sum_sub_eq n
  have hge : ∑ k ∈ Finset.range n, (n - k) ≤ ∑ i ∈ Finset.range n, a i :=
    (Finset.sum_le_sum htail).trans hlc
  omega

/-- **Unconditional length-vs-`nz × sup v10` sum inequality**:
for all `n : ℕ`,
`∑_{i ∈ [6, n)} (D (a i)).length ≤ (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} nz (a i)`. -/
theorem greedy_sum_len_le_sum_nz_mul_sup_v10_succ {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    ∑ i ∈ Finset.Ico 6 n, (D (a i)).length ≤
      ((Finset.range n).sup (fun j => v10 (a j)) + 1) * ∑ i ∈ Finset.range n, nz (a i) := by
  let V := (Finset.range n).sup (fun j => v10 (a j))
  calc
    ∑ i ∈ Finset.Ico 6 n, (D (a i)).length
        ≤ ∑ i ∈ Finset.Ico 6 n, (nz (a i) * (V + 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hi6, hin⟩ := Finset.mem_Ico.mp hi
          have hzr : maxZeroRun (D (a i)) ≤ V := by
            refine (greedy_maxZeroRun_le_sup_v10 ha i hi6).trans ?_
            apply Finset.sup_le
            intro j hj
            have hjn : j < n := by have := Finset.mem_range.mp hj; omega
            exact Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hjn)
          exact (len_le_nz_mul_maxZeroRun_succ (a i)).trans (Nat.mul_le_mul_left _ (by omega))
    _ = (V + 1) * ∑ i ∈ Finset.Ico 6 n, nz (a i) := by
          rw [← Finset.sum_mul, Nat.mul_comm]
    _ ≤ (V + 1) * ∑ i ∈ Finset.range n, nz (a i) := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum_of_subset (fun i hi =>
            Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)

/-- **Completely unconditional `(sup v10 + 1) * ∑ nz ≥ Ω(n log n)` product lower bound**:
for all `n, k : ℕ`,
`(k + 1) * (n - 6 - 10 ^ k) ≤ (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} nz (a i)`. -/
theorem greedy_sup_v10_mul_sum_nz_log_lower {a : ℕ → ℕ} (ha : IsLexEarliest a) (n k : ℕ) :
    (k + 1) * (n - 6 - 10 ^ k) ≤
      ((Finset.range n).sup (fun j => v10 (a j)) + 1) * ∑ i ∈ Finset.range n, nz (a i) :=
  (greedy_sum_len_ico6_lower_uncond ha n k).trans (greedy_sum_len_le_sum_nz_mul_sup_v10_succ ha n)

/-! ### Part 3: Unconditional quadratic lower bound on `∑ sigPart (a i)` and `sup v10` coupling -/

/-- Each significant part `y` occurs at most `sup_{j < n} v10 (a j) + 1` times in `[0, n)`. -/
theorem greedy_sigPart_fiber_le {a : ℕ → ℕ} (ha : IsLexEarliest a) (n y : ℕ) :
    ((Finset.range n).filter (fun i => sigPart (a i) = y)).card ≤
      (Finset.range n).sup (fun j => v10 (a j)) + 1 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let F := (Finset.range n).filter (fun i => sigPart (a i) = y)
  let V := (Finset.range n).sup (fun j => v10 (a j))
  have hinj : Set.InjOn (fun i => v10 (a i)) ↑F := by
    intro i hi j hj hveq
    dsimp only at hveq
    have hsi : sigPart (a i) = y := (Finset.mem_filter.mp hi).2
    have hsj : sigPart (a j) = y := (Finset.mem_filter.mp hj).2
    have hai : a i = 10 ^ v10 (a i) * sigPart (a i) :=
      (Nat.mul_div_cancel' (v10_exact (hv.1 i)).1).symm
    have haj : a j = 10 ^ v10 (a j) * sigPart (a j) :=
      (Nat.mul_div_cancel' (v10_exact (hv.1 j)).1).symm
    exact hv.2.1 (by rw [hai, haj, hveq, hsi, hsj])
  have hsub : F.image (fun i => v10 (a i)) ⊆ Finset.range (V + 1) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hi_rng : i ∈ Finset.range n := (Finset.mem_filter.mp hi).1
    have hle : v10 (a i) ≤ V := Finset.le_sup (f := fun j => v10 (a j)) hi_rng
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

/-- At most `K * (sup_{j < n} v10 (a j) + 1)` indices `i < n` satisfy `sigPart (a i) ≤ K`. -/
theorem greedy_sigPart_le_card {a : ℕ → ℕ} (ha : IsLexEarliest a) (n K : ℕ) :
    ((Finset.range n).filter (fun i => sigPart (a i) ≤ K)).card ≤
      K * ((Finset.range n).sup (fun j => v10 (a j)) + 1) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let V := (Finset.range n).sup (fun j => v10 (a j))
  have hsub : (Finset.range n).filter (fun i => sigPart (a i) ≤ K) ⊆
      (Finset.Ico 1 (K + 1)).biUnion (fun y => (Finset.range n).filter (fun i => sigPart (a i) = y)) := by
    intro i hi
    obtain ⟨hi_rng, hle⟩ := Finset.mem_filter.mp hi
    have hpos : 0 < sigPart (a i) := sigPart_pos (hv.1 i)
    exact Finset.mem_biUnion.mpr
      ⟨sigPart (a i), Finset.mem_Ico.mpr ⟨hpos, by omega⟩, Finset.mem_filter.mpr ⟨hi_rng, rfl⟩⟩
  calc
    ((Finset.range n).filter (fun i => sigPart (a i) ≤ K)).card
        ≤ ∑ y ∈ Finset.Ico 1 (K + 1),
            ((Finset.range n).filter (fun i => sigPart (a i) = y)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Finset.Ico 1 (K + 1), (V + 1) :=
          Finset.sum_le_sum (fun y _ => greedy_sigPart_fiber_le ha n y)
    _ = K * (V + 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel]

/-- **Unconditional quadratic lower bound on `∑_{i < n} sigPart (a i)` coupled with `sup v10`**:
for EVERY `n : ℕ`,
`n * n ≤ 2 * (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} sigPart (a i) + (sup_{j < n} v10 (a j) + 1) * n`. -/
theorem greedy_sum_sigPart_lower {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    n * n ≤
      2 * ((Finset.range n).sup (fun j => v10 (a j)) + 1) *
        (∑ i ∈ Finset.range n, sigPart (a i)) +
      ((Finset.range n).sup (fun j => v10 (a j)) + 1) * n := by
  let m := (Finset.range n).sup (fun j => v10 (a j)) + 1
  change n * n ≤ 2 * m * (∑ i ∈ Finset.range n, sigPart (a i)) + m * n
  have hm : 1 ≤ m := by dsimp only [m]; omega
  by_cases hnm : n ≤ m
  · have h1 : n * n ≤ m * n := Nat.mul_le_mul_right n hnm
    omega
  · let q := n / m
    have hmq_le : m * q ≤ n := Nat.mul_div_le n m
    have hrem : n % m < m := Nat.mod_lt n (by omega)
    have hdiv_eq : m * q + n % m = n := Nat.div_add_mod n m
    have hlc := layer_cake_sum_ge (Finset.range n) (fun i => sigPart (a i)) q
    have htail : ∀ k ∈ Finset.range q,
        m * (q - k) ≤ ((Finset.range n).filter (fun i => k < sigPart (a i))).card := by
      intro k hk
      have hkq : k < q := Finset.mem_range.mp hk
      let Low := (Finset.range n).filter (fun i => sigPart (a i) ≤ k)
      let High := (Finset.range n).filter (fun i => k < sigPart (a i))
      have hsplit : Low.card + High.card = n := by
        have h := card_filter_add_not (Finset.range n) (fun i => sigPart (a i) ≤ k)
        rw [Finset.card_range] at h
        have hHigh_eq : (Finset.range n).filter (fun i => ¬ sigPart (a i) ≤ k) = High := by
          ext i; simp [High]
        rw [hHigh_eq] at h
        exact h
      have hlow : Low.card ≤ k * m := greedy_sigPart_le_card ha n k
      have hkm : k * m + m * (q - k) = m * q := by
        calc
          k * m + m * (q - k) = m * k + m * (q - k) := by ring
          _ = m * (k + (q - k)) := by rw [← Nat.mul_add]
          _ = m * q := by rw [Nat.add_sub_of_le hkq.le]
      change m * (q - k) ≤ High.card
      omega
    have hsum_tri := two_mul_sum_sub_eq q
    have hsum_ge : m * (q * (q + 1)) ≤ 2 * ∑ i ∈ Finset.range n, sigPart (a i) := by
      have h1 : m * ∑ k ∈ Finset.range q, (q - k) ≤ ∑ i ∈ Finset.range n, sigPart (a i) := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum htail).trans hlc
      have h2 := Nat.mul_le_mul_left 2 h1
      calc
        m * (q * (q + 1)) = m * (2 * ∑ k ∈ Finset.range q, (q - k)) := by rw [hsum_tri]
        _ = 2 * (m * ∑ k ∈ Finset.range q, (q - k)) := by ring
        _ ≤ 2 * ∑ i ∈ Finset.range n, sigPart (a i) := h2
    have hmul_m : m * (m * (q * (q + 1))) ≤ 2 * m * ∑ i ∈ Finset.range n, sigPart (a i) := by
      calc
        m * (m * (q * (q + 1))) ≤ m * (2 * ∑ i ∈ Finset.range n, sigPart (a i)) :=
          Nat.mul_le_mul_left m hsum_ge
        _ = 2 * m * ∑ i ∈ Finset.range n, sigPart (a i) := by ring
    have hprod : (n - m) * n ≤ m * (m * (q * (q + 1))) := by
      have h1 : n - m ≤ m * q := by omega
      have h2 : n ≤ m * (q + 1) := by
        have : m * (q + 1) = m * q + m := by ring
        omega
      calc
        (n - m) * n ≤ (m * q) * (m * (q + 1)) := Nat.mul_le_mul h1 h2
        _ = m * (m * (q * (q + 1))) := by ring
    have hsub_eq : (n - m) * n + m * n = n * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

/-- Bounded `v10 ≤ B` unconditionally forces quadratic growth of `∑_{i < n} sigPart (a i)`. -/
theorem greedy_bounded_v10_forces_quad_sum_sigPart {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B : ℕ} (hB : ∀ n, v10 (a n) ≤ B) (n : ℕ) :
    n * n ≤ 2 * (B + 1) * (∑ i ∈ Finset.range n, sigPart (a i)) + (B + 1) * n := by
  have hlow := greedy_sum_sigPart_lower ha n
  have hV : (Finset.range n).sup (fun j => v10 (a j)) ≤ B :=
    Finset.sup_le (fun j _ => hB j)
  have h1 : ((Finset.range n).sup (fun j => v10 (a j)) + 1) ≤ B + 1 := by omega
  have h2 := Nat.mul_le_mul_right (∑ i ∈ Finset.range n, sigPart (a i)) (Nat.mul_le_mul_left 2 h1)
  have h3 := Nat.mul_le_mul_right n h1
  omega

/-- Sub-quadratic partial sums of `sigPart (a i)` unconditionally force unbounded `v10 (a j)`. -/
theorem greedy_subquad_sigPart_forces_unbounded_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ C, ∃ n, 2 * C * (∑ i ∈ Finset.range n, sigPart (a i)) + C * n < n * n) :
    ∀ B, ∃ j, B < v10 (a j) := by
  intro B
  by_contra hle
  push Not at hle
  obtain ⟨n, hn⟩ := hsub (B + 1)
  have hquad := greedy_bounded_v10_forces_quad_sum_sigPart ha hle n
  omega

/-! ### Part 4: Kummer-carry × `v10` × queue-length uncertainty laws -/

/-- **Unconditional Kummer-carry + queue-length ceiling on cumulative `nz`**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`∑_{i < n} nz (a i) ≤ 1 + 9 * (D r).length + 9 * ∑_{i < n} carries (a i) (a (i + 1))`. -/
theorem greedy_queue_len_add_carries_ge_sum_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    ∑ i ∈ Finset.range n, nz (a i) ≤
      1 + 9 * (D r).length + 9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) := by
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have hnz0 : nz (a 0) = 1 := by rw [ha0]; decide
  have hrng : Finset.range n = insert 0 (Finset.Ico 1 n) := by ext x; simp; omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  have hsplit : ∑ i ∈ Finset.range n, nz (a i) = 1 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
    rw [hrng, Finset.sum_insert h0not, hnz0]
  have hle_ds : ∑ i ∈ Finset.Ico 1 n, nz (a i) ≤ ∑ i ∈ Finset.Ico 1 n, digitSum (a i) :=
    Finset.sum_le_sum (fun i _ => nz_le_digitSum (a i))
  have hcons := queue_digitSum_conservation ha hn lag
  have hdr := digitSum_le_nine_mul_len r
  omega

/-- **Sub-polynomial `v10` forces super-linear `(D r).length + ∑ carries`**:
under sub-polynomial `v10`, for every `K : ℕ`, eventually for all `n ≥ N₀` and `Lag a (n + 1) r`,
`K * n < (D r).length + ∑_{i < n} carries (a i) (a (i + 1))`. -/
theorem greedy_subpoly_v10_forces_superlinear_queue_or_carries {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀, ∀ r, Lag a (n + 1) r →
      K * n < (D r).length + ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) := by
  intro K
  obtain ⟨N₁, hN₁⟩ := greedy_subpoly_v10_forces_superlinear_nz ha hsub (9 * K + 1)
  refine ⟨max N₁ 11, fun n hn r lag => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 11).trans hn
  have hn11 : 11 ≤ n := (le_max_right N₁ 11).trans hn
  have hgt := hN₁ n hn1
  have hbd := greedy_queue_len_add_carries_ge_sum_nz ha hn11 lag
  have hmul : (9 * K + 1) * n = 9 * (K * n) + n := by ring
  omega

/-- **Sub-polynomial `v10` + linear queue length forces diverging average Kummer carries**:
if `v10 (a n) = o(n^ε)` and `(D r_n).length ≤ C * n`, then for every `K : ℕ`, eventually
`K * n < ∑_{i < n} carries (a i) (a (i + 1))`. -/
theorem greedy_subpoly_v10_and_linear_queue_forces_superlinear_carries
    {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n)
    {C : ℕ} (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀, K * n < ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) := by
  intro K
  obtain ⟨N₁, hN₁⟩ := greedy_subpoly_v10_forces_superlinear_queue_or_carries ha hsub (K + C)
  refine ⟨max N₁ 11, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 11).trans hn
  have hn11 : 11 ≤ n := (le_max_right N₁ 11).trans hn
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn11
  have hgt := hN₁ n hn1 r lag
  have hq := hqueue n hn11 r lag
  have hmul : (K + C) * n = K * n + C * n := by ring
  omega

/-- **Bounded `v10` + linear queue length forces explicit logarithmic Kummer-carry growth**:
if `v10 (a n) ≤ B` and `(D r_n).length ≤ C * n`, then for every `k` and every
`n ≥ 12 + 2 * 10 ^ (k * (B + 1))`,
`k * n ≤ 2 * (1 + 9 * C * n + 9 * ∑_{i < n} carries (a i) (a (i + 1)))`. -/
theorem greedy_bounded_v10_and_linear_queue_forces_log_carries
    {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B C : ℕ} (hB : ∀ n, v10 (a n) ≤ B)
    (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n)
    {k n : ℕ} (hn : 12 + 2 * 10 ^ (k * (B + 1)) ≤ n) :
    k * n ≤ 2 * (1 + 9 * C * n + 9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1))) := by
  have hn11 : 11 ≤ n := by omega
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn11
  have hlog := greedy_bounded_v10_forces_log_sum_nz ha hB hn
  have hbd := greedy_queue_len_add_carries_ge_sum_nz ha hn11 lag
  have hq := hqueue n hn11 r lag
  have hmul : 9 * (C * n) = 9 * C * n := by ring
  omega

end Sum301.DigitSumSigBounds
