import AllNinesParityLock

/-!
# Benford Prefix-Cone Rigidity, Zero-Extension Gateway Parity, and Least-Missing Dual Obstruction

Establishes sharp structural rigidity theorems for Benford prefix cones under missing integers
on the true greedy orbit of OEIS A303462:

1. **Exact Benford-Cone Partitioning under a Missing Integer**:
   * `missing_benford_cone_strict_zero_prefix`: if `m ≥ 1` is missing, then EVERY attained term
     `a (k + 1)` in `[m * 10^t, (m + 1) * 10^t)` satisfies `1 ≤ t`, lies inside the 10%
     zero-extension subcone `[ (10 * m) * 10^(t - 1), (10 * m + 1) * 10^(t - 1) )`, arrives at
     the single locked parity `(cut k + |word m|) % 2 = 0`, and forces `D ((cut k + |word m|) / 2) = 0`.
   * `missing_ten_mul_next_cut_odd`: if `m ≥ 1` is missing and `a (k + 1) = 10 * m`, then `10 * m`
     is the unique first attained term with prefix `word m`, `(cut k + |word m|) % 2 = 0`, AND
     the very next cut `cut (k + 1)` is unconditionally **ODD** (`cut (k + 1) % 2 = 1`).
   * `missing_cone_kills_90pct`: for any missing `m ≥ 1` and `t ≥ 1`, at least `9 * 10^(t - 1)`
     integers (90%) of the Benford slice `[m * 10^t, (m + 1) * 10^t)` are missing, and at most
     `10^(t - 1)` (10%) are attained.

2. **Cross-Parity Missing-Ancestor Chain & Unified Benford-Cone Criterion**:
   * `missing_chain_step_parity_even`: if `m₁, m₂ ≥ 1` are both missing with `word m₁ <+: word m₂`
     and the Benford cone of `m₂` contains at least one attained term, then `(|word m₂| - |word m₁|) % 2 = 0`
     (even relative depth `0, 2, 4, ...`).
   * `benford_cone_two_parity_or_nonzero_forces_attained`: for any `m ≥ 1`, either a single
     nonzero-extension hit OR two opposite-parity hits anywhere in the Benford cone of `m`
     unconditionally forces `m` to appear in OEIS A303462.

3. **Least-Missing Dual Half-Window Obstruction**:
   * `least_missing_dual_half_window_obstruction`: if `m` is the least missing positive integer,
     then `12 ≤ m`, there exists `K₀` with `∀ k ≥ K₀, m < a (k + 1)`, and `m` forbids its
     odd-indexed subword at every late odd cut (when `|word m|` is even) or its even-indexed
     subword at every late even cut (when `|word m|` is odd).
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

private lemma benford_cone_prefix : ∀ r q x : ℕ, 1 ≤ q →
    q * 10 ^ r ≤ x → x < (q + 1) * 10 ^ r → word q <+: word x
  | 0, q, x, _, hlo, hhi => by
    simp only [pow_zero, mul_one] at hlo hhi
    have : x = q := by omega
    subst this; exact List.prefix_rfl
  | r + 1, q, x, hq, hlo, hhi => by
    have hlo' : q * 10 ^ r ≤ x / 10 := by
      rw [pow_succ, ← mul_assoc] at hlo
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hlo
    have hhi' : x / 10 < (q + 1) * 10 ^ r := by
      rw [pow_succ, ← mul_assoc] at hhi
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hhi
    have hih := benford_cone_prefix r q (x / 10) hq hlo' hhi'
    have hx_pos : 0 < x := by
      have h1 : 0 < 10 ^ (r + 1) := by positivity
      have h2 : 0 < q * 10 ^ (r + 1) := Nat.mul_pos (by omega) h1
      omega
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) hx_pos, List.reverse_cons]
    rw [hwx]
    exact hih.trans (List.prefix_append _ _)

private lemma word_eq_of_eq_words {x y : ℕ} (h : word x = word y) : x = y := by
  unfold word at h
  have hd : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective h
  rw [← Nat.ofDigits_digits 10 x, ← Nat.ofDigits_digits 10 y, hd]

/-- Exact Benford-cone partitioning under a missing integer `m ≥ 1`: every attained term
`a (k + 1)` in `[m * 10^t, (m + 1) * 10^t)` satisfies `1 ≤ t`, lies in the 10% zero-extension
subcone `[(10 * m) * 10^(t - 1), (10 * m + 1) * 10^(t - 1))`, arrives at the single locked cut
parity `(cut k + (word m).length) % 2 = 0`, and forces `D ((cut k + (word m).length) / 2) = 0`. -/
theorem missing_benford_cone_strict_zero_prefix {m k t : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m)
    (hlo : m * 10 ^ t ≤ a (k + 1)) (hhi : a (k + 1) < (m + 1) * 10 ^ t) :
    1 ≤ t ∧
    (10 * m) * 10 ^ (t - 1) ≤ a (k + 1) ∧
    a (k + 1) < (10 * m + 1) * 10 ^ (t - 1) ∧
    (cut k + (word m).length) % 2 = 0 ∧
    D ((cut k + (word m).length) / 2) = 0 := by
  have ht : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0; simp only [pow_zero, mul_one] at hlo hhi
    exact hmiss (k + 1) (by omega) (by omega)
  let x := a (k + 1)
  let q := x / 10 ^ (t - 1)
  let c := q % 10
  have hpow_pos : 0 < 10 ^ (t - 1) := by positivity
  have hpow_split : 10 ^ t = 10 * 10 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hq_lo : 10 * m ≤ q := by
    dsimp [q, x]
    rw [Nat.le_div_iff_mul_le hpow_pos]
    have : 10 * m * 10 ^ (t - 1) = m * 10 ^ t := by rw [hpow_split]; ring
    omega
  have hq_hi : q < 10 * m + 10 := by
    dsimp [q, x]
    rw [Nat.div_lt_iff_lt_mul hpow_pos]
    have : (10 * m + 10) * 10 ^ (t - 1) = (m + 1) * 10 ^ t := by rw [hpow_split]; ring
    omega
  have hq_pos : 1 ≤ q := by omega
  have hq_div : q / 10 = m := by omega
  have hwq : word q = word m ++ [c] := by
    unfold word
    have hdef := Nat.digits_def' (b := 10) (n := q) (by decide) (by omega)
    rw [hdef, hq_div, List.reverse_cons]
  have hq_cone_lo : q * 10 ^ (t - 1) ≤ x := Nat.div_mul_le_self x (10 ^ (t - 1))
  have hq_cone_hi : x < (q + 1) * 10 ^ (t - 1) := by
    dsimp [q]
    have hdm := Nat.div_add_mod x (10 ^ (t - 1))
    have hml := Nat.mod_lt x hpow_pos
    have : (x / 10 ^ (t - 1) + 1) * 10 ^ (t - 1) = 10 ^ (t - 1) * (x / 10 ^ (t - 1)) + 10 ^ (t - 1) := by ring
    omega
  have hpre_q : word m ++ [c] <+: W k := by
    rw [← hwq]; exact benford_cone_prefix (t - 1) q x hq_pos hq_cone_lo hq_cone_hi
  obtain ⟨rest, hrest⟩ := hpre_q
  have hpre_m : word m <+: W k := ⟨c :: rest, by rw [← hrest, List.append_assoc]; rfl⟩
  have hprop_m : (word m).length < (W k).length := by
    have := congrArg List.length hrest; simp at this; omega
  obtain ⟨hpar, hdig0, hD0⟩ := missing_proper_prefix_locks_parity_and_half_zero hm hpre_m hprop_m
    (fun i _ => hmiss (i + 1) (by omega))
  have hc_eq : (W k).getD (word m).length 0 = c := by
    rw [← hrest, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp
  have hc0 : c = 0 := by omega
  have hq_eq : q = 10 * m := by dsimp [c] at hc0; omega
  refine ⟨ht, ?_, ?_, hpar, hD0⟩
  · change (10 * m) * 10 ^ (t - 1) ≤ x
    rw [← hq_eq]; exact hq_cone_lo
  · change x < (10 * m + 1) * 10 ^ (t - 1)
    rw [← hq_eq]; exact hq_cone_hi

/-- Gateway arrival law for `10 * m` when `m ≥ 1` is missing: if `a (k + 1) = 10 * m`, then
`(cut k + |word m|) % 2 = 0`, the VERY NEXT cut `cut (k + 1)` is unconditionally **ODD**, AND
`10 * m` is the unique first attained term having decimal prefix `word m`. -/
theorem missing_ten_mul_next_cut_odd {m k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hak : a (k + 1) = 10 * m) :
    (cut k + (word m).length) % 2 = 0 ∧
    cut (k + 1) % 2 = 1 ∧
    ∀ i < k, ¬ (word m <+: W i) := by
  have hlo : m * 10 ^ 1 ≤ a (k + 1) := by rw [hak]; omega
  have hhi : a (k + 1) < (m + 1) * 10 ^ 1 := by rw [hak]; omega
  have hpar := (missing_benford_cone_strict_zero_prefix hm hmiss hlo hhi).2.2.2.1
  have hWlen : (W k).length = (word m).length + 1 := by
    change (word (a (k + 1))).length = (word m).length + 1
    rw [hak]
    unfold word
    have hdef := Nat.digits_def' (b := 10) (n := 10 * m) (by decide) (by omega)
    have hmod : (10 * m) % 10 = 0 := by omega
    have hdiv : (10 * m) / 10 = m := by omega
    rw [hdef, hmod, hdiv, List.reverse_cons, List.length_append, List.length_singleton]
  have hcut_step : cut (k + 1) = cut k + (W k).length := by
    unfold cut stream W
    rw [terms, ← unroll, tape_add, tape_single, List.length_append]
  refine ⟨hpar, by omega, fun i hi hpre => ?_⟩
  rcases missing_prefix_ten_mul_gateway hm hmiss hpre with hai | ⟨j, hj, haj⟩
  · have heq : i = k := same_word_index (by unfold W; rw [hai, hak])
    omega
  · have heq : j = k := same_word_index (by unfold W; rw [haj, hak])
    omega

/-- 90% Benford-cone annihilation: if `m ≥ 1` is missing, then for every depth `t ≥ 1`,
at least `9 * 10^(t - 1)` integers in `[m * 10^t, (m + 1) * 10^t)` are missing and at most
`10^(t - 1)` are attained. -/
theorem missing_cone_kills_90pct {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hmiss : ∀ i ≥ 1, a i ≠ m) :
    9 * 10 ^ (t - 1) ≤
      ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∀ i ≥ 1, a i ≠ x).card ∧
    ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∃ i ≥ 1, a i = x).card ≤
      10 ^ (t - 1) := by
  have hpow_split : 10 ^ t = 10 * 10 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hsub_att :
      ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∃ i ≥ 1, a i = x) ⊆
      Finset.Ico ((10 * m) * 10 ^ (t - 1)) ((10 * m + 1) * 10 ^ (t - 1)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨hlo, hhi⟩, ⟨i, hi, hai⟩⟩ := hx
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [← hai] at hlo hhi ⊢
    have h := missing_benford_cone_strict_zero_prefix hm hmiss hlo hhi
    exact ⟨h.2.1, h.2.2.1⟩
  have hatt_le :
      ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∃ i ≥ 1, a i = x).card ≤
      10 ^ (t - 1) := by
    calc ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∃ i ≥ 1, a i = x).card
        ≤ (Finset.Ico ((10 * m) * 10 ^ (t - 1)) ((10 * m + 1) * 10 ^ (t - 1))).card :=
          Finset.card_le_card hsub_att
      _ = (10 * m + 1) * 10 ^ (t - 1) - (10 * m) * 10 ^ (t - 1) := Nat.card_Ico _ _
      _ = 10 ^ (t - 1) := by
          have : (10 * m + 1) * 10 ^ (t - 1) = (10 * m) * 10 ^ (t - 1) + 10 ^ (t - 1) := by ring
          omega
  have hpart :
      ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∀ i ≥ 1, a i ≠ x).card +
      ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∃ i ≥ 1, a i = x).card =
      (Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).card := by
    have heq : ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ∀ i ≥ 1, a i ≠ x) =
        ((Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).filter fun x => ¬ ∃ i ≥ 1, a i = x) := by
      ext x; simp only [Finset.mem_filter]; push Not; rfl
    rw [heq, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t))
      (p := fun x => ∃ i ≥ 1, a i = x)
  have htot : (Finset.Ico (m * 10 ^ t) ((m + 1) * 10 ^ t)).card = 10 * 10 ^ (t - 1) := by
    rw [Nat.card_Ico, hpow_split]
    have : (m + 1) * (10 * 10 ^ (t - 1)) = m * (10 * 10 ^ (t - 1)) + 10 * 10 ^ (t - 1) := by ring
    omega
  exact ⟨by omega, hatt_le⟩

/-- Cross-parity missing-ancestor chain theorem: if `m₁, m₂ ≥ 1` are BOTH missing with
`word m₁ <+: word m₂`, and the Benford cone of `m₂` contains at least one attained term,
then `(word m₂).length` and `(word m₁).length` have the EXACT SAME parity (`(|m₂| - |m₁|) % 2 = 0`). -/
theorem missing_chain_step_parity_even {m₁ m₂ k t : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hmiss₁ : ∀ i ≥ 1, a i ≠ m₁) (hmiss₂ : ∀ i ≥ 1, a i ≠ m₂)
    (hpre12 : word m₁ <+: word m₂)
    (hlo : m₂ * 10 ^ t ≤ a (k + 1)) (hhi : a (k + 1) < (m₂ + 1) * 10 ^ t) :
    ((word m₂).length - (word m₁).length) % 2 = 0 := by
  have hle : (word m₁).length ≤ (word m₂).length := hpre12.length_le
  by_contra hodd
  have hopp : ((word m₁).length + (word m₂).length) % 2 = 1 := by omega
  exact missing_opposite_parity_ancestors_kill_cone hm₁ hm₂ hmiss₁ hmiss₂ hpre12 hopp
    t (a (k + 1)) hlo hhi (k + 1) (by omega) rfl

/-- Unified Benford-cone arrival criterion: for any `m ≥ 1`, either a single attained term in the
Benford cone of `m` with a nonzero digit immediately after `m`, OR any two attained terms in the
Benford cone of `m` arriving at opposite cut parities, unconditionally forces `m` to appear in `a`. -/
theorem benford_cone_two_parity_or_nonzero_forces_attained {m : ℕ} (hm : 1 ≤ m)
    (h : (∃ k t : ℕ, 1 ≤ t ∧ m * 10 ^ t ≤ a (k + 1) ∧ a (k + 1) < (m + 1) * 10 ^ t ∧
            (a (k + 1) / 10 ^ (t - 1)) % 10 ≠ 0) ∨
         (∃ k₁ k₂ t₁ t₂ : ℕ,
            m * 10 ^ t₁ ≤ a (k₁ + 1) ∧ a (k₁ + 1) < (m + 1) * 10 ^ t₁ ∧
            m * 10 ^ t₂ ≤ a (k₂ + 1) ∧ a (k₂ + 1) < (m + 1) * 10 ^ t₂ ∧
            cut k₁ % 2 ≠ cut k₂ % 2)) :
    ∃ i ≥ 1, a i = m := by
  by_contra hmiss
  push Not at hmiss
  rcases h with ⟨k, t, ht, hlo, hhi, hnz⟩ | ⟨k₁, k₂, t₁, t₂, hlo₁, hhi₁, hlo₂, hhi₂, hpar⟩
  · have hrigid := missing_benford_cone_strict_zero_prefix hm hmiss hlo hhi
    have hpow_pos : 0 < 10 ^ (t - 1) := by positivity
    have hq_lo : 10 * m ≤ a (k + 1) / 10 ^ (t - 1) :=
      (Nat.le_div_iff_mul_le hpow_pos).mpr hrigid.2.1
    have hq_hi : a (k + 1) / 10 ^ (t - 1) < 10 * m + 1 :=
      (Nat.div_lt_iff_lt_mul hpow_pos).mpr hrigid.2.2.1
    have hq_eq : a (k + 1) / 10 ^ (t - 1) = 10 * m := by omega
    rw [hq_eq] at hnz
    omega
  · have hp₁ := (missing_benford_cone_strict_zero_prefix hm hmiss hlo₁ hhi₁).2.2.2.1
    have hp₂ := (missing_benford_cone_strict_zero_prefix hm hmiss hlo₂ hhi₂).2.2.2.1
    omega

/-- Dual half-window obstruction for the least missing positive integer `m`: `12 ≤ m`, there
exists `K₀` with `∀ k ≥ K₀, m < a (k + 1)`, and for every `k ≥ K₀`:
* if `(word m).length = 2 * r` (`r ≥ 1`), `m` forbids its odd-indexed digits at every odd cut
  `cut k ≥ 2 * r + 1`;
* if `(word m).length = 2 * r + 1`, `m` forbids its even-indexed digits at every even cut
  `cut k ≥ 2 * r + 2`. -/
theorem least_missing_dual_half_window_obstruction {m : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m) :
    12 ≤ m ∧
    ∃ K₀ : ℕ, (∀ k ≥ K₀, m < a (k + 1)) ∧
      (∀ r : ℕ, 1 ≤ r → (word m).length = 2 * r →
        ∀ k ≥ K₀, 2 * r + 1 ≤ cut k → cut k % 2 = 1 →
          ∃ j : Fin r, D (cut k / 2 + 1 + j.val) ≠ (word m).getD (2 * j.val + 1) 0) ∧
      (∀ r : ℕ, (word m).length = 2 * r + 1 →
        ∀ k ≥ K₀, 2 * r + 2 ≤ cut k → cut k % 2 = 0 →
          ∃ j : Fin (r + 1), D (cut k / 2 + j.val) ≠ (word m).getD (2 * j.val) 0) := by
  refine ⟨least_missing_ge_twelve hm hmiss, ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_gt m
  refine ⟨K₀, hK₀, ?_, ?_⟩
  · intro r hr hlen k hk hcut hodd
    by_contra hall
    push Not at hall
    have hmatch : ∀ j : Fin r,
        (stream k).getD (cut k / 2 + 1 + j.val) 0 = (word m).getD (2 * j.val + 1) 0 := by
      intro j
      have hidx : cut k / 2 + 1 + j.val < cut k := by have := j.isLt; omega
      rw [stable hidx]
      exact hall j
    obtain ⟨i, _, hai⟩ := odd_cut_half_window_captures_all hr hcut hodd hm hlen (hK₀ k hk) hmatch
    exact hmiss (i + 1) (by omega) hai
  · intro r hlen k hk hcut heven
    by_contra hall
    push Not at hall
    have hmatch : ∀ j : Fin (r + 1),
        (stream k).getD (cut k / 2 + j.val) 0 = (word m).getD (2 * j.val) 0 := by
      intro j
      have hidx : cut k / 2 + j.val < cut k := by have := j.isLt; omega
      rw [stable hidx]
      exact hall j
    obtain ⟨i, _, hai⟩ := even_cut_half_window_captures_all hcut heven hm hlen (hK₀ k hk) hmatch
    exact hmiss (i + 1) (by omega) hai

end
end Suffix303

#print axioms Suffix303.missing_benford_cone_strict_zero_prefix
#print axioms Suffix303.missing_ten_mul_next_cut_odd
#print axioms Suffix303.missing_cone_kills_90pct
#print axioms Suffix303.missing_chain_step_parity_even
#print axioms Suffix303.benford_cone_two_parity_or_nonzero_forces_attained
#print axioms Suffix303.least_missing_dual_half_window_obstruction
