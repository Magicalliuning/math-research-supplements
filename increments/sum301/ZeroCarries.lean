import DivisorSparsity
import ModObstructions

/-!
# Zero-producing carries, joint `maxZeroRun + nz` budgets, and linear length regimes
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Refines `PolyLength.lean` and `DivisorSparsity.lean` via a sharp universal base-10
arithmetic invariant connecting zero-producing carries to nonzero-digit deficits:

1. **Exact prefix-wise carry/nonzero-digit invariant (`zc_add_nzM_add_carryAt_le`)**:
   For ALL `x, y, M : ℕ`,
   `zc x y M + nzM (x + y) M + carryAt x y M ≤ nzM x M + nzM y M`,
   where `zc x y M` counts decimal positions `k < M` with `digit (x + y) k = 0` and
   `carryAt x y (k + 1) = 1`.
2. **Global zero-carry ≤ nonzero-digit deficit (`zeroCarries_add_nz_le`,
   `zeroCarries_le_nzDeficit`, `zeroCarries_le_carries`)**:
   For ALL `x, y : ℕ`, `zeroCarries x y ≤ min (carries x y) (nzDeficit x y)`.
3. **Sharpened universal zero-run addition laws (`maxZeroRun_add_le_zeroCarries`,
   `maxZeroRun_add_le_nzDeficit`)**:
   For ALL `x, y > 0`,
   `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + zeroCarries x y`
   and hence `≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + nzDeficit x y`.
4. **Joint `maxZeroRun + nz` conservation ceiling on OEIS A301743
   (`sumZeroRun_add_queue_nz_le`, `term_zeroRun_add_nz_le`)**:
   For every `n ≥ 11` with `Lag a (n + 1) r`,
   `sumZeroRun a n + nz r ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i)`, and consequently
   `maxZeroRun (D (a (n + 1))) + nz (a (n + 1)) ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i)`.
5. **Two-degree collapse to linear decimal length under bounded `nz`
   (`bounded_nz_implies_linear_zeroRun`, `bounded_nz_implies_linear_v10`,
   `bounded_nz_implies_linear_len`, `div7_avoid_mod3_implies_linear_len`)**:
   If `nz (a i) ≤ K` for all `i` (as forced by any modular DAG regime in
   `ModObstructions.lean`, including eventual `7 ∣ a i` avoiding any residue mod `3`),
   then `maxZeroRun (D (a n)) = O(n)`, `v10 (a n) = O(n)`, and
   `(D (a n)).length = O(n)` (linear decimal length, collapsing two full polynomial
   degrees from the unconditional `O(n³)` bound).
6. **Unconditional zero-producing-carry / linear-length dichotomy
   (`no_late_zeroCarries_bounds_zeroRun_and_len`,
   `greedy_infinitely_many_zeroCarries_or_linear_len`)**:
   Either infinitely many adjacent sums `a i + a (i + 1)` have a zero-producing carry
   (`0 < zeroCarries (a i) (a (i + 1))`), or else `maxZeroRun (D (a n))` and `v10 (a n)`
   are uniformly bounded by a constant `M₀`, `¬ Vanishes a`, and `(D (a n)).length = O(n)`.
-/

namespace Sum301.ZeroCarries
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ModObstructions Sum301.Transport
open scoped Classical

/-- Count of decimal positions `k < M` in `x + y` with `digit (x + y) k = 0` and
outgoing carry `carryAt x y (k + 1) = 1`. -/
def zc (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0

/-- Count of nonzero base-10 digits of `z` at positions `k < M`. -/
def nzM (z M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if digit z k ≠ 0 then 1 else 0

/-- Total count of zero-producing carry positions in `x + y`. -/
def zeroCarries (x y : ℕ) : ℕ := zc x y (D (x + y)).length

/-- **Exact universal base-10 carry/nonzero-digit prefix invariant**:
for ALL `x, y, M : ℕ`,
`zc x y M + nzM (x + y) M + carryAt x y M ≤ nzM x M + nzM y M`. -/
theorem zc_add_nzM_add_carryAt_le (x y M : ℕ) :
    zc x y M + nzM (x + y) M + carryAt x y M ≤ nzM x M + nzM y M := by
  induction M with
  | zero =>
    simp [zc, nzM, carryAt_zero]
  | succ M ih =>
    unfold zc nzM at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := digit_add_carryAt x y M
    have hdx_lt : digit x M < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y M < 10 := Nat.mod_lt _ (by decide)
    have hdz_lt : digit (x + y) M < 10 := Nat.mod_lt _ (by decide)
    have hcM_le : carryAt x y M ≤ 1 := carryAt_le_one x y M
    have hcM1_le : carryAt x y (M + 1) ≤ 1 := carryAt_le_one x y (M + 1)
    have hlocal :
        (if digit (x + y) M = 0 ∧ carryAt x y (M + 1) = 1 then 1 else 0) +
        (if digit (x + y) M ≠ 0 then 1 else 0) +
        carryAt x y (M + 1) ≤
        (if digit x M ≠ 0 then 1 else 0) +
        (if digit y M ≠ 0 then 1 else 0) +
        carryAt x y M := by
      split_ifs <;> omega
    omega

private theorem nzM_eq_nz {z M : ℕ} (h : z < 10 ^ M) : nzM z M = nz z := by
  induction M generalizing z with
  | zero =>
    have hz : z = 0 := by simp at h; omega
    subst hz; simp [nzM, nz_zero]
  | succ M ih =>
    unfold nzM
    rw [Finset.sum_range_succ']
    have h0 : digit z 0 = z % 10 := by simp [digit]
    have hshift : ∀ k, digit z (k + 1) = digit (z / 10) k := by
      intro k; simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    have hq : z / 10 < 10 ^ M := by
      rw [pow_succ'] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact h)
    simp_rw [hshift]
    change nzM (z / 10) M + (if digit z 0 ≠ 0 then 1 else 0) = nz z
    rw [ih hq, h0]
    have hdiv := nz_div_add_mod z
    by_cases hm : z % 10 = 0
    · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hdiv ⊢
      exact hdiv.symm
    · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte] at hdiv ⊢
      omega

theorem zc_eq_zeroCarries {x y M : ℕ} (hM : (D (x + y)).length ≤ M) :
    zc x y M = zeroCarries x y := by
  unfold zeroCarries zc
  have hxy_lt : x + y < 10 ^ (D (x + y)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih]
    have hlt : x + y < 10 ^ ((D (x + y)).length + d + 1) :=
      hxy_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hc0 : carryAt x y ((D (x + y)).length + d + 1) = 0 := carryAt_eq_zero_of_lt hlt
    simp [hc0]

/-- **Global zero-carry / nonzero-digit deficit law**:
for ALL `x, y : ℕ`, `zeroCarries x y + nz (x + y) ≤ nz x + nz y`. -/
theorem zeroCarries_add_nz_le (x y : ℕ) :
    zeroCarries x y + nz (x + y) ≤ nz x + nz y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have hinv := zc_add_nzM_add_carryAt_le x y M
  rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero,
    nzM_eq_nz (lt_of_le_of_lt (Nat.le_add_right x y) hxy_lt),
    nzM_eq_nz (lt_of_le_of_lt (Nat.le_add_left y x) hxy_lt),
    nzM_eq_nz hxy_lt] at hinv
  exact hinv

theorem zeroCarries_le_nzDeficit (x y : ℕ) :
    zeroCarries x y ≤ nzDeficit x y := by
  have h1 := zeroCarries_add_nz_le x y
  unfold nzDeficit
  omega

theorem zeroCarries_le_carries (x y : ℕ) :
    zeroCarries x y ≤ carries x y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  rw [← sum_carryAt_eq_carries hxy_lt]
  unfold zeroCarries zc
  apply Finset.sum_le_sum
  intro k _
  split_ifs with h
  · rw [h.2]
  · exact Nat.zero_le _

theorem zeroCarries_comm (x y : ℕ) : zeroCarries y x = zeroCarries x y := by
  unfold zeroCarries zc carryAt
  rw [Nat.add_comm y x]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm (y % 10 ^ (k + 1))]

/-! ### Sharpened universal zero-run addition law using `zeroCarries` -/

private theorem digit_eq_getElem_digits_zc {z k : ℕ} (hk : k < (Nat.digits 10 z).length) :
    digit z k = (Nat.digits 10 z)[k]'hk := by
  induction k generalizing z with
  | zero =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    simp only [Nat.digits_def' (by decide : 1 < 10) hz, digit, pow_zero, Nat.div_one,
      List.getElem_cons_zero]
  | succ k ih =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    have hdef := Nat.digits_def' (by decide : 1 < 10) hz
    have hlt' : k < (Nat.digits 10 (z / 10)).length := by
      rw [hdef, List.length_cons] at hk; omega
    have hshift : digit z (k + 1) = digit (z / 10) k := by
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, ih hlt']
    simp only [hdef, List.getElem_cons_succ]

private theorem digit_eq_getElem_D_zc {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getElem_digits_zc hk']
  unfold D
  rw [List.getElem_reverse]
  congr 1
  simp [List.length_reverse]
  omega

private theorem leading_digit_ne_zero_zc {z : ℕ} (hz : 0 < z) :
    digit z ((D z).length - 1) ≠ 0 := by
  obtain ⟨d, u, hd, hnz⟩ := starts hz
  have hlen : 0 < (D z).length := by rw [hd, List.length_cons]; omega
  rw [digit_eq_getElem_D_zc (by omega : (D z).length - 1 < (D z).length)]
  simp [hd, hnz]

private theorem list_eq_rep_zero_zc {l : List ℕ} (h : ∀ c ∈ l, c = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d = 0 := h d (List.mem_cons_self ..)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem d hc))
    rw [hd, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ht

private theorem maxZeroRun_add_le_zeroCarries_aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hlen : (D y).length ≤ (D x).length) :
    maxZeroRun (D (x + y)) ≤ maxZeroRun (D x) + zeroCarries x y := by
  rw [maxZeroRun_le_iff]
  intro t ⟨u, v, huv⟩
  by_cases ht0 : t = 0
  · subst ht0; omega
  have hu_ne : u ≠ [] := by
    intro hnil
    subst hnil
    obtain ⟨d, s, hd, hnz⟩ := starts (show 0 < x + y by omega)
    rw [← huv, List.nil_append] at hd
    cases t with
    | zero => exact ht0 rfl
    | succ t' =>
      rw [List.replicate_succ, List.cons_append] at hd
      exact hnz (List.cons.inj hd).1.symm
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
  let M := (D (x + y)).length
  have hM_len : M = u.length + t + v.length := by
    have := congrArg List.length huv
    simp only [List.length_append, List.length_replicate] at this
    change (D (x + y)).length = _
    omega
  let p := v.length
  have hpt_lt : p + t < M := by omega
  have hzero_xy : ∀ k, p ≤ k → k < p + t → digit (x + y) k = 0 := by
    intro k hlo hhi
    rw [digit_eq_getElem_D_zc (by omega : k < (D (x + y)).length)]
    have hidx_eq : (D (x + y)).length - 1 - k = u.length + (p + t - 1 - k) := by
      change M - 1 - k = _; omega
    have hidx_lt : u.length + (p + t - 1 - k) < (u ++ List.replicate t 0 ++ v).length := by
      simp [List.length_append, List.length_replicate]; omega
    have hget : (D (x + y))[(D (x + y)).length - 1 - k]'(by omega) =
        (u ++ List.replicate t 0 ++ v)[u.length + (p + t - 1 - k)]'hidx_lt := by
      congr 1; exact huv.symm
    rw [hget, List.getElem_append_left (by simp [List.length_replicate]; omega),
      List.getElem_append_right (by omega : u.length ≤ u.length + (p + t - 1 - k)),
      List.getElem_replicate]
  let I := Finset.Ico p (p + t)
  let I0 := I.filter (fun k => carryAt x y (k + 1) = 0)
  let I1 := I.filter (fun k => carryAt x y (k + 1) ≠ 0)
  have hI_part : I0.card + I1.card = t := by
    have hdisj : Disjoint I0 I1 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : I0 ∪ I1 = I := by
      ext k; simp only [Finset.mem_union, I0, I1, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : carryAt x y (k + 1) = 0 <;>
          [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hI1_le : I1.card ≤ zeroCarries x y := by
    unfold zeroCarries zc
    have hsub : I1 ⊆ Finset.range M := by
      intro k hk
      have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    calc
      I1.card = ∑ _k ∈ I1, 1 := by simp
      _ ≤ ∑ k ∈ I1, if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0 := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
        have hnz := (Finset.mem_filter.mp hk).2
        have hle1 := carryAt_le_one x y (k + 1)
        have hcond : digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 :=
          ⟨hzero_xy k hmem.1 hmem.2, by omega⟩
        simp [hcond]
      _ ≤ ∑ k ∈ Finset.range M,
          if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0 :=
        Finset.sum_le_sum_of_subset hsub
  by_cases hI0_empty : I0 = ∅
  · rw [hI0_empty, Finset.card_empty, Nat.zero_add] at hI_part
    omega
  · have hI0_ne : I0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0_empty
    let kmax := I0.max' hI0_ne
    have hkmax_mem := Finset.mem_filter.mp (Finset.max'_mem I0 hI0_ne)
    have hkmax_Ico := Finset.mem_Ico.mp hkmax_mem.1
    have hkmax_c : carryAt x y (kmax + 1) = 0 := hkmax_mem.2
    have hdown : ∀ j : ℕ, j ≤ kmax - p →
        carryAt x y (kmax - j + 1) = 0 ∧ digit x (kmax - j) = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        have hstep := digit_add_carryAt x y kmax
        have hz := hzero_xy kmax hkmax_Ico.1 hkmax_Ico.2
        simp only [Nat.sub_zero]
        exact ⟨hkmax_c, by omega⟩
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep_prev := digit_add_carryAt x y (kmax - j)
        have hz_prev := hzero_xy (kmax - j) (by omega) (by omega)
        have hc_prev : carryAt x y (kmax - j) = 0 := by omega
        have heq_sub : kmax - (j + 1) + 1 = kmax - j := by omega
        rw [heq_sub]
        have hstep := digit_add_carryAt x y (kmax - (j + 1))
        have hz := hzero_xy (kmax - (j + 1)) (by omega) (by omega)
        rw [heq_sub] at hstep
        exact ⟨hc_prev, by omega⟩
    let s := kmax + 1 - p
    have hI0_le_s : I0.card ≤ s := by
      have hsub : I0 ⊆ Finset.Ico p (kmax + 1) := by
        intro k hk
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        have h2 := Finset.le_max' I0 k hk
        exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by simp [s])
    have hzero_x : ∀ k, p ≤ k → k < p + s → digit x k = 0 := by
      intro k hlo hhi
      have h := (hdown (kmax - k) (by omega)).2
      rwa [show kmax - (kmax - k) = k by omega] at h
    have hM_le : M ≤ (D x).length + 1 := by
      have h := len_add_le_max_succ x y
      have hmax : max (D x).length (D y).length = (D x).length := max_eq_left hlen
      change (D (x + y)).length ≤ (D x).length + 1
      omega
    have hkmax_lt_Dx : kmax < (D x).length := by
      have hle_last : kmax ≤ (D x).length - 1 := by omega
      have hne_last : kmax ≠ (D x).length - 1 := by
        intro heq
        have hz0 := hzero_x kmax (by omega) (by omega)
        rw [heq] at hz0
        exact leading_digit_ne_zero_zc hx hz0
      have hDx_pos : 1 ≤ (D x).length := by
        obtain ⟨d, u', hd, _⟩ := starts hx
        rw [hd, List.length_cons]; omega
      omega
    have hps_le : p + s ≤ (D x).length := by omega
    let a0 := (D x).length - (p + s)
    let mid := ((D x).drop a0).take s
    have hmid_len : mid.length = s := by
      simp [mid, List.length_take, List.length_drop]; omega
    have hmid_zero : ∀ c ∈ mid, c = 0 := by
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hpos_lt : a0 + idx < (D x).length := by omega
      have hget : mid[idx]'hidx = (D x)[a0 + idx]'hpos_lt := by
        simp [mid, List.getElem_take, List.getElem_drop]
      rw [hget]
      let k := (D x).length - 1 - (a0 + idx)
      have hk_range : p ≤ k ∧ k < p + s := by omega
      have hk_lt : k < (D x).length := by omega
      have hd := digit_eq_getElem_D_zc (z := x) hk_lt
      have hidx_eq : (D x).length - 1 - k = a0 + idx := by omega
      have h0 := hzero_x k hk_range.1 hk_range.2
      rw [hd] at h0
      simpa [hidx_eq] using h0
    have hmid_rep : mid = List.replicate s 0 := by
      have h := list_eq_rep_zero_zc hmid_zero
      rwa [hmid_len] at h
    have hinf_x : List.replicate s 0 <:+: D x := by
      refine ⟨(D x).take a0, ((D x).drop a0).drop s, ?_⟩
      rw [← hmid_rep, List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hs_le : s ≤ maxZeroRun (D x) := le_maxZeroRun_of_infix hinf_x
    omega

/-- **Sharpened universal zero-run law**:
`maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + zeroCarries x y`. -/
theorem maxZeroRun_add_le_zeroCarries {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + zeroCarries x y := by
  rcases le_total (D y).length (D x).length with hle | hle
  · exact (maxZeroRun_add_le_zeroCarries_aux hx hy hle).trans
      (Nat.add_le_add_right (le_max_left _ _) _)
  · have h := maxZeroRun_add_le_zeroCarries_aux hy hx hle
    rw [Nat.add_comm y x, zeroCarries_comm] at h
    exact h.trans (Nat.add_le_add_right (le_max_right _ _) _)

/-- **Universal zero-run / nonzero-digit deficit law**:
`maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + nzDeficit x y`. -/
theorem maxZeroRun_add_le_nzDeficit {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + nzDeficit x y :=
  (maxZeroRun_add_le_zeroCarries hx hy).trans
    (Nat.add_le_add_left (zeroCarries_le_nzDeficit x y) _)

/-! ### Joint `maxZeroRun + nz` budgets and linear-length regimes on OEIS A301743 -/

theorem sumZeroRun_step_zeroCarries {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    sumZeroRun a (n + 1) ≤ max (sumZeroRun a n) 2 + zeroCarries (a n) (a (n + 1)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  unfold sumZeroRun
  rw [Finset.range_add_one, Finset.sup_insert, max_le_iff]
  refine ⟨?_, (le_max_left _ _).trans (Nat.le_add_right _ _)⟩
  have hadd := maxZeroRun_add_le_zeroCarries (hv.1 n) (hv.1 (n + 1))
  have han : maxZeroRun (D (a n)) ≤ max (sumZeroRun a n) 2 := by
    by_cases h11 : n = 11
    · subst h11; exact (seed_zeroRun_le_two ha le_rfl).trans (le_max_right _ _)
    · have hprev := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
      have hmono : sumZeroRun a (n - 1) ≤ sumZeroRun a n :=
        Finset.sup_mono (Finset.range_mono (by omega))
      exact (hprev.trans hmono).trans (le_max_left _ _)
  have han1 : maxZeroRun (D (a (n + 1))) ≤ max (sumZeroRun a n) 2 :=
    (term_zeroRun_le_sumZeroRun ha hn).trans (le_max_left _ _)
  exact hadd.trans (Nat.add_le_add_right (max_le han han1) _)

theorem sumZeroRun_le_zeroCarries {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    sumZeroRun a n ≤ 2 + ∑ i ∈ Finset.Ico 11 n, zeroCarries (a i) (a (i + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa using sumZeroRun_at_11_le_two ha
  | succ k hk ih =>
    have hstep := sumZeroRun_step_zeroCarries ha hk
    have hmax : max (sumZeroRun a k) 2 ≤ 2 + ∑ i ∈ Finset.Ico 11 k, zeroCarries (a i) (a (i + 1)) :=
      max_le ih (Nat.le_add_right 2 _)
    rw [Finset.sum_Ico_succ_top hk]
    omega

/-- **Joint `sumZeroRun + nz r` conservation ceiling on OEIS A301743**:
for every `n ≥ 11` and queue remainder `r` (`Lag a (n + 1) r`),
`sumZeroRun a n + nz r ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i)`. -/
theorem sumZeroRun_add_queue_nz_le {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    sumZeroRun a n + nz r ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  have h1 := sumZeroRun_le_zeroCarries ha hn
  have h2 : ∑ i ∈ Finset.Ico 11 n, zeroCarries (a i) (a (i + 1)) ≤
      ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
    calc
      ∑ i ∈ Finset.Ico 11 n, zeroCarries (a i) (a (i + 1))
          ≤ ∑ i ∈ Finset.Ico 11 n, nzDeficit (a i) (a (i + 1)) :=
            Finset.sum_le_sum (fun i _ => zeroCarries_le_nzDeficit (a i) (a (i + 1)))
      _ ≤ ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
            rw [← Finset.sum_range_add_sum_Ico _ hn]; omega
  have hcons := queue_nz_conservation ha hn lag
  omega

/-- **Joint `maxZeroRun + nz` ceiling for every post-seed term of OEIS A301743**:
for every `n ≥ 11`,
`maxZeroRun (D (a (n + 1))) + nz (a (n + 1)) ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i)`. -/
theorem term_zeroRun_add_nz_le {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    maxZeroRun (D (a (n + 1))) + nz (a (n + 1)) ≤ 2 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  obtain ⟨r, hlag, _, ⟨_, _, u, hu, _⟩, _⟩ := (actual_queue ha).1.2 n hn
  have hlag' : Lag a (n + 1) r := hlag
  have hjoint := sumZeroRun_add_queue_nz_le ha hn hlag'
  have hzr := term_zeroRun_le_sumZeroRun ha hn
  have hnz_le : nz (a (n + 1)) ≤ nz r := by
    have hD : D r = D (a (n + 1)) ++ u := hu
    rw [nz_eq_D, nz_eq_D, hD, nz_append]
    omega
  omega

/-- **Bounded `nz` collapses `maxZeroRun` to linear `O(n)`**:
if `∀ i, nz (a i) ≤ K`, then `∀ n, maxZeroRun (D (a n)) ≤ 2 + K * n`. -/
theorem bounded_nz_implies_linear_zeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a) {K : ℕ}
    (hK : ∀ i, nz (a i) ≤ K) (n : ℕ) :
    maxZeroRun (D (a n)) ≤ 2 + K * n := by
  by_cases hn : n ≤ 11
  · exact (seed_zeroRun_le_two ha hn).trans (Nat.le_add_right 2 _)
  · have hjoint := term_zeroRun_add_nz_le ha (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hjoint
    have hsum : ∑ i ∈ Finset.Ico 1 (n - 1), nz (a i) ≤ K * n := by
      calc
        ∑ i ∈ Finset.Ico 1 (n - 1), nz (a i) ≤ ∑ _i ∈ Finset.Ico 1 (n - 1), K :=
          Finset.sum_le_sum (fun i _ => hK i)
        _ = (n - 1 - 1) * K := by simp
        _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
        _ = K * n := Nat.mul_comm n K
    omega

/-- **Bounded `nz` collapses `v10` to linear `O(n)`**. -/
theorem bounded_nz_implies_linear_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) {K : ℕ}
    (hK : ∀ i, nz (a i) ≤ K) (n : ℕ) :
    v10 (a n) ≤ 2 + K * n := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  exact (v10_le_maxZeroRun (hv.1 n)).trans (bounded_nz_implies_linear_zeroRun ha hK n)

/-- **Two-degree collapse to linear decimal length under bounded `nz`**:
if `∀ i, nz (a i) ≤ K`, then `(D (a n)).length ≤ K * (K * n + 3)` for EVERY `n`! -/
theorem bounded_nz_implies_linear_len {a : ℕ → ℕ} (ha : IsLexEarliest a) {K : ℕ}
    (hK : ∀ i, nz (a i) ≤ K) (n : ℕ) :
    (D (a n)).length ≤ K * (K * n + 3) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hhead : ∀ d s, D (a n) = d :: s → d ≠ 0 := by
    intro d s hd
    obtain ⟨d0, u0, hd0, hnz⟩ := starts (hv.1 n)
    rw [hd0] at hd
    exact (List.cons.inj hd).1 ▸ hnz
  have hlen := length_le_nz_mul_maxZeroRun_succ (D (a n)) hhead
  rw [← nz_eq_D] at hlen
  have hzr := bounded_nz_implies_linear_zeroRun ha hK n
  exact hlen.trans (Nat.mul_le_mul (hK n) (by omega))

/-- Application to `ModObstructions`: eventual `7 ∣ a i` avoiding any single residue
mod `3` forces linear decimal length `(D (a n)).length = O(n)`! -/
theorem div7_avoid_mod3_implies_linear_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N r3 : ℕ} (hr3 : r3 < 3)
    (h7 : ∀ i ≥ N, 7 ∣ a i) (havoid : ∀ i ≥ N, a i % 3 ≠ r3) :
    ∃ K : ℕ, ∀ n : ℕ, (D (a n)).length ≤ K * (K * n + 3) := by
  have hbnz := greedy_div7_avoid_mod3_bounds_nz ha hr3 h7 havoid
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  let K := max (L + 2) ((Finset.range S).sup (fun t => nz (a t)))
  refine ⟨K, bounded_nz_implies_linear_len ha (K := K) (fun i => ?_)⟩
  by_cases hi : i < S
  · exact (Finset.le_sup (f := fun t => nz (a t)) (Finset.mem_range.mpr hi)).trans
      (le_max_right _ _)
  · exact (hbnz i (by omega)).trans (le_max_left _ _)

/-- If no adjacent sum from `N` onward has a zero-producing carry, then `maxZeroRun`
and `v10` are uniformly bounded by a constant `M₀`, `¬ Vanishes a`, and
`(D (a n)).length ≤ (M₀ + 1) * (n + 1)` (linear decimal length). -/
theorem no_late_zeroCarries_bounds_zeroRun_and_len {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hzero : ∀ i ≥ N, zeroCarries (a i) (a (i + 1)) = 0) :
    ∃ M0 : ℕ,
      (∀ n, maxZeroRun (D (a n)) ≤ M0) ∧
      (∀ n, v10 (a n) ≤ M0) ∧
      ¬ Vanishes a ∧
      (∀ n, (D (a n)).length ≤ (M0 + 1) * (n + 1)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let S := max 11 N
  let M0 := max 2 (max ((Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i)))) (sumZeroRun a S))
  have hsum_const : ∀ n ≥ S, sumZeroRun a n ≤ M0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact (le_max_right _ _).trans (le_max_right _ _)
    | succ k hk ih =>
      have hstep := sumZeroRun_step_zeroCarries ha (n := k) (by omega)
      have hz0 : zeroCarries (a k) (a (k + 1)) = 0 := hzero k (by omega)
      rw [hz0, Nat.add_zero] at hstep
      exact hstep.trans (max_le ih (le_max_left 2 _))
  have hzr : ∀ n, maxZeroRun (D (a n)) ≤ M0 := by
    intro n
    by_cases hn : n ≤ S
    · have hle : maxZeroRun (D (a n)) ≤ (Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i))) :=
        Finset.le_sup (f := fun i => maxZeroRun (D (a i))) (Finset.mem_range.mpr (by omega))
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
      exact h1.trans (hsum_const (n - 1) (by omega))
  have hv10 : ∀ n, v10 (a n) ≤ M0 := fun n => (v10_le_maxZeroRun (hv.1 n)).trans (hzr n)
  have hnotvan : ¬ Vanishes a := by
    intro hvan
    obtain ⟨Nv, hNv⟩ := hvan (M0 + 1)
    have hlt : M0 + 1 ≤ v10 (a Nv) := by
      have hdvd : 10 ^ (M0 + 1) ∣ a Nv := hNv Nv le_rfl
      by_contra! hle
      have hex := v10_exact (hv.1 Nv)
      have hsub : v10 (a Nv) + 1 ≤ M0 + 1 := by omega
      exact hex.2 ((Nat.pow_dvd_pow 10 hsub).trans hdvd)
    have hbound := hv10 Nv
    omega
  have hlen : ∀ n, (D (a n)).length ≤ (M0 + 1) * (n + 1) := by
    intro n
    have hhead : ∀ d s, D (a n) = d :: s → d ≠ 0 := by
      intro d s hd
      obtain ⟨d0, u0, hd0, hnz⟩ := starts (hv.1 n)
      rw [hd0] at hd
      exact (List.cons.inj hd).1 ▸ hnz
    have h1 := length_le_nz_mul_maxZeroRun_succ (D (a n)) hhead
    rw [← nz_eq_D] at h1
    exact h1.trans ((Nat.mul_le_mul (greedy_nz_le_index_all ha n) (Nat.add_le_add_right (hzr n) 1)).trans_eq
      (Nat.mul_comm _ _))
  exact ⟨M0, hzr, hv10, hnotvan, hlen⟩

/-- **Unconditional zero-producing-carry / linear-length dichotomy for OEIS A301743**:
either infinitely many adjacent sums `a i + a (i + 1)` contain a zero-producing carry
(`0 < zeroCarries (a i) (a (i + 1))`), or `maxZeroRun` and `v10` are uniformly bounded,
`¬ Vanishes a`, and `(D (a n)).length = O(n)`. -/
theorem greedy_infinitely_many_zeroCarries_or_linear_len {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∀ N, ∃ i ≥ N, 0 < zeroCarries (a i) (a (i + 1))) ∨
    (∃ M0 : ℕ, (∀ n, maxZeroRun (D (a n)) ≤ M0) ∧
      (∀ n, v10 (a n) ≤ M0) ∧ ¬ Vanishes a ∧
      (∀ n, (D (a n)).length ≤ (M0 + 1) * (n + 1))) := by
  by_cases h : ∀ N, ∃ i ≥ N, 0 < zeroCarries (a i) (a (i + 1))
  · exact Or.inl h
  · push Not at h
    obtain ⟨N, hN⟩ := h
    exact Or.inr (no_late_zeroCarries_bounds_zeroRun_and_len ha (fun i hi => Nat.eq_zero_of_le_zero (hN i hi)))

end Sum301.ZeroCarries
