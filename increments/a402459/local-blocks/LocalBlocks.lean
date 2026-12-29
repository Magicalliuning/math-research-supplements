import MultiBlocks

/-!
# Generic `r`-block local sub-interval support budgets and sparse degree-3 certificate engine

Liuning Peng (@Magicalliuning), 30 December 2026.

Extends `MultiBlocks` from prefix/suffix windows to **arbitrary local sub-intervals**
`[a * k, b * k)` (`0 ≤ a ≤ b ≤ 2 * r`) of a dense `L`-trit ternary square `y^2 < 3^L`
(`wt L (y^2) = L`), proving:

1. **`local_budget`**: for all `0 ≤ a ≤ b` with `b * k ≤ n` and `r^2 ≤ 3^c`,
   `wt n (y^2) + (b - a) * k ≤ n + c + localSum w a b + wt (r * k) y`.
2. **`local_budget_binary`**: for `{0, 1}`-only roots (`wt2 (r * k) y = 0`),
   `2 * wt n (y^2) + 2 * (b - a) * k ≤ 2 * n + 2 * c + localSum w a b + wt (r * k) y`.
3. **`optimize_local_cert`**, **`dense_local_sharp`**, and **`dense_local_binary_sharp`**:
   a reusable sparse degree-3 positivity certificate engine parameterized by any block count `r`,
   per-block interval weights `cert : Fin r → List (ℕ × ℕ × ℕ)`, and pre-aggregated lookup table
   `T : Fin r → ℕ → ℕ`.

Pure Mathlib on Lean 4.33.1, zero ABC, zero SOS, zero `native_decide`.
-/

namespace LocalBlocks

open DenseSquare SharpFour MultiBlocks

/-- Bilinear support sum on the local diagonal band `a ≤ i + j + 1 ∧ i + j < b`. -/
def localSum {r : ℕ} (w : Fin r → ℕ) (a b : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => a ≤ p.1.val + p.2.val + 1 ∧ p.1.val + p.2.val < b),
    w p.1 * w p.2

/-- Generic local sub-interval budget for any `r` blocks with `r^2 ≤ 3^c`. -/
theorem local_budget {r k y n a b c : ℕ} (hy : y < 3 ^ (r * k)) (hab : a ≤ b) (hb : b * k ≤ n)
    (hrc : r * r ≤ 3 ^ c) :
    wt n (y ^ 2) + (b - a) * k ≤
      n + c + localSum (fun i : Fin r => wt k (blk k y i.val)) a b + wt (r * k) y := by
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let U_lt := Finset.univ.filter (fun p : Fin r × Fin r => p.1.val + p.2.val < b)
  let Qhi := Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1.val + p.2.val < b)
  let P := Finset.univ.filter (fun p : Fin r × Fin r =>
    a ≤ p.1.val + p.2.val + 1 ∧ p.1.val + p.2.val < b)
  let Qlo := U_lt.filter (fun p : Fin r × Fin r => ¬ a ≤ p.1.val + p.2.val + 1)
  have hP_eq : U_lt.filter (fun p : Fin r × Fin r => a ≤ p.1.val + p.2.val + 1) = P := by
    ext p
    simp only [U_lt, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hsq : y ^ 2 = ((∑ p ∈ P, T p) + ∑ p ∈ Qlo, T p) + ∑ p ∈ Qhi, T p := by
    rw [blocks_sq_eq hy]
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin r × Fin r => p.1.val + p.2.val < b) T).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not U_lt
      (fun p : Fin r × Fin r => a ≤ p.1.val + p.2.val + 1) T).symm
    rw [hP_eq] at h2
    rw [h1, h2]
  have hwtQlo : wt n (∑ p ∈ Qlo, T p) ≤ a * k + c := by
    by_cases hne : Qlo.Nonempty
    · have hterm : ∀ p ∈ Qlo, T p < 3 ^ (a * k) := by
        intro p hp
        have hlt : p.1.val + p.2.val + 2 ≤ a := by
          have := (Finset.mem_filter.mp hp).2
          omega
        have hxy : blk k y p.1.val * blk k y p.2.val < 3 ^ (2 * k) := by
          rw [two_mul, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (blk_lt k y p.1.val) (blk_lt k y p.2.val)
        have h1 : T p < 3 ^ ((p.1.val + p.2.val) * k) * 3 ^ (2 * k) :=
          Nat.mul_lt_mul_of_pos_left hxy (by positivity)
        rw [← pow_add,
          show (p.1.val + p.2.val) * k + 2 * k = (p.1.val + p.2.val + 2) * k by ring] at h1
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlt))
      have hsum_lt : ∑ p ∈ Qlo, T p < ∑ _p ∈ Qlo, 3 ^ (a * k) :=
        Finset.sum_lt_sum_of_nonempty hne hterm
      rw [Finset.sum_const, smul_eq_mul] at hsum_lt
      have hcard : Qlo.card ≤ r * r := by
        have h1 : Qlo.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ Qlo)
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      have hQlt : ∑ p ∈ Qlo, T p < 3 ^ (a * k + c) :=
        calc ∑ p ∈ Qlo, T p < Qlo.card * 3 ^ (a * k) := hsum_lt
          _ ≤ (r * r) * 3 ^ (a * k) := Nat.mul_le_mul_right _ hcard
          _ ≤ 3 ^ c * 3 ^ (a * k) := Nat.mul_le_mul_right _ hrc
          _ = 3 ^ (a * k + c) := by rw [← pow_add, add_comm]
      exact wt_cap hQlt n
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact wt_cap (by positivity : (0 : ℕ) < 3 ^ (a * k + c)) n
  have hwtQhi : wt n (∑ p ∈ Qhi, T p) ≤ n - b * k := by
    have hdvd : 3 ^ (b * k) ∣ ∑ p ∈ Qhi, T p := by
      refine Finset.dvd_sum fun p hp => ?_
      have hge : b ≤ p.1.val + p.2.val := by
        have := (Finset.mem_filter.mp hp).2
        omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (Nat.mul_le_mul_right k hge)) _
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
    rw [hd, wt_shift, Nat.add_sub_cancel_left]
    exact wt_le d q
  have hwtP := wt_sym_pairs (y := y) (k := k) (n := n) P (by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega)
  change wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd1 := wt_add n ((∑ p ∈ P, T p) + ∑ p ∈ Qlo, T p) (∑ p ∈ Qhi, T p)
  have hadd2 := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Qlo, T p)
  rw [blocks_wt]
  have hsub1 : n - b * k + b * k = n := Nat.sub_add_cancel hb
  have hsub2 : (b - a) * k + a * k = b * k := by
    rw [← add_mul, Nat.sub_add_cancel hab]
  change wt n _ + (b - a) * k ≤
    n + c + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  linarith only [hadd1, hadd2, hwtP, hwtQlo, hwtQhi, hsub1, hsub2]

/-- Binary-digit (`{0, 1}`-only root) local sub-interval budget for any `r` blocks. -/
theorem local_budget_binary {r k y n a b c : ℕ} (hy : y < 3 ^ (r * k)) (hab : a ≤ b)
    (hb : b * k ≤ n) (hrc : r * r ≤ 3 ^ c) (hbin : wt2 (r * k) y = 0) :
    2 * wt n (y ^ 2) + 2 * (b - a) * k ≤
      2 * n + 2 * c + localSum (fun i : Fin r => wt k (blk k y i.val)) a b + wt (r * k) y := by
  have hbin_blk : ∀ i : Fin r, wt2 k (blk k y i.val) = 0 := by
    have hsum := blocks_wt2 r k y
    rw [hbin] at hsum
    intro i
    exact (Finset.sum_eq_zero_iff.mp hsum.symm) i (Finset.mem_univ i)
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let U_lt := Finset.univ.filter (fun p : Fin r × Fin r => p.1.val + p.2.val < b)
  let Qhi := Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1.val + p.2.val < b)
  let P := Finset.univ.filter (fun p : Fin r × Fin r =>
    a ≤ p.1.val + p.2.val + 1 ∧ p.1.val + p.2.val < b)
  let Qlo := U_lt.filter (fun p : Fin r × Fin r => ¬ a ≤ p.1.val + p.2.val + 1)
  have hP_eq : U_lt.filter (fun p : Fin r × Fin r => a ≤ p.1.val + p.2.val + 1) = P := by
    ext p
    simp only [U_lt, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hsq : y ^ 2 = ((∑ p ∈ P, T p) + ∑ p ∈ Qlo, T p) + ∑ p ∈ Qhi, T p := by
    rw [blocks_sq_eq hy]
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin r × Fin r => p.1.val + p.2.val < b) T).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not U_lt
      (fun p : Fin r × Fin r => a ≤ p.1.val + p.2.val + 1) T).symm
    rw [hP_eq] at h2
    rw [h1, h2]
  have hwtQlo : wt n (∑ p ∈ Qlo, T p) ≤ a * k + c := by
    by_cases hne : Qlo.Nonempty
    · have hterm : ∀ p ∈ Qlo, T p < 3 ^ (a * k) := by
        intro p hp
        have hlt : p.1.val + p.2.val + 2 ≤ a := by
          have := (Finset.mem_filter.mp hp).2
          omega
        have hxy : blk k y p.1.val * blk k y p.2.val < 3 ^ (2 * k) := by
          rw [two_mul, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (blk_lt k y p.1.val) (blk_lt k y p.2.val)
        have h1 : T p < 3 ^ ((p.1.val + p.2.val) * k) * 3 ^ (2 * k) :=
          Nat.mul_lt_mul_of_pos_left hxy (by positivity)
        rw [← pow_add,
          show (p.1.val + p.2.val) * k + 2 * k = (p.1.val + p.2.val + 2) * k by ring] at h1
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlt))
      have hsum_lt : ∑ p ∈ Qlo, T p < ∑ _p ∈ Qlo, 3 ^ (a * k) :=
        Finset.sum_lt_sum_of_nonempty hne hterm
      rw [Finset.sum_const, smul_eq_mul] at hsum_lt
      have hcard : Qlo.card ≤ r * r := by
        have h1 : Qlo.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ Qlo)
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      have hQlt : ∑ p ∈ Qlo, T p < 3 ^ (a * k + c) :=
        calc ∑ p ∈ Qlo, T p < Qlo.card * 3 ^ (a * k) := hsum_lt
          _ ≤ (r * r) * 3 ^ (a * k) := Nat.mul_le_mul_right _ hcard
          _ ≤ 3 ^ c * 3 ^ (a * k) := Nat.mul_le_mul_right _ hrc
          _ = 3 ^ (a * k + c) := by rw [← pow_add, add_comm]
      exact wt_cap hQlt n
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact wt_cap (by positivity : (0 : ℕ) < 3 ^ (a * k + c)) n
  have hwtQhi : wt n (∑ p ∈ Qhi, T p) ≤ n - b * k := by
    have hdvd : 3 ^ (b * k) ∣ ∑ p ∈ Qhi, T p := by
      refine Finset.dvd_sum fun p hp => ?_
      have hge : b ≤ p.1.val + p.2.val := by
        have := (Finset.mem_filter.mp hp).2
        omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (Nat.mul_le_mul_right k hge)) _
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
    rw [hd, wt_shift, Nat.add_sub_cancel_left]
    exact wt_le d q
  have hwtP := wt_sym_pairs_binary (y := y) (k := k) (n := n) P (by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega) hbin_blk
  change 2 * wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd1 := wt_add n ((∑ p ∈ P, T p) + ∑ p ∈ Qlo, T p) (∑ p ∈ Qhi, T p)
  have hadd2 := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Qlo, T p)
  rw [blocks_wt]
  have hsub1 : n - b * k + b * k = n := Nat.sub_add_cancel hb
  have hsub2 : (b - a) * k + a * k = b * k := by
    rw [← add_mul, Nat.sub_add_cancel hab]
  change 2 * wt n _ + 2 * (b - a) * k ≤
    2 * n + 2 * c + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  linarith only [hadd1, hadd2, hwtP, hwtQlo, hwtQhi, hsub1, hsub2]

/-- Aggregate diagonal weight at sum index `s` from a sparse list of `(a, b, lam)` entries. -/
def aggT (entries : List (ℕ × ℕ × ℕ)) (s : ℕ) : ℕ :=
  (entries.map (fun e => if e.1 ≤ s + 1 ∧ s < e.2.1 then e.2.2 else 0)).sum

/-- Total width-weighted gain `∑ (b - a) * lam` of a sparse interval certificate list. -/
def certD (entries : List (ℕ × ℕ × ℕ)) : ℕ :=
  (entries.map (fun e => (e.2.1 - e.1) * e.2.2)).sum

/-- Total weight `∑ lam` of a sparse interval certificate list. -/
def certW (entries : List (ℕ × ℕ × ℕ)) : ℕ :=
  (entries.map (fun e => e.2.2)).sum

/-- Cyclic 3-term symmetrization of a `(block, diagonal-sum)` coefficient table. -/
def sym3 {r : ℕ} (T : Fin r → ℕ → ℕ) (i j l : Fin r) : ℕ :=
  T i (j.val + l.val) + T j (i.val + l.val) + T l (i.val + j.val)

private theorem sym3_comm12 {r : ℕ} (T : Fin r → ℕ → ℕ) (i j l : Fin r) :
    sym3 T j i l = sym3 T i j l := by
  dsimp [sym3]
  rw [add_comm j.val i.val]
  omega

private theorem sym3_comm23 {r : ℕ} (T : Fin r → ℕ → ℕ) (i j l : Fin r) :
    sym3 T i l j = sym3 T i j l := by
  dsimp [sym3]
  rw [add_comm l.val j.val]
  omega

/-- Reducing `sym3 T i j l ≤ M_max` on all triples to ordered triples `i ≤ j ≤ l`. -/
theorem sym3_le_of_ordered {r M_max : ℕ} {T : Fin r → ℕ → ℕ}
    (hord : ∀ i j l : Fin r, i ≤ j → j ≤ l → sym3 T i j l ≤ M_max)
    (i j l : Fin r) : sym3 T i j l ≤ M_max := by
  rcases le_total i j with hij | hij
  · rcases le_total j l with hjl | hjl
    · exact hord i j l hij hjl
    · rcases le_total i l with hil | hil
      · rw [← sym3_comm23]; exact hord i l j hil hjl
      · rw [← sym3_comm23, ← sym3_comm12]; exact hord l i j hil hij
  · rcases le_total i l with hil | hil
    · rw [← sym3_comm12]; exact hord j i l hij hil
    · rcases le_total j l with hjl | hjl
      · rw [← sym3_comm12, ← sym3_comm23]; exact hord j l i hjl hil
      · rw [← sym3_comm12, ← sym3_comm23, ← sym3_comm12]; exact hord l j i hjl hij

/-- Exact expansion of a weighted list of `localSum`s into a bilinear sum over `Fin r × Fin r`. -/
theorem list_weighted_localSum {r : ℕ} (w : Fin r → ℕ) (entries : List (ℕ × ℕ × ℕ)) :
    (entries.map (fun e => e.2.2 * localSum w e.1 e.2.1)).sum =
      ∑ j : Fin r, ∑ l : Fin r, aggT entries (j.val + l.val) * (w j * w l) := by
  induction entries with
  | nil =>
    simp [aggT]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hhead : e.2.2 * localSum w e.1 e.2.1 =
        ∑ j : Fin r, ∑ l : Fin r,
          (if e.1 ≤ j.val + l.val + 1 ∧ j.val + l.val < e.2.1 then e.2.2 else 0) * (w j * w l) := by
      unfold localSum
      rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [hhead, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [aggT, List.map_cons, List.sum_cons, add_mul]

/-- Aggregating local budget inequalities along a list of `(a, b, lam)` weights. -/
theorem list_weighted_budget {r K S E : ℕ} {w : Fin r → ℕ}
    (entries : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ entries, e.1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * r)
    (hbud : ∀ a b, a ≤ b → b ≤ 2 * r → (b - a) * K ≤ localSum w a b + S + E) :
    certD entries * K ≤
      (∑ j : Fin r, ∑ l : Fin r, aggT entries (j.val + l.val) * (w j * w l)) +
        certW entries * (S + E) := by
  rw [← list_weighted_localSum]
  induction entries with
  | nil =>
    simp [certD, certW]
  | cons e es ih =>
    have he := hvalid e (by simp)
    have hrest : ∀ e' ∈ es, e'.1 ≤ e'.2.1 ∧ e'.2.1 ≤ 2 * r :=
      fun e' hmem => hvalid e' (by simp [hmem])
    have ih' := ih hrest
    have hstep := Nat.mul_le_mul_left e.2.2 (hbud e.1 e.2.1 he.1 he.2)
    have hmul : (e.2.1 - e.1) * e.2.2 * K = e.2.2 * ((e.2.1 - e.1) * K) := by ring
    dsimp only [certD, certW] at ih' ⊢
    simp only [List.map_cons, List.sum_cons, add_mul]
    nlinarith only [hstep, ih', hmul]

/-- Core degree-3 symmetrization bound for any diagonal-band table `T`. -/
theorem core_deg3_local {r M_max : ℕ} {T : Fin r → ℕ → ℕ}
    (hM : ∀ i j l : Fin r, sym3 T i j l ≤ M_max) (w : Fin r → ℕ) :
    3 * ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, T i (j.val + l.val) * (w i * w j * w l) ≤
      M_max * (∑ i : Fin r, w i) ^ 3 := by
  let F : Fin r → Fin r → Fin r → ℕ := fun i j l => T i (j.val + l.val) * (w i * w j * w l)
  have h1 : ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
      T j (i.val + l.val) * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => ?_
    dsimp [F]; ring
  have h2 : ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
      T l (i.val + j.val) * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    dsimp [F]; ring
  have h3 : 3 * ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, F i j l =
      ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, sym3 T i j l * (w i * w j * w l) := by
    have hexp : ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, sym3 T i j l * (w i * w j * w l) =
        (∑ i, ∑ j, ∑ l, F i j l) +
        (∑ i, ∑ j, ∑ l, T j (i.val + l.val) * (w i * w j * w l)) +
        (∑ i, ∑ j, ∑ l, T l (i.val + j.val) * (w i * w j * w l)) := by
      simp_rw [sym3, add_mul, Finset.sum_add_distrib]
      rfl
    rw [hexp, h1, h2]; ring
  have hS3 : (∑ i : Fin r, w i) ^ 3 =
      ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, w i * w j * w l := by
    calc (∑ i : Fin r, w i) ^ 3
        = (∑ i : Fin r, w i) * ((∑ j : Fin r, w j) * (∑ l : Fin r, w l)) := by ring
      _ = ∑ i : Fin r, w i * ((∑ j : Fin r, w j) * (∑ l : Fin r, w l)) := Finset.sum_mul ..
      _ = ∑ i : Fin r, ∑ j : Fin r, w i * (w j * ∑ l : Fin r, w l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, w i * w j * w l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
  have hbound : ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, sym3 T i j l * (w i * w j * w l) ≤
      M_max * ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r, w i * w j * w l := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hM i j l)
  change 3 * ∑ i, ∑ j, ∑ l, F i j l ≤ _
  rw [h3, hS3]
  exact hbound

/-- Master sparse-certificate optimizer for any block count `r > 0`. -/
theorem optimize_local_cert {r D_min W_max M_max K E : ℕ} (hr : 0 < r)
    {cert : Fin r → List (ℕ × ℕ × ℕ)} {T : Fin r → ℕ → ℕ} {w : Fin r → ℕ}
    (hvalid : ∀ i : Fin r, ∀ e ∈ cert i, e.1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * r)
    (hT : ∀ i : Fin r, ∀ s < 2 * r - 1, T i s = aggT (cert i) s)
    (hD : ∀ i : Fin r, D_min ≤ certD (cert i))
    (hW : ∀ i : Fin r, certW (cert i) ≤ W_max)
    (hM : ∀ i j l : Fin r, sym3 T i j l ≤ M_max)
    (hw_pos : 0 < ∑ i : Fin r, w i)
    (hbud : ∀ a b, a ≤ b → b ≤ 2 * r → (b - a) * K ≤ localSum w a b + (∑ i : Fin r, w i) + E) :
    3 * D_min * K ≤
      M_max * (∑ i : Fin r, w i) ^ 2 + 3 * W_max * (∑ i : Fin r, w i) + 3 * W_max * E := by
  set S := ∑ i : Fin r, w i
  have hrow : ∀ i : Fin r,
      w i * (D_min * K) ≤
        (∑ j : Fin r, ∑ l : Fin r, T i (j.val + l.val) * (w i * w j * w l)) +
          w i * (W_max * (S + E)) := by
    intro i
    have h1 := list_weighted_budget (cert i) (hvalid i) hbud
    have h2 : D_min * K ≤ certD (cert i) * K := Nat.mul_le_mul_right K (hD i)
    have h3 : certW (cert i) * (S + E) ≤ W_max * (S + E) := Nat.mul_le_mul_right (S + E) (hW i)
    have h4 : D_min * K ≤
        (∑ j : Fin r, ∑ l : Fin r, T i (j.val + l.val) * (w j * w l)) + W_max * (S + E) := by
      have hsum_eq :
          (∑ j : Fin r, ∑ l : Fin r, aggT (cert i) (j.val + l.val) * (w j * w l)) =
            ∑ j : Fin r, ∑ l : Fin r, T i (j.val + l.val) * (w j * w l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        have hslt : j.val + l.val < 2 * r - 1 := by omega
        rw [hT i (j.val + l.val) hslt]
      rw [hsum_eq] at h1
      omega
    have hmul := Nat.mul_le_mul_left (w i) h4
    rw [mul_add, Finset.mul_sum] at hmul
    have hpull :
        ∑ j : Fin r, w i * ∑ l : Fin r, T i (j.val + l.val) * (w j * w l) =
          ∑ j : Fin r, ∑ l : Fin r, T i (j.val + l.val) * (w i * w j * w l) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hpull] at hmul
    exact hmul
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hcore := core_deg3_local hM w
  change S * (D_min * K) ≤ _ + S * (W_max * (S + E)) at hsum
  change 3 * _ ≤ M_max * S ^ 3 at hcore
  have hmul3 : S * (3 * D_min * K) ≤
      S * (M_max * S ^ 2 + 3 * W_max * S + 3 * W_max * E) := by
    nlinarith only [hsum, hcore]
  exact Nat.le_of_mul_le_mul_left hmul3 hw_pos

/-- Generic sharp unconditional density bound from any verified `r`-block local certificate. -/
theorem dense_local_sharp {r c D_min W_max M_max L y : ℕ} (hr : 0 < r) (hrc : r * r ≤ 3 ^ c)
    {cert : Fin r → List (ℕ × ℕ × ℕ)} {T : Fin r → ℕ → ℕ}
    (hvalid : ∀ i : Fin r, ∀ e ∈ cert i, e.1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * r)
    (hT : ∀ i : Fin r, ∀ s < 2 * r - 1, T i s = aggT (cert i) s)
    (hD : ∀ i : Fin r, D_min ≤ certD (cert i))
    (hW : ∀ i : Fin r, certW (cert i) ≤ W_max)
    (hM : ∀ i j l : Fin r, sym3 T i j l ≤ M_max)
    (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L) :
    3 * D_min * L ≤
      (2 * r * M_max) * (wt ((L + 1) / 2) y) ^ 2 +
        (6 * r * W_max) * (wt ((L + 1) / 2) y) +
        6 * r * W_max * (2 * r - 1 + c) := by
  let H := (L + 1) / 2
  have hL_le_2H : L ≤ 2 * H := by dsimp [H]; omega
  have h2H_le : 2 * H ≤ L + 1 := by dsimp [H]; omega
  have hyH : y < 3 ^ H := by
    by_contra hge
    have hle : 3 ^ H ≤ y := not_lt.mp hge
    have hsq : 3 ^ (2 * H) ≤ y ^ 2 := by
      have : (3 ^ H) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
      rwa [← pow_mul, mul_comm H 2] at this
    have hpow : 3 ^ L ≤ 3 ^ (2 * H) := Nat.pow_le_pow_right (by decide) hL_le_2H
    omega
  by_cases hL0 : L = 0
  · subst hL0; simp
  have ht_pos : 0 < wt H y := by
    by_contra h0
    have hw0 : wt H y = 0 := by omega
    have hsq := wt_sq L H y hyH
    rw [hw0, hdense] at hsq
    simp at hsq
    omega
  let k := (H + (r - 1)) / r
  have hH_le : H ≤ r * k := by
    dsimp [k]
    have hdiv := Nat.div_add_mod (H + (r - 1)) r
    have hmod := Nat.mod_lt (H + (r - 1)) hr
    omega
  have hrk_le : r * k ≤ H + (r - 1) := by
    dsimp [k]
    exact Nat.mul_div_le (H + (r - 1)) r
  have hyr : y < 3 ^ (r * k) :=
    hyH.trans_le (Nat.pow_le_pow_right (by decide) hH_le)
  have hwt_eq : wt (r * k) y = wt H y :=
    le_antisymm (wt_trim hyH (r * k)) (wt_mono hH_le y)
  let w : Fin r → ℕ := fun i => wt k (blk k y i.val)
  have hS_eq : ∑ i : Fin r, w i = wt H y := by
    rw [← hwt_eq, blocks_wt]
  have h2rk_eq : 2 * r * k = 2 * (r * k) := by ring
  have hL_le_2rk : L ≤ 2 * r * k := by omega
  have h2rk_le : 2 * r * k ≤ L + (2 * r - 1) := by omega
  have hwt2rk : L ≤ wt (2 * r * k) (y ^ 2) := hdense ▸ wt_mono hL_le_2rk (y ^ 2)
  have hbud : ∀ a b, a ≤ b → b ≤ 2 * r →
      (b - a) * k ≤ localSum w a b + (∑ i : Fin r, w i) + (2 * r - 1 + c) := by
    intro a b hab hb
    have hl := local_budget (r := r) (k := k) (y := y) (n := 2 * r * k) (a := a) (b := b) (c := c)
      hyr hab (Nat.mul_le_mul_right k hb) hrc
    rw [hwt_eq, ← hS_eq] at hl
    change wt (2 * r * k) (y ^ 2) + (b - a) * k ≤
      2 * r * k + c + localSum w a b + ∑ i : Fin r, w i at hl
    omega
  have hopt := optimize_local_cert hr hvalid hT hD hW hM (by rw [hS_eq]; exact ht_pos) hbud
  rw [hS_eq] at hopt
  have h1 : 3 * D_min * L ≤ (2 * r) * (3 * D_min * k) := by
    have : L ≤ (2 * r) * k := by omega
    calc 3 * D_min * L ≤ 3 * D_min * ((2 * r) * k) := Nat.mul_le_mul_left _ this
      _ = (2 * r) * (3 * D_min * k) := by ring
  have h2 := Nat.mul_le_mul_left (2 * r) hopt
  have hfin := h1.trans h2
  dsimp only [H] at hfin
  nlinarith only [hfin]

/-- Generic binary-digit (`{0, 1}`-only root) sharp bound from any verified `r`-block local
certificate, doubling the leading density ratio. -/
theorem dense_local_binary_sharp {r c D_min W_max M_max L y : ℕ} (hr : 0 < r) (hrc : r * r ≤ 3 ^ c)
    {cert : Fin r → List (ℕ × ℕ × ℕ)} {T : Fin r → ℕ → ℕ}
    (hvalid : ∀ i : Fin r, ∀ e ∈ cert i, e.1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * r)
    (hT : ∀ i : Fin r, ∀ s < 2 * r - 1, T i s = aggT (cert i) s)
    (hD : ∀ i : Fin r, D_min ≤ certD (cert i))
    (hW : ∀ i : Fin r, certW (cert i) ≤ W_max)
    (hM : ∀ i j l : Fin r, sym3 T i j l ≤ M_max)
    (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L)
    (hbin : wt2 ((L + 1) / 2) y = 0) :
    6 * D_min * L ≤
      (2 * r * M_max) * (wt ((L + 1) / 2) y) ^ 2 +
        (6 * r * W_max) * (wt ((L + 1) / 2) y) +
        12 * r * W_max * (2 * r - 1 + c) := by
  let H := (L + 1) / 2
  have hL_le_2H : L ≤ 2 * H := by dsimp [H]; omega
  have h2H_le : 2 * H ≤ L + 1 := by dsimp [H]; omega
  have hyH : y < 3 ^ H := by
    by_contra hge
    have hle : 3 ^ H ≤ y := not_lt.mp hge
    have hsq : 3 ^ (2 * H) ≤ y ^ 2 := by
      have : (3 ^ H) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
      rwa [← pow_mul, mul_comm H 2] at this
    have hpow : 3 ^ L ≤ 3 ^ (2 * H) := Nat.pow_le_pow_right (by decide) hL_le_2H
    omega
  by_cases hL0 : L = 0
  · subst hL0; simp
  have ht_pos : 0 < wt H y := by
    by_contra h0
    have hw0 : wt H y = 0 := by omega
    have hsq := wt_sq L H y hyH
    rw [hw0, hdense] at hsq
    simp at hsq
    omega
  let k := (H + (r - 1)) / r
  have hH_le : H ≤ r * k := by
    dsimp [k]
    have hdiv := Nat.div_add_mod (H + (r - 1)) r
    have hmod := Nat.mod_lt (H + (r - 1)) hr
    omega
  have hrk_le : r * k ≤ H + (r - 1) := by
    dsimp [k]
    exact Nat.mul_div_le (H + (r - 1)) r
  have hyr : y < 3 ^ (r * k) :=
    hyH.trans_le (Nat.pow_le_pow_right (by decide) hH_le)
  have hwt_eq : wt (r * k) y = wt H y :=
    le_antisymm (wt_trim hyH (r * k)) (wt_mono hH_le y)
  have hbinr : wt2 (r * k) y = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hH_le
    rw [hd, wt2_split, Nat.div_eq_of_lt hyH, wt2_zero, add_zero]
    exact hbin
  let w : Fin r → ℕ := fun i => wt k (blk k y i.val)
  have hS_eq : ∑ i : Fin r, w i = wt H y := by
    rw [← hwt_eq, blocks_wt]
  have h2rk_eq : 2 * r * k = 2 * (r * k) := by ring
  have hL_le_2rk : L ≤ 2 * r * k := by omega
  have h2rk_le : 2 * r * k ≤ L + (2 * r - 1) := by omega
  have hwt2rk : L ≤ wt (2 * r * k) (y ^ 2) := hdense ▸ wt_mono hL_le_2rk (y ^ 2)
  have hbud : ∀ a b, a ≤ b → b ≤ 2 * r →
      (b - a) * (2 * k) ≤ localSum w a b + (∑ i : Fin r, w i) + 2 * (2 * r - 1 + c) := by
    intro a b hab hb
    have hl := local_budget_binary (r := r) (k := k) (y := y) (n := 2 * r * k) (a := a) (b := b)
      (c := c) hyr hab (Nat.mul_le_mul_right k hb) hrc hbinr
    rw [hwt_eq, ← hS_eq] at hl
    change 2 * wt (2 * r * k) (y ^ 2) + 2 * (b - a) * k ≤
      2 * (2 * r * k) + 2 * c + localSum w a b + ∑ i : Fin r, w i at hl
    have hrew : (b - a) * (2 * k) = 2 * (b - a) * k := by ring
    omega
  have hopt := optimize_local_cert hr hvalid hT hD hW hM (by rw [hS_eq]; exact ht_pos) hbud
  rw [hS_eq] at hopt
  have h1 : 6 * D_min * L ≤ (2 * r) * (3 * D_min * (2 * k)) := by
    have : L ≤ (2 * r) * k := by omega
    calc 6 * D_min * L ≤ 6 * D_min * ((2 * r) * k) := Nat.mul_le_mul_left _ this
      _ = (2 * r) * (3 * D_min * (2 * k)) := by ring
  have h2 := Nat.mul_le_mul_left (2 * r) hopt
  have hfin := h1.trans h2
  dsimp only [H] at hfin
  nlinarith only [hfin]

end LocalBlocks
