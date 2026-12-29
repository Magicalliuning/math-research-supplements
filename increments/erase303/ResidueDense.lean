import DenseImage
/-!
# Quantitative polynomial-denominator density in every residue class `m mod 10^d`

Strengthens both `Residue.lean` (which shows every positive residue `m < 10^d` occurs
at least once) and `DenseImage.lean` (`|A(n)| ≫ 10^n / n`):

* `attainedModCount n d m`: number of attained values `1 ≤ x < 10^n` of OEIS A303462
  satisfying `x % 10^d = m` (including `m = 0`).
* `bernoulli_pow_two`: pure `ℕ` bound `2 * (M - 1)^M ≤ M^M` for `M ≥ 2`.
* `goodHeads_lower_bound`: for any target length-`s` forced word `wf`, subtracting the
  `(10^s - 1)^t` avoiding words from `DenseImage.longHeads_lower_bound` leaves at least
  `10^k / (100 * (4*n + 1))` words `u ∈ longHeads n k` containing `wf` within their last
  `s * t` positions before `k - 1`.
* `residue_class_dense_explicit`: for every `d ≥ 1`, `m < 10^d`, and `n ≥ 11` with
  `s * t + 3 ≤ (n + 1) / 2` (where `s = (d + 1) / 2`, `p = 4*n + 1`,
  `t = 4 * 10^s * (Nat.log 10 (200 * p) + 1)`),
  `9 * 10^n ≤ 200000 * p * 10^(2 * s * t) * attainedModCount n d m`,
  where `10^(2 * s * t) ≤ (2000 * p)^(8 * s * 10^s)`.
* `residue_class_dense_poly`: for every `d ≥ 1` and `m < 10^d`, there exist explicit
  constants `C, E, N₀` depending only on `d` such that for all `n ≥ N₀`,
  `10^n ≤ C * n^E * attainedModCount n d m`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Number of positive attained values `< 10^n` congruent to `m` modulo `10^d`. -/
def attainedModCount (n d m : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun x =>
    1 ≤ x ∧ x % 10 ^ d = m ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card

/-! ## Elementary digit-matching and Bernoulli bounds -/

private theorem mod_pow_ten_eq_of_digits {d x m : ℕ}
    (h : ∀ t < d, (x / 10 ^ t) % 10 = (m / 10 ^ t) % 10) :
    x % 10 ^ d = m % 10 ^ d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    have hlow : x % 10 ^ d = m % 10 ^ d := ih (fun t ht => h t (by omega))
    have htop : (x / 10 ^ d) % 10 = (m / 10 ^ d) % 10 := h d (Nat.lt_succ_self d)
    have hdecomp (y : ℕ) : y % 10 ^ (d + 1) = y % 10 ^ d + 10 ^ d * ((y / 10 ^ d) % 10) := by
      have h1 : y = y % 10 ^ d + 10 ^ d * (y / 10 ^ d) := (Nat.mod_add_div y (10 ^ d)).symm
      have h2 : y / 10 ^ d = (y / 10 ^ d) % 10 + 10 * (y / 10 ^ d / 10) :=
        (Nat.mod_add_div (y / 10 ^ d) 10).symm
      have h3 : y = (y % 10 ^ d + 10 ^ d * ((y / 10 ^ d) % 10)) +
          10 ^ (d + 1) * (y / 10 ^ d / 10) := by
        rw [pow_succ']
        calc y = y % 10 ^ d + 10 ^ d * (y / 10 ^ d) := h1
          _ = y % 10 ^ d + 10 ^ d * ((y / 10 ^ d) % 10 + 10 * (y / 10 ^ d / 10)) := by rw [← h2]
          _ = (y % 10 ^ d + 10 ^ d * ((y / 10 ^ d) % 10)) +
              (10 * 10 ^ d) * (y / 10 ^ d / 10) := by ring
      have hlt : y % 10 ^ d + 10 ^ d * ((y / 10 ^ d) % 10) < 10 ^ (d + 1) := by
        have ha : y % 10 ^ d < 10 ^ d := Nat.mod_lt y (by positivity)
        have hb : (y / 10 ^ d) % 10 + 1 ≤ 10 := Nat.mod_lt _ (by decide)
        have hmul := Nat.mul_le_mul_left (10 ^ d) hb
        rw [Nat.mul_add, mul_one, ← pow_succ] at hmul
        omega
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hdecomp x, hdecomp m, hlow, htop]

private theorem digits_getElem_eq (t : ℕ) :
    ∀ x : ℕ, (ht : t < (Nat.digits 10 x).length) → (Nat.digits 10 x)[t] = (x / 10 ^ t) % 10 := by
  induction t with
  | zero =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    have hdef := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)
    simp [hdef]
  | succ t ih =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    have hdef := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)
    have ht' : t < (Nat.digits 10 (x / 10)).length := by
      rw [hdef, List.length_cons] at ht; omega
    have hstep : (Nat.digits 10 x)[t + 1] = (Nat.digits 10 (x / 10))[t] := by
      simp only [hdef, List.getElem_cons_succ]
    rw [hstep, ih (x / 10) ht', Nat.div_div_eq_div_mul, ← pow_succ']

private theorem word_getD_from_right {x t : ℕ} (ht : t < (word x).length) :
    (word x).getD ((word x).length - 1 - t) 0 = (x / 10 ^ t) % 10 := by
  have hlen : (Nat.digits 10 x).length = (word x).length := by
    simp [word]
  have hget : (word x).getD ((word x).length - 1 - t) 0 = (Nat.digits 10 x).getD t 0 := by
    unfold word at ht ⊢
    rw [List.length_reverse] at ht ⊢
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ht,
      List.getElem_reverse]
    congr 1; omega
  rw [hget, List.getD_eq_getElem _ _ (by omega)]
  exact digits_getElem_eq t x (by omega)

private theorem succ_pow_ge_mul (a k : ℕ) : a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [pow_succ (a + 1), pow_succ a]
      have h1 : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) ih
      have h2 : a ^ (k + 1) * a + (k + 2) * a ^ (k + 1) ≤
          (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
        rw [pow_succ a k]
        nlinarith [Nat.zero_le (a ^ k)]
      exact h2.trans h1

/-- Pure `ℕ` Bernoulli bound: `2 * (M - 1) ^ M ≤ M ^ M` for every `M ≥ 2`. -/
theorem bernoulli_pow_two {M : ℕ} (hM : 2 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  have h1 := succ_pow_ge_mul (M - 1) M
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h1
  have h2 : (M - 1) ^ M ≤ M * (M - 1) ^ (M - 1) := by
    calc (M - 1) ^ M = (M - 1) ^ ((M - 1) + 1) := by congr 1; omega
      _ = (M - 1) * (M - 1) ^ (M - 1) := pow_succ' _ _
      _ ≤ M * (M - 1) ^ (M - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Pure `ℕ` base-10 exponential decay: `10 ^ L * (M - 1) ^ (4 * M * L) ≤ M ^ (4 * M * L)`. -/
theorem bernoulli_pow_ten {M : ℕ} (hM : 2 ≤ M) (L : ℕ) :
    10 ^ L * (M - 1) ^ (4 * M * L) ≤ M ^ (4 * M * L) := by
  have h2 : 2 * (M - 1) ^ M ≤ M ^ M := bernoulli_pow_two hM
  have h16 : 10 * (M - 1) ^ (4 * M) ≤ M ^ (4 * M) := by
    have h4 : (2 * (M - 1) ^ M) ^ 4 ≤ (M ^ M) ^ 4 := Nat.pow_le_pow_left h2 4
    rw [mul_pow, ← pow_mul, ← pow_mul] at h4
    have : 10 ≤ 2 ^ 4 := by decide
    have hmul : 10 * (M - 1) ^ (M * 4) ≤ 2 ^ 4 * (M - 1) ^ (M * 4) :=
      Nat.mul_le_mul_right _ this
    rw [show 4 * M = M * 4 by ring]
    exact hmul.trans h4
  have hL : (10 * (M - 1) ^ (4 * M)) ^ L ≤ (M ^ (4 * M)) ^ L := Nat.pow_le_pow_left h16 L
  rw [mul_pow, ← pow_mul, ← pow_mul] at hL
  exact hL

/-! ## Counting words avoiding a fixed pattern in disjoint tail blocks -/

private theorem block_idx_lt {k s t : ℕ} (hfit : s * t + 1 ≤ k) (b : Fin t) (j : Fin s) :
    k - 1 - s * t + s * b.val + j.val < k := by
  have hmul : s * (b.val + 1) ≤ s * t := Nat.mul_le_mul_left s b.isLt
  rw [Nat.mul_add, mul_one] at hmul
  have := j.isLt; omega

private theorem card_avoid_disjoint_blocks {k s t : ℕ} (hs : 1 ≤ s) (hfit : s * t + 1 ≤ k)
    (wf : Fin s → Fin 10) :
    (Finset.univ.filter fun u : Fin k → Fin 10 =>
      ∀ b : Fin t, ∃ j : Fin s,
        u ⟨k - 1 - s * t + s * b.val + j.val, block_idx_lt hfit b j⟩ ≠ wf j).card ≤
    (10 ^ s - 1) ^ t * 10 ^ (k - s * t) := by
  let start := k - 1 - s * t
  let bad : Finset (Fin k → Fin 10) := Finset.univ.filter fun u =>
    ∀ b : Fin t, ∃ j : Fin s,
      u ⟨start + s * b.val + j.val, block_idx_lt hfit b j⟩ ≠ wf j
  let nonWf : Finset (Fin s → Fin 10) := Finset.univ.erase wf
  have hnonWf_card : nonWf.card = 10 ^ s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ wf), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  let remIdx : Finset (Fin k) := Finset.univ.filter fun i =>
    i.val < start ∨ start + s * t ≤ i.val
  have hrem_card : remIdx.card = k - s * t := by
    have hcomp : (Finset.univ.filter fun i : Fin k => start ≤ i.val ∧ i.val < start + s * t).card =
        s * t := by
      let S := Finset.univ.filter fun i : Fin k => start ≤ i.val ∧ i.val < start + s * t
      have h1 : S.card ≤ (Finset.range (s * t)).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin k => i.val - start)
        · intro i hi
          have hm := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro i₁ h1 i₂ h2 heq
          have m1 := (Finset.mem_filter.mp h1).2
          have m2 := (Finset.mem_filter.mp h2).2
          dsimp only at heq
          exact Fin.ext (by omega)
      have h2 : (Finset.range (s * t)).card ≤ S.card := by
        apply Finset.card_le_card_of_injOn
          (fun m => if hm : start + m < k then (⟨start + m, hm⟩ : Fin k) else ⟨0, by omega⟩)
        · intro m hm
          have hmlt := Finset.mem_range.mp hm
          have hlt : start + m < k := by dsimp [start]; omega
          dsimp only; rw [dif_pos hlt]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
        · intro m₁ h1 m₂ h2 heq
          have l1 : start + m₁ < k := by have := Finset.mem_range.mp h1; dsimp [start]; omega
          have l2 : start + m₂ < k := by have := Finset.mem_range.mp h2; dsimp [start]; omega
          dsimp only at heq; rw [dif_pos l1, dif_pos l2] at heq
          have := congrArg Fin.val heq
          dsimp only at this; omega
      simpa only [Finset.card_range] using le_antisymm h1 h2
    have hdisj : Disjoint remIdx
        (Finset.univ.filter fun i : Fin k => start ≤ i.val ∧ i.val < start + s * t) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : remIdx ∪
        (Finset.univ.filter fun i : Fin k => start ≤ i.val ∧ i.val < start + s * t) =
        Finset.univ := by
      ext i; simp only [remIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : i.val < start
      · left; left; exact h1
      · by_cases h2 : start + s * t ≤ i.val
        · left; right; exact h2
        · right; exact ⟨by omega, by omega⟩
    have hsum : remIdx.card + s * t = k := by
      rw [← hcomp, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let target : Finset ((Fin t → Fin s → Fin 10) × (remIdx → Fin 10)) :=
    (Fintype.piFinset fun _ : Fin t => nonWf) ×ˢ Finset.univ
  have htarget_card : target.card = (10 ^ s - 1) ^ t * 10 ^ (k - s * t) := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hnonWf_card, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      hrem_card, Fintype.card_fin]
  rw [← htarget_card]
  apply Finset.card_le_card_of_injOn (fun u =>
    (fun b j => u ⟨start + s * b.val + j.val, block_idx_lt hfit b j⟩,
     fun i => u i.val))
  · intro u hu
    have hbu := (Finset.mem_filter.mp hu).2
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_, Finset.mem_univ _⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    obtain ⟨j, hj⟩ := hbu b
    exact hj (congrFun heq j)
  · intro u₁ _ u₂ _ heq
    have hblks := (Prod.mk.inj heq).1
    have hrem := (Prod.mk.inj heq).2
    funext i
    by_cases hmid : start ≤ i.val ∧ i.val < start + s * t
    · let b : Fin t := ⟨(i.val - start) / s, (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm]; omega)⟩
      let j : Fin s := ⟨(i.val - start) % s, Nat.mod_lt _ hs⟩
      have hidx : (⟨start + s * b.val + j.val, block_idx_lt hfit b j⟩ : Fin k) = i := by
        apply Fin.ext
        dsimp [b, j]
        have := Nat.div_add_mod (i.val - start) s
        omega
      have hbj := congrFun (congrFun hblks b) j
      simpa only [hidx] using hbj
    · have hi : i ∈ remIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact congrFun hrem ⟨i, hi⟩

/-! ## Quantitative residue-class density theorem -/

/-- The length-`s` forced subword (`s = (d+1)/2`) needed at even absolute positions
to match `m mod 10^d` at an odd absolute endpoint. -/
def forcedSuffixWord (d m : ℕ) : Fin ((d + 1) / 2) → Fin 10 :=
  fun j => ⟨(m / 10 ^ (2 * ((d + 1) / 2 - 1 - j.val))) % 10, Nat.mod_lt _ (by decide)⟩

/-- Explicit quantitative lower bound on `attainedModCount n d m` for every `d ≥ 1`,
every `m < 10^d`, and every `n ≥ 11` large enough that `s * t + 3 ≤ (n + 1) / 2`. -/
theorem residue_class_dense_explicit {n d m : ℕ} (hn : 11 ≤ n) (hd : 1 ≤ d) (hm : m < 10 ^ d)
    (hroom :
      let s := (d + 1) / 2
      let p := 4 * n + 1
      let t := 4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)
      s * t + 3 ≤ (n + 1) / 2) :
    let s := (d + 1) / 2
    let p := 4 * n + 1
    let t := 4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)
    9 * 10 ^ n ≤ 200000 * p * 10 ^ (2 * s * t) * attainedModCount n d m := by
  intro s p t
  let k := (n + 1) / 2
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hroom' : s * t + 3 ≤ k := hroom
  let wf : Fin s → Fin 10 := forcedSuffixWord d m
  let start := k - 1 - s * t
  have hstart_ge2 : 2 ≤ start := by dsimp [start]; omega
  have hfit : s * t + 1 ≤ k := by omega
  let goodHeads : Finset (Fin k → Fin 10) :=
    (longHeads n k).filter fun u =>
      ∃ o : ℕ, start ≤ o ∧ o + s ≤ k - 1 ∧
        ∀ j : Fin s, (hj : o + j.val < k) → u ⟨o + j.val, hj⟩ = wf j
  -- Step 1: Lower bound `|goodHeads| ≥ 10^k / (100 * p)` by subtracting avoiding words.
  have hgood_lb : 10 ^ k ≤ 100 * p * goodHeads.card := by
    have hlh : 10 ^ k ≤ 58 * p * (longHeads n k).card := longHeads_lower_bound hn
    let avoid : Finset (Fin k → Fin 10) := Finset.univ.filter fun u =>
      ∀ b : Fin t, ∃ j : Fin s,
        u ⟨start + s * b.val + j.val, block_idx_lt hfit b j⟩ ≠ wf j
    have hsplit : longHeads n k ⊆ goodHeads ∪ avoid := by
      intro u hu
      by_cases hex : ∃ b : Fin t, ∀ j : Fin s,
          u ⟨start + s * b.val + j.val, block_idx_lt hfit b j⟩ = wf j
      · obtain ⟨b, hb⟩ := hex
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hu, start + s * b.val, by omega, ?_, ?_⟩
        · have hblt := b.isLt
          have hmul : s * (b.val + 1) ≤ s * t := Nat.mul_le_mul_left s hblt
          rw [Nat.mul_add, mul_one] at hmul
          dsimp [start]; omega
        · intro j hj
          exact hb j
      · apply Finset.mem_union_right
        push Not at hex
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hcard_le : (longHeads n k).card ≤ goodHeads.card + avoid.card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have havoid_le : avoid.card ≤ (10 ^ s - 1) ^ t * 10 ^ (k - s * t) :=
      card_avoid_disjoint_blocks hs_pos (by omega) wf
    have hM2 : 2 ≤ 10 ^ s := by
      calc 2 ≤ 10 ^ 1 := by decide
        _ ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) hs_pos
    let L := Nat.log 10 (200 * p) + 1
    have h10L : 200 * p < 10 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (200 * p)
    have hbern : 10 ^ L * (10 ^ s - 1) ^ t ≤ (10 ^ s) ^ t := by
      dsimp [t, L]
      exact bernoulli_pow_ten hM2 (Nat.log 10 (200 * p) + 1)
    have havoid_200p : 200 * p * avoid.card ≤ 10 ^ k := by
      calc 200 * p * avoid.card
          ≤ 10 ^ L * avoid.card := Nat.mul_le_mul_right _ h10L.le
        _ ≤ 10 ^ L * ((10 ^ s - 1) ^ t * 10 ^ (k - s * t)) := Nat.mul_le_mul_left _ havoid_le
        _ = (10 ^ L * (10 ^ s - 1) ^ t) * 10 ^ (k - s * t) := by ring
        _ ≤ (10 ^ s) ^ t * 10 ^ (k - s * t) := Nat.mul_le_mul_right _ hbern
        _ = 10 ^ (s * t + (k - s * t)) := by rw [← pow_mul, ← pow_add]
        _ = 10 ^ k := by rw [Nat.add_sub_of_le (by omega : s * t ≤ k)]
    have h1 : 200 * 10 ^ k ≤ 200 * (58 * p * (goodHeads.card + avoid.card)) :=
      Nat.mul_le_mul_left 200 (hlh.trans (Nat.mul_le_mul_left (58 * p) hcard_le))
    have h2 : 58 * (200 * p * avoid.card) ≤ 58 * 10 ^ k := Nat.mul_le_mul_left 58 havoid_200p
    have h3 : 142 * 10 ^ k ≤ 11600 * p * goodHeads.card := by nlinarith
    nlinarith
  -- Step 2: For each `u ∈ goodHeads`, charge `≥ 9 * 10 ^ (start - 2)` attained values `< 10^n`
  -- congruent to `m mod 10^d`.
  let Amod : Finset ℕ := (Finset.range (10 ^ n)).filter fun x =>
    1 ≤ x ∧ x % 10 ^ d = m ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  let chargeSet (u : Fin k → Fin 10) : Finset ℕ :=
    Amod.filter fun x =>
      ∃ o : ℕ, start ≤ o ∧ o + s ≤ k - 1 ∧
      ∃ par : Fin 2,
        (word x).length = par.val + 2 * (o + s - 1) + 1 ∧
        ∀ j : Fin k, j.val < o + s →
          (word x).getD (par.val + 2 * j.val) 0 = (u j).val
  have hcharge_ge (u : Fin k → Fin 10) (hu : u ∈ goodHeads) :
      9 * 10 ^ (start - 2) ≤ (chargeSet u).card := by
    have hmem := Finset.mem_filter.mp hu
    obtain ⟨pm, hpmlen, hpmu⟩ := (Finset.mem_filter.mp hmem.1).2
    obtain ⟨o, ho_lo, ho_hi, howf⟩ := hmem.2
    let par := cut pm % 2
    have hpar_lt : par < 2 := Nat.mod_lt _ (by decide)
    have hpar_mod : par % 2 = par := Nat.mod_eq_of_lt hpar_lt
    let r := par + 2 * (o + s - 1) + 1
    have hr_odd : (cut pm + r) % 2 = 1 := by dsimp [r, par]; omega
    have hr_le_n : r ≤ n := by dsimp [r, k] at *; omega
    have hr_lt : r < (W pm).length := hr_le_n.trans_lt hpmlen
    have hd_le_2s : d ≤ 2 * s := by dsimp [s]; omega
    have hrd_ge : 2 * o - 1 ≤ r - d := by dsimp [r]; omega
    have hfree_sep : ∀ q : ℕ, q < start - 1 → freePos par q < r - d := by
      intro q hq
      unfold freePos
      have : q + 2 ≤ o := by omega
      omega
    -- Paint forced digits from `W pm`, odd-offset suffix digits of `m` in `[r - d, r)`,
    -- and `start - 1` arbitrary free digits (first nonzero) strictly before `r - d`.
    let assign (d0 : Fin 9) (g : Fin (start - 2) → Fin 10) (j : ℕ) : ℕ :=
      if (cut pm + j) % 2 = 0 then (W pm).getD j 0
      else if j ≥ r - d ∧ j < r then (m / 10 ^ (r - 1 - j)) % 10
      else if j / 2 = 0 then d0.val + 1
      else if h : j / 2 - 1 < start - 2 then (g ⟨j / 2 - 1, h⟩).val
      else 1
    have ex (z : Fin 9 × (Fin (start - 2) → Fin 10)) :
        ∃ x ∈ chargeSet u,
          (word x).getD (freePos par 0) 0 = z.1.val + 1 ∧
          ∀ q : Fin (start - 2), (word x).getD (freePos par (q.val + 1)) 0 = (z.2 q).val := by
      have hsup : Supports 0 (assign z.1 z.2) := by
        constructor
        · intro j; unfold assign
          split; · exact word_bound _ _
          split; · exact Nat.mod_lt _ (by decide)
          split; · omega
          split; · exact Fin.isLt _
          · decide
        · intro _; unfold assign
          split
          · exact lead (step pm).1.1
          · split
            · omega
            · simp
      obtain ⟨x, hxpos, lx, wx⟩ := large_word (assign z.1 z.2) hsup (r - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at lx wx
      have hfits : Fits (stream pm) x := by
        apply compatible (lx.trans_lt hr_lt)
        · rw [lx]; intro j hj he; rw [wx j hj]; dsimp only [assign]; rw [if_pos he]
        · rw [lx]; intro he; omega
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp
        (earlier hxpos hfits (shorter (lx.trans_lt hr_lt)))
      have hm_eq : a (i + 1) = x := by
        have eq := terms_getD_eq_a (n := i + 1) (N := pm) (by omega)
          (by rw [terms_length] at hi; omega)
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
        exact eq.symm
      have hx_lt : x < 10 ^ n := by
        have h1 : x < 10 ^ (word x).length := by
          simpa [word, List.length_reverse] using
            Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      -- Verify `x % 10^d = m` by matching all `d` low base-10 digits.
      have hx_mod : x % 10 ^ d = m := by
        rw [← Nat.mod_eq_of_lt hm]
        apply mod_pow_ten_eq_of_digits
        intro tv htv
        have htv_lt : tv < (word x).length := by omega
        rw [← word_getD_from_right htv_lt, lx]
        have hj_lt : r - 1 - tv < r := by omega
        rw [wx (r - 1 - tv) hj_lt]
        unfold assign
        by_cases hev : (cut pm + (r - 1 - tv)) % 2 = 0
        · rw [if_pos hev]
          have htv_even : tv % 2 = 0 := by omega
          let a0 := tv / 2
          have ha0_lt : a0 < s := by dsimp [a0]; omega
          have hidx_eq : r - 1 - tv = par + 2 * (o + (s - 1 - a0)) := by
            dsimp [r, a0]; omega
          rw [hidx_eq, ← digit pm (par + 2 * (o + (s - 1 - a0))) (by dsimp [r, a0]; omega)]
          have h2hd : 2 * (headAt pm + (o + (s - 1 - a0))) =
              cut pm + (par + 2 * (o + (s - 1 - a0))) := by
            unfold headAt; dsimp [par]; omega
          rw [← h2hd, copied]
          have hlt_k : o + (s - 1 - a0) < k := by omega
          have hpm' := hpmu ⟨o + (s - 1 - a0), hlt_k⟩
          have howf' := howf ⟨s - 1 - a0, by omega⟩ hlt_k
          have hval : D (headAt pm + (o + (s - 1 - a0))) =
              (wf ⟨s - 1 - a0, by omega⟩).val := by
            rw [hpm']; exact congrArg Fin.val howf'
          rw [hval]
          dsimp [wf, forcedSuffixWord]
          have hexp : 2 * ((d + 1) / 2 - 1 - (s - 1 - a0)) = tv := by
            dsimp [s, a0]; omega
          rw [hexp]
        · rw [if_neg hev, if_pos (by omega : r - 1 - tv ≥ r - d ∧ r - 1 - tv < r)]
          have : r - 1 - (r - 1 - tv) = tv := by omega
          rw [this]
      refine ⟨x, ?_, ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hxpos, hx_mod, i + 1, by omega, hm_eq⟩,
           o, ho_lo, ho_hi, ⟨par, hpar_lt⟩, lx, ?_⟩
        intro j hjl
        have hlt_r : par + 2 * j.val < r := by dsimp [r]; omega
        have hev : (cut pm + (par + 2 * j.val)) % 2 = 0 := by dsimp [par]; omega
        rw [wx _ hlt_r]; dsimp only [assign]; rw [if_pos hev, ← digit pm (par + 2 * j.val) (by omega)]
        have h2hd : 2 * (headAt pm + j.val) = cut pm + (par + 2 * j.val) := by
          unfold headAt; dsimp [par]; omega
        rw [← h2hd, copied]
        exact hpmu j
      · have hp0_lt : freePos par 0 < r - d := hfree_sep 0 (by omega)
        have hp0_odd : (cut pm + freePos par 0) % 2 ≠ 0 := by
          have hp_eq : cut pm % 2 = par := rfl
          have := freePos_parity par 0; omega
        rw [wx _ (by omega : freePos par 0 < r)]; dsimp only [assign]
        rw [if_neg hp0_odd, if_neg (by omega), if_pos (by unfold freePos; omega)]
      · intro q
        have hql : freePos par (q.val + 1) < r - d := hfree_sep (q.val + 1) (by have := q.isLt; omega)
        have hqo : (cut pm + freePos par (q.val + 1)) % 2 ≠ 0 := by
          have hp_eq : cut pm % 2 = par := rfl
          have := freePos_parity par (q.val + 1); omega
        have hd_ne : freePos par (q.val + 1) / 2 ≠ 0 := by unfold freePos; omega
        have hdiv : freePos par (q.val + 1) / 2 - 1 = q.val := by unfold freePos; omega
        rw [wx _ (by omega : freePos par (q.val + 1) < r)]; dsimp only [assign]
        rw [if_neg hqo, if_neg (by omega), if_neg hd_ne]
        simp only [hdiv, dif_pos q.isLt]
    let pick (z : Fin 9 × (Fin (start - 2) → Fin 10)) : ℕ := Classical.choose (ex z)
    have hspec (z) := Classical.choose_spec (ex z)
    have hcard : (Finset.univ : Finset (Fin 9 × (Fin (start - 2) → Fin 10))).card ≤
        (chargeSet u).card := by
      apply Finset.card_le_card_of_injOn pick
      · intro z _; exact (hspec z).1
      · intro z₁ _ z₂ _ heq
        have h1 := hspec z₁; have h2 := hspec z₂
        dsimp only [pick] at heq
        rw [heq] at h1
        apply Prod.ext
        · apply Fin.ext; have := h1.2.1.symm.trans h2.2.1; omega
        · funext q; apply Fin.ext; exact (h1.2.2 q).symm.trans (h2.2.2 q)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hcard
  -- Step 3: Each `x ∈ Amod` is charged by at most `2 * 10^(s * t)` words `u ∈ goodHeads`.
  have hper_x (x : ℕ) : (goodHeads.filter fun u => x ∈ chargeSet u).card ≤ 2 * 10 ^ (s * t) := by
    let F := goodHeads.filter fun u => x ∈ chargeSet u
    have hcard : F.card ≤
        ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin (s * t) → Fin 10))).card := by
      apply Finset.card_le_card_of_injOn (fun u =>
        if hx : x ∈ chargeSet u then
          let o := Classical.choose (Finset.mem_filter.mp hx).2
          let ho := Classical.choose_spec (Finset.mem_filter.mp hx).2
          let par := Classical.choose ho.2.2
          (par, fun j : Fin (s * t) =>
            if hj : o + s + j.val < k then u ⟨o + s + j.val, hj⟩ else 0)
        else (0, fun _ => 0))
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        have hx1 : x ∈ chargeSet u₁ := (Finset.mem_filter.mp hu₁).2
        have hx2 : x ∈ chargeSet u₂ := (Finset.mem_filter.mp hu₂).2
        simp only [dif_pos hx1, dif_pos hx2] at heq
        let o₁ := Classical.choose (Finset.mem_filter.mp hx1).2
        have ho1 := Classical.choose_spec (Finset.mem_filter.mp hx1).2
        let par₁ := Classical.choose ho1.2.2
        have hp1 := Classical.choose_spec ho1.2.2
        let o₂ := Classical.choose (Finset.mem_filter.mp hx2).2
        have ho2 := Classical.choose_spec (Finset.mem_filter.mp hx2).2
        let par₂ := Classical.choose ho2.2.2
        have hp2 := Classical.choose_spec ho2.2.2
        have hpar_eq : par₁ = par₂ := (Prod.mk.inj heq).1
        have htail_eq := (Prod.mk.inj heq).2
        have ho_eq : o₁ = o₂ := by
          have hl : par₁.val + 2 * (o₁ + s - 1) + 1 = par₂.val + 2 * (o₂ + s - 1) + 1 :=
            hp1.1.symm.trans hp2.1
          rw [hpar_eq] at hl; omega
        funext j
        by_cases hj : j.val < o₁ + s
        · have h1 : (word x).getD (par₁.val + 2 * j.val) 0 = (u₁ j).val := hp1.2 j hj
          have h2 : (word x).getD (par₂.val + 2 * j.val) 0 = (u₂ j).val := hp2.2 j (by omega)
          rw [← hpar_eq] at h2
          exact Fin.ext (h1.symm.trans h2)
        · have hrem : j.val - (o₁ + s) < s * t := by
            have := j.isLt; have := ho1.1; dsimp [start] at *; omega
          have hfun := congrFun htail_eq ⟨j.val - (o₁ + s), hrem⟩
          dsimp only at hfun
          have hl1 : o₁ + s + (j.val - (o₁ + s)) < k := by omega
          have hl2 : o₂ + s + (j.val - (o₁ + s)) < k := by omega
          change (if hj : o₁ + s + (j.val - (o₁ + s)) < k then u₁ ⟨o₁ + s + (j.val - (o₁ + s)), hj⟩ else 0) =
            (if hj : o₂ + s + (j.val - (o₁ + s)) < k then u₂ ⟨o₂ + s + (j.val - (o₁ + s)), hj⟩ else 0) at hfun
          rw [dif_pos hl1, dif_pos hl2] at hfun
          have hi1 : (⟨o₁ + s + (j.val - (o₁ + s)), hl1⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          have hi2 : (⟨o₂ + s + (j.val - (o₁ + s)), hl2⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          rwa [hi1, hi2] at hfun
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun] using hcard
  -- Step 4: Double counting `chargeSet u` over `u ∈ goodHeads` and `x ∈ Amod`.
  have hsum1 : 9 * 10 ^ (start - 2) * goodHeads.card ≤ ∑ u ∈ goodHeads, (chargeSet u).card := by
    rw [show 9 * 10 ^ (start - 2) * goodHeads.card =
      ∑ _u ∈ goodHeads, 9 * 10 ^ (start - 2) by simp [mul_comm]]
    exact Finset.sum_le_sum hcharge_ge
  have hsum2 : ∑ u ∈ goodHeads, (chargeSet u).card ≤ 2 * 10 ^ (s * t) * Amod.card := by
    calc ∑ u ∈ goodHeads, (chargeSet u).card
        = ∑ u ∈ goodHeads, ∑ x ∈ Amod, if x ∈ chargeSet u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_boole]
            congr 1; ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
      _ = ∑ x ∈ Amod, ∑ u ∈ goodHeads, if x ∈ chargeSet u then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ Amod, (goodHeads.filter fun u => x ∈ chargeSet u).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_boole]; rfl
      _ ≤ ∑ _x ∈ Amod, (2 * 10 ^ (s * t)) := Finset.sum_le_sum fun x _ => hper_x x
      _ = 2 * 10 ^ (s * t) * Amod.card := by simp [mul_comm]
  have hdouble : 9 * 10 ^ (start - 2) * goodHeads.card ≤ 2 * 10 ^ (s * t) * Amod.card :=
    hsum1.trans hsum2
  -- Combine with `hgood_lb`: `10^k ≤ 100 * p * goodHeads.card`.
  have hpow_n : 10 ^ n ≤ 1000 * 10 ^ (k + (start - 2) + s * t) := by
    have hexp : n ≤ k + (start - 2) + s * t + 3 := by dsimp [k, start]; omega
    calc 10 ^ n ≤ 10 ^ (k + (start - 2) + s * t + 3) := Nat.pow_le_pow_right (by decide) hexp
      _ = 1000 * 10 ^ (k + (start - 2) + s * t) := by rw [pow_add]; ring
  have hpow_st : 10 ^ (2 * s * t) = 10 ^ (s * t) * 10 ^ (s * t) := by
    rw [show 2 * s * t = s * t + s * t by ring, pow_add]
  calc 9 * 10 ^ n
      ≤ 9 * (1000 * 10 ^ (k + (start - 2) + s * t)) := Nat.mul_le_mul_left 9 hpow_n
    _ = 1000 * 10 ^ (s * t) * (9 * 10 ^ (start - 2) * 10 ^ k) := by rw [pow_add, pow_add]; ring
    _ ≤ 1000 * 10 ^ (s * t) * (9 * 10 ^ (start - 2) * (100 * p * goodHeads.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgood_lb)
    _ = 100000 * p * 10 ^ (s * t) * (9 * 10 ^ (start - 2) * goodHeads.card) := by ring
    _ ≤ 100000 * p * 10 ^ (s * t) * (2 * 10 ^ (s * t) * Amod.card) :=
        Nat.mul_le_mul_left _ hdouble
    _ = 200000 * p * (10 ^ (s * t) * 10 ^ (s * t)) * Amod.card := by ring
    _ = 200000 * p * 10 ^ (2 * s * t) * attainedModCount n d m := by rw [← hpow_st]; rfl

/-- Polynomial upper bound on `10 ^ (2 * s * t)` in terms of `p = 4 * n + 1`. -/
theorem pow_tail_le_poly (s p : ℕ) (hp : 1 ≤ p) :
    10 ^ (2 * s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1))) ≤
      (2000 * p) ^ (8 * s * 10 ^ s) := by
  have hlog : 10 ^ (Nat.log 10 (200 * p) + 1) ≤ 2000 * p := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 10 (by omega : 200 * p ≠ 0)
    omega
  calc 10 ^ (2 * s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)))
      = (10 ^ (Nat.log 10 (200 * p) + 1)) ^ (8 * s * 10 ^ s) := by
          rw [← pow_mul]; congr 1; ring
    _ ≤ (2000 * p) ^ (8 * s * 10 ^ s) := Nat.pow_le_pow_left hlog _

/-- Main polynomial-denominator residue-class density theorem: for every `d ≥ 1` and
every residue `m < 10^d` (including `m = 0`), there exist `C, E, N₀` depending only on `d`
such that `10^n ≤ C * n^E * attainedModCount n d m` for all `n ≥ N₀`. -/
theorem residue_class_dense_poly {d m : ℕ} (hd : 1 ≤ d) (hm : m < 10 ^ d) :
    let s := (d + 1) / 2
    let E := 8 * s * 10 ^ s + 1
    let C := 1000000 * 10000 ^ (8 * s * 10 ^ s)
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 10 ^ n ≤ C * n ^ E * attainedModCount n d m := by
  intro s E C
  let B := 4 * s * 10 ^ s
  -- Pick `N₀` large enough that `2 * B * (log10 (200 * (4n + 1)) + 1) + 6 ≤ n`.
  -- Since `Nat.log 10 x ≤ x`, use a clean crude exponential cutoff:
  -- For `n ≥ (20 * B + 100) ^ 2`: wait, `Nat.log 10 (1000 * n) + 1 ≤ n / (4 * B)` holds
  -- once `4 * B * (Nat.log 10 (1000 * n) + 1) + 8 ≤ n`.
  -- Elementary bound: `Nat.log 10 y ≤ Nat.log 2 y` and for `m ≥ 1`, `4 * B * (m + 1) + 8 ≤ 10 ^ m`
  -- once `m ≥ 4 * B + 10`. Actually `10 ^ k ≥ k^2` for all `k`: let `N₀ := 10 ^ (8 * B + 10)`.
  -- For `n ≥ N₀`, let `L := Nat.log 10 n ≥ 8 * B + 10`; then `200 * (4n + 1) < 1000 * n < 10 ^ (L + 4)`,
  -- so `Nat.log 10 (200 * (4n + 1)) + 1 ≤ L + 4`, while `n ≥ 10 ^ L ≥ 2 ^ L ≥ (L + 4) * ...`!
  -- Even simpler: `10 ^ a ≥ 2 * (a + 1)`? Even better, `10 ^ a ≥ a ^ 2` for all `a`!
  have h10_sq (a : ℕ) : a ^ 2 ≤ 10 ^ a := by
    induction a with
    | zero => decide
    | succ a ih =>
      cases a with
      | zero => decide
      | succ a =>
        have hstep : (a + 2) ^ 2 ≤ 10 * (a + 1) ^ 2 := by
          have h1 : a + 2 ≤ 2 * (a + 1) := by omega
          calc (a + 2) ^ 2 = (a + 2) * (a + 2) := sq _
            _ ≤ (2 * (a + 1)) * (2 * (a + 1)) := Nat.mul_le_mul h1 h1
            _ = 4 * (a + 1) ^ 2 := by ring
            _ ≤ 10 * (a + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        calc (a + 2) ^ 2 ≤ 10 * (a + 1) ^ 2 := hstep
          _ ≤ 10 * 10 ^ (a + 1) := Nat.mul_le_mul_left 10 ih
          _ = 10 ^ (a + 2) := (pow_succ' 10 (a + 1)).symm
  let N₀ := max 11 (10 ^ (8 * B + 20))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn11 : 11 ≤ n := le_trans (le_max_left _ _) hn
  have hn_big : 10 ^ (8 * B + 20) ≤ n := le_trans (le_max_right _ _) hn
  let L := Nat.log 10 n
  have hL_ge : 8 * B + 20 ≤ L :=
    Nat.le_log_of_pow_le (by decide : 1 < 10) hn_big
  have h10L_le : 10 ^ L ≤ n := Nat.pow_log_le_self 10 (by omega)
  have hn_lt : n < 10 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  let p := 4 * n + 1
  have h200p_lt : 200 * p < 10 ^ (L + 4) := by
    have : 200 * p < 1000 * n := by dsimp [p]; omega
    calc 200 * p < 1000 * n := this
      _ < 1000 * 10 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hn_lt (by decide)
      _ = 10 ^ (L + 4) := by rw [show L + 4 = (L + 1) + 3 by omega, pow_add]; ring
  have hlog_le : Nat.log 10 (200 * p) + 1 ≤ L + 4 := by
    have hlt : Nat.log 10 (200 * p) < L + 4 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) (by dsimp [p]; omega)).mpr h200p_lt
    omega
  have hroom : s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)) + 3 ≤ (n + 1) / 2 := by
    have hst : s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)) ≤ B * (L + 4) := by
      dsimp [B]
      calc s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1))
          = 4 * s * 10 ^ s * (Nat.log 10 (200 * p) + 1) := by ring
        _ ≤ 4 * s * 10 ^ s * (L + 4) := Nat.mul_le_mul_left _ hlog_le
    have hsq : L ^ 2 ≤ n := (h10_sq L).trans h10L_le
    have hBL : 2 * (B * (L + 4) + 3) ≤ L ^ 2 := by
      nlinarith [hL_ge]
    omega
  have hexp := residue_class_dense_explicit hn11 hd hm hroom
  have hpoly := pow_tail_le_poly s p (by dsimp [p]; omega)
  have hp_le : p ≤ 5 * n := by dsimp [p]; omega
  have h2000p_le : 2000 * p ≤ 10000 * n := by omega
  have hpoly' : 10 ^ (2 * s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1))) ≤
      10000 ^ (8 * s * 10 ^ s) * n ^ (8 * s * 10 ^ s) := by
    calc _ ≤ (2000 * p) ^ (8 * s * 10 ^ s) := hpoly
      _ ≤ (10000 * n) ^ (8 * s * 10 ^ s) := Nat.pow_le_pow_left h2000p_le _
      _ = 10000 ^ (8 * s * 10 ^ s) * n ^ (8 * s * 10 ^ s) := mul_pow _ _ _
  have hcoeff : 200000 * p * 10 ^ (2 * s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1))) ≤
      C * n ^ E := by
    dsimp [C, E]
    rw [pow_succ]
    calc 200000 * p * 10 ^ (2 * s * (4 * 10 ^ s * (Nat.log 10 (200 * p) + 1)))
        ≤ (200000 * (5 * n)) * (10000 ^ (8 * s * 10 ^ s) * n ^ (8 * s * 10 ^ s)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp_le) hpoly'
      _ = 1000000 * 10000 ^ (8 * s * 10 ^ s) * (n ^ (8 * s * 10 ^ s) * n) := by ring
  have h9 : 10 ^ n ≤ 9 * 10 ^ n := by omega
  exact h9.trans (hexp.trans (Nat.mul_le_mul_right _ hcoeff))

end
end Suffix303
#print axioms Suffix303.bernoulli_pow_two
#print axioms Suffix303.bernoulli_pow_ten
#print axioms Suffix303.residue_class_dense_explicit
#print axioms Suffix303.residue_class_dense_poly
