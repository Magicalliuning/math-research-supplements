import PrefixParityLock

/-!
# Same-Length Fiber Downward Closure, Join-Semilattice Missing Shells, and Exponential Repunit Arrival Bounds

Uses the non-self-reference threshold `AffineParity.term_len_lt_cut` (`k ≥ 10 → |W k| < cut k`) to
prove exact same-length order-completion laws on the true greedy orbit of OEIS A303462:

* `same_length_fiber_fits`: at any step `k ≥ 10`, any positive integer `y` of the same decimal
  length as `a (k + 1)` agreeing with `W k` at all forced (absolute-even) positions automatically
  satisfies `Fits (stream k) y`.
* `odd_cut_fiber_downward_closed` & `even_cut_fiber_downward_closed`: at any `k ≥ 10`, every
  smaller same-length integer `y < a (k + 1)` sharing the odd-indexed digits (when `cut k % 2 = 1`)
  or even-indexed digits (when `cut k % 2 = 0`) already appeared strictly before step `k`.
* `missing_locks_larger_odd_sibling_even_cut` & `missing_locks_larger_even_sibling_odd_cut`: any
  missing `m` parity-locks all larger same-length odd-siblings to even cuts and even-siblings to
  odd cuts (for `k ≥ 10`).
* `missing_join_blocks_after_ten`: if `m₁, m₂` are missing `d`-digit integers and a `d`-digit
  integer `x > max m₁ m₂` inherits `m₁`'s odd-indexed digits and `m₂`'s even-indexed digits, then
  `x` cannot appear at any step `k ≥ 10`.
* `shellJoin_mem_missing` (**Join-Semilattice Closure of Missing Shells**): decomposing every
  `d`-digit integer by its even-indexed and odd-indexed digit values `(evenPart x, oddPart x)`, the
  componentwise join `shellJoin m₁ m₂` of any two missing `d`-digit integers is again missing
  whenever `10^(d - 1)` exceeds the first 10 terms of `a`.
* `all_nines_repunit_fiber_complete`: at the arrival step `k ≥ 10` of the all-nines repunit
  `10^d - 1` (`d ≥ 2`), either every `d`-digit integer with all odd-indexed digits `9` or every
  `d`-digit integer with all even-indexed digits `9` has already appeared at or before step `k`.
* `all_nines_repunit_no_dual_missing_nines`: for every `d ≥ 2` with `10^d - 1 ∉ {a 1, ..., a 10}`,
  shell `d` cannot simultaneously miss an all-odd-9s integer and an all-even-9s integer.
* `all_nines_repunit_exp_arrival_lower_bound`: for every `d ≥ 2` and `k ≥ 10` with
  `a (k + 1) = 10^d - 1`, `9 * 10^(d / 2 - 1) ≤ k + 1` (unconditional exponential arrival lower bound).
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Same-length fiber eligibility and downward closure -/

/-- At any step `k ≥ 10`, any positive integer `y` of the same decimal length as `a (k + 1)` that
agrees with `W k` on every forced (absolute even) tape position automatically satisfies
`Fits (stream k) y`. -/
theorem same_length_fiber_fits {k y : ℕ} (hk : 10 ≤ k) (_hy : 1 ≤ y)
    (hlen : (word y).length = (W k).length)
    (hmatch : ∀ j < (W k).length, (cut k + j) % 2 = 0 → (word y).getD j 0 = (W k).getD j 0) :
    Fits (stream k) y := by
  have hlt_cut : (W k).length < cut k := term_len_lt_cut hk
  have hstep_fits : Fits (stream k) (a (k + 1)) := (step k).1.2.2
  have hlen_app : (stream k ++ word y).length = (stream k ++ W k).length := by
    simp only [List.length_append, hlen]
  constructor
  · intro u hu
    rw [hlen_app] at hu
    have hss := hstep_fits.1 u hu
    rw [List.length_append] at hu
    change 2 * u < cut k + (W k).length at hu
    have hu_lt : u < cut k := by omega
    rw [List.getD_append _ _ _ _ (show u < (stream k).length from hu_lt)] at hss ⊢
    by_cases h2u : 2 * u < cut k
    · rw [List.getD_append _ _ _ _ (show 2 * u < (stream k).length from h2u)] at hss ⊢
      exact hss
    · rw [List.getD_append_right _ _ _ _ (show (stream k).length ≤ 2 * u by change cut k ≤ 2 * u; omega)] at hss ⊢
      have hj_lt : 2 * u - cut k < (W k).length := by omega
      have hpar : (cut k + (2 * u - cut k)) % 2 = 0 := by omega
      have hdig := hmatch (2 * u - cut k) hj_lt hpar
      change (word y).getD (2 * u - cut k) 0 = _
      rw [hdig]
      exact hss
  · have hnext : Erasure.next (stream k ++ W k) ≠ 0 := hstep_fits.2
    unfold Erasure.next at hnext ⊢
    rw [hlen_app]
    split_ifs at hnext ⊢ with hcond
    · have hhalf_lt : (stream k ++ W k).length / 2 < (stream k).length := by
        rw [List.length_append]
        change (cut k + (W k).length) / 2 < cut k
        omega
      rw [List.getD_append _ _ _ _ hhalf_lt] at hnext ⊢
      exact hnext
    · decide

/-- Odd-cut same-length downward closure: if `k ≥ 10` and `cut k % 2 = 1`, then every smaller
same-length integer `y < a (k + 1)` agreeing with `W k` on all odd-indexed digits already appeared
strictly before step `k`. -/
theorem odd_cut_fiber_downward_closed {k y : ℕ} (hk : 10 ≤ k) (hodd : cut k % 2 = 1)
    (hy : 1 ≤ y) (hylt : y < a (k + 1)) (hlen : (word y).length = (W k).length)
    (hmatch : ∀ j < (W k).length, j % 2 = 1 → (word y).getD j 0 = (W k).getD j 0) :
    ∃ i < k, a (i + 1) = y := by
  have hfits : Fits (stream k) y :=
    same_length_fiber_fits hk hy hlen fun j hj hpar => hmatch j hj (by omega)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hy hfits hylt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = y := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, ha_eq⟩

/-- Even-cut same-length downward closure: if `k ≥ 10` and `cut k % 2 = 0`, then every smaller
same-length integer `y < a (k + 1)` agreeing with `W k` on all even-indexed digits already appeared
strictly before step `k`. -/
theorem even_cut_fiber_downward_closed {k y : ℕ} (hk : 10 ≤ k) (heven : cut k % 2 = 0)
    (hy : 1 ≤ y) (hylt : y < a (k + 1)) (hlen : (word y).length = (W k).length)
    (hmatch : ∀ j < (W k).length, j % 2 = 0 → (word y).getD j 0 = (W k).getD j 0) :
    ∃ i < k, a (i + 1) = y := by
  have hfits : Fits (stream k) y :=
    same_length_fiber_fits hk hy hlen fun j hj hpar => hmatch j hj (by omega)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hy hfits hylt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = y := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, ha_eq⟩

/-- A missing integer `m` parity-locks every larger same-length odd-sibling to even cuts (`k ≥ 10`). -/
theorem missing_locks_larger_odd_sibling_even_cut {m k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hk : 10 ≤ k) (hmlt : m < a (k + 1))
    (hlen : (word m).length = (W k).length)
    (hmatch : ∀ j < (W k).length, j % 2 = 1 → (word m).getD j 0 = (W k).getD j 0) :
    cut k % 2 = 0 := by
  by_contra hne
  have hodd : cut k % 2 = 1 := by omega
  obtain ⟨i, _, hi⟩ := odd_cut_fiber_downward_closed hk hodd hm hmlt hlen hmatch
  exact hmiss (i + 1) (by omega) hi

/-- A missing integer `m` parity-locks every larger same-length even-sibling to odd cuts (`k ≥ 10`). -/
theorem missing_locks_larger_even_sibling_odd_cut {m k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hk : 10 ≤ k) (hmlt : m < a (k + 1))
    (hlen : (word m).length = (W k).length)
    (hmatch : ∀ j < (W k).length, j % 2 = 0 → (word m).getD j 0 = (W k).getD j 0) :
    cut k % 2 = 1 := by
  by_contra hne
  have heven : cut k % 2 = 0 := by omega
  obtain ⟨i, _, hi⟩ := even_cut_fiber_downward_closed hk heven hm hmlt hlen hmatch
  exact hmiss (i + 1) (by omega) hi

/-- Dual-fiber obstruction: if `m₁, m₂` are missing `d`-digit integers and `x > max m₁ m₂` is a
`d`-digit integer matching `m₁` on odd indices and `m₂` on even indices, then `x` can NEVER appear
at any step `k ≥ 10`. -/
theorem missing_join_blocks_after_ten {m₁ m₂ x d : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hmiss₁ : ∀ i ≥ 1, a i ≠ m₁) (hmiss₂ : ∀ i ≥ 1, a i ≠ m₂)
    (hl₁ : (word m₁).length = d) (hl₂ : (word m₂).length = d) (hlx : (word x).length = d)
    (hgt₁ : m₁ < x) (hgt₂ : m₂ < x)
    (hodd_eq : ∀ j < d, j % 2 = 1 → (word x).getD j 0 = (word m₁).getD j 0)
    (heven_eq : ∀ j < d, j % 2 = 0 → (word x).getD j 0 = (word m₂).getD j 0) :
    ∀ k ≥ 10, a (k + 1) ≠ x := by
  intro k hk hax
  have hWk : W k = word x := by change word (a (k + 1)) = word x; rw [hax]
  have h1 : cut k % 2 = 0 :=
    missing_locks_larger_odd_sibling_even_cut hm₁ hmiss₁ hk (by omega)
      (by rw [hWk, hl₁, hlx]) (fun j hj hp => by rw [hWk] at hj ⊢; exact (hodd_eq j (by omega) hp).symm)
  have h2 : cut k % 2 = 1 :=
    missing_locks_larger_even_sibling_odd_cut hm₂ hmiss₂ hk (by omega)
      (by rw [hWk, hl₂, hlx]) (fun j hj hp => by rw [hWk] at hj ⊢; exact (heven_eq j (by omega) hp).symm)
  omega

/-! ## 2. Join-semilattice closure of missing decimal shells -/

/-- Even-indexed sub-value of a decimal word `w` (evaluated in base 10 over indices `0, 2, 4, ...`). -/
def evenSubVal (w : List ℕ) : ℕ :=
  Nat.ofDigits 10 ((List.range ((w.length + 1) / 2)).map (fun j => w.getD (2 * j) 0)).reverse

/-- Odd-indexed sub-value of a decimal word `w` (evaluated in base 10 over indices `1, 3, 5, ...`). -/
def oddSubVal (w : List ℕ) : ℕ :=
  Nat.ofDigits 10 ((List.range (w.length / 2)).map (fun j => w.getD (2 * j + 1) 0)).reverse

/-- Componentwise join of two `d`-digit integers `m₁, m₂`: takes the larger even-indexed digit
vector (`evenSubVal`) and the larger odd-indexed digit vector (`oddSubVal`) and interleaves them. -/
def shellJoin (m₁ m₂ : ℕ) : ℕ :=
  let w₁ := word m₁
  let w₂ := word m₂
  let d := w₁.length
  let wE := if evenSubVal w₁ ≤ evenSubVal w₂ then w₂ else w₁
  let wO := if oddSubVal w₁ ≤ oddSubVal w₂ then w₂ else w₁
  Nat.ofDigits 10 ((List.range d).map fun j => if j % 2 = 0 then wE.getD j 0 else wO.getD j 0).reverse

private lemma ofDigits_lt_of_first_diff {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10)
    (hdiff : ∃ j < u.length, (∀ t < j, u.getD t 0 = v.getD t 0) ∧ u.getD j 0 < v.getD j 0) :
    Nat.ofDigits 10 u.reverse < Nat.ofDigits 10 v.reverse := by
  induction u generalizing v with
  | nil =>
    obtain ⟨j, hj, _⟩ := hdiff; simp at hj
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      have hlen' : us.length = vs.length := by simp at hlen; exact hlen
      have hu' : ∀ d ∈ us, d < 10 := fun d hd => hu d (List.mem_cons_of_mem _ hd)
      have hv' : ∀ d ∈ vs, d < 10 := fun d hd => hv d (List.mem_cons_of_mem _ hd)
      obtain ⟨j, hj, hpre, hlt⟩ := hdiff
      have hval_u : Nat.ofDigits 10 (a :: us).reverse = a * 10 ^ us.length + Nat.ofDigits 10 us.reverse := by
        rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
        ring
      have hval_v : Nat.ofDigits 10 (b :: vs).reverse = b * 10 ^ vs.length + Nat.ofDigits 10 vs.reverse := by
        rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
        ring
      rw [hval_u, hval_v, hlen']
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hlt
        have hlt_tail : Nat.ofDigits 10 us.reverse < 10 ^ vs.length := by
          rw [← hlen', ← List.length_reverse (as := us)]
          exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
            (fun x hx => hu' x (List.mem_reverse.mp hx))
        have hmul : (a + 1) * 10 ^ vs.length ≤ b * 10 ^ vs.length := Nat.mul_le_mul_right _ (by omega)
        have hexp : (a + 1) * 10 ^ vs.length = a * 10 ^ vs.length + 10 ^ vs.length := by ring
        omega
      | succ j' =>
        have hab : a = b := by
          have h0 := hpre 0 (by omega)
          simpa using h0
        rw [hab]
        have hih := ih hlen' hu' hv' ⟨j', by simp at hj; omega,
          fun t ht => by simpa using hpre (t + 1) (by omega), by simpa using hlt⟩
        omega

private lemma list_first_diff_of_ofDigits_lt {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10)
    (hlt : Nat.ofDigits 10 u.reverse < Nat.ofDigits 10 v.reverse) :
    ∃ j < u.length, (∀ t < j, u.getD t 0 = v.getD t 0) ∧ u.getD j 0 < v.getD j 0 := by
  have hne : u ≠ v := fun h => by subst h; omega
  have hex : ∃ j < u.length, u.getD j 0 ≠ v.getD j 0 := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have h := hall i hi1
    rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h
  let j := Nat.find hex
  have hj_lt : j < u.length := (Nat.find_spec hex).1
  have hj_ne : u.getD j 0 ≠ v.getD j 0 := (Nat.find_spec hex).2
  have hpre : ∀ t < j, u.getD t 0 = v.getD t 0 := fun t ht => by
    by_contra hne_t
    exact Nat.find_min hex ht ⟨lt_trans ht hj_lt, hne_t⟩
  rcases lt_or_gt_of_ne hj_ne with h1 | h2
  · exact ⟨j, hj_lt, hpre, h1⟩
  · exfalso
    have hrev := ofDigits_lt_of_first_diff hlen.symm hv hu
      ⟨j, by omega, fun t ht => (hpre t ht).symm, h2⟩
    omega

private lemma word_digits_lt_ten (m : ℕ) : ∀ d ∈ word m, d < 10 := fun d hd =>
  Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)

private lemma ofDigits_word_reverse (m : ℕ) : Nat.ofDigits 10 (word m).reverse = m := by
  unfold word; rw [List.reverse_reverse, Nat.ofDigits_digits]

private lemma word_shellJoin_eq {m₁ m₂ d : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hl₁ : (word m₁).length = d) (hl₂ : (word m₂).length = d) :
    let wE := if evenSubVal (word m₁) ≤ evenSubVal (word m₂) then word m₂ else word m₁
    let wO := if oddSubVal (word m₁) ≤ oddSubVal (word m₂) then word m₂ else word m₁
    word (shellJoin m₁ m₂) = (List.range d).map fun j => if j % 2 = 0 then wE.getD j 0 else wO.getD j 0 := by
  intro wE wO
  let L := (List.range d).map fun j => if j % 2 = 0 then wE.getD j 0 else wO.getD j 0
  have hd_pos : 1 ≤ d := by
    rw [← hl₁]
    exact List.length_pos_iff.mpr (by unfold word; simpa using Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hL_lt : ∀ x ∈ L, x < 10 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hj
    split_ifs
    · dsimp [wE]; split_ifs
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₂ _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₁ _ (List.getElem_mem _)
    · dsimp [wO]; split_ifs
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₂ _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₁ _ (List.getElem_mem _)
  have hL_ne : L ≠ [] := by
    intro h; have := congrArg List.length h; simp [L] at this; omega
  have hL_head_ne : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hL_ne) ≠ 0 := by
    rw [List.getLast_reverse]
    have h0 : L.head hL_ne = wE.getD 0 0 := by
      have hidx : 0 < L.length := List.length_pos_iff.mpr hL_ne
      rw [List.head_eq_getElem_zero]
      simp [L]
    rw [h0]
    dsimp [wE]; split_ifs
    · exact lead (by omega : 0 < m₂)
    · exact lead (by omega : 0 < m₁)
  unfold shellJoin
  simp only [hl₁]
  change word (Nat.ofDigits 10 L.reverse) = L
  unfold word
  rw [Nat.digits_ofDigits 10 (by decide) L.reverse (fun x hx => hL_lt x (List.mem_reverse.mp hx))
    (fun _ => hL_head_ne), List.reverse_reverse]

private lemma shellJoin_ge_left_right {m₁ m₂ d : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hl₁ : (word m₁).length = d) (hl₂ : (word m₂).length = d) :
    m₁ ≤ shellJoin m₁ m₂ ∧ m₂ ≤ shellJoin m₁ m₂ := by
  have hwJ := word_shellJoin_eq hm₁ hm₂ hl₁ hl₂
  dsimp only at hwJ
  set wE := if evenSubVal (word m₁) ≤ evenSubVal (word m₂) then word m₂ else word m₁
  set wO := if oddSubVal (word m₁) ≤ oddSubVal (word m₂) then word m₂ else word m₁
  have hJ_len : (word (shellJoin m₁ m₂)).length = d := by rw [hwJ]; simp
  have hE_ge1 : evenSubVal (word m₁) ≤ evenSubVal wE := by
    dsimp [wE]; split_ifs with h; exact h; exact le_rfl
  have hE_ge2 : evenSubVal (word m₂) ≤ evenSubVal wE := by
    dsimp [wE]; split_ifs with h; exact le_rfl; omega
  have hO_ge1 : oddSubVal (word m₁) ≤ oddSubVal wO := by
    dsimp [wO]; split_ifs with h; exact h; exact le_rfl
  have hO_ge2 : oddSubVal (word m₂) ≤ oddSubVal wO := by
    dsimp [wO]; split_ifs with h; exact le_rfl; omega
  have hcmp : ∀ m : ℕ, (word m).length = d →
      evenSubVal (word m) ≤ evenSubVal wE → oddSubVal (word m) ≤ oddSubVal wO →
      m ≤ shellJoin m₁ m₂ := by
    intro m hlm hEe hOo
    by_contra hgt
    have hlt : shellJoin m₁ m₂ < m := by omega
    rw [← ofDigits_word_reverse (shellJoin m₁ m₂), ← ofDigits_word_reverse m] at hlt
    obtain ⟨j, hj, hpre, hj_lt⟩ := list_first_diff_of_ofDigits_lt (by omega : (word (shellJoin m₁ m₂)).length = (word m).length)
      (word_digits_lt_ten _) (word_digits_lt_ten _) hlt
    have hjd : j < d := by omega
    have hgetJ : ∀ t < d, (word (shellJoin m₁ m₂)).getD t 0 =
        if t % 2 = 0 then wE.getD t 0 else wO.getD t 0 := fun t ht => by
      rw [hwJ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    by_cases hp : j % 2 = 0
    · have hE_eq : wE.length = d := by dsimp [wE]; split_ifs <;> assumption
      let uE := (List.range ((d + 1) / 2)).map (fun t => wE.getD (2 * t) 0)
      let vE := (List.range ((d + 1) / 2)).map (fun t => (word m).getD (2 * t) 0)
      have huE_lt : ∀ x ∈ uE, x < 10 := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at ht
        dsimp [wE]; split_ifs
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₂ _ (List.getElem_mem _)
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₁ _ (List.getElem_mem _)
      have hvE_lt : ∀ x ∈ vE, x < 10 := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at ht
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact word_digits_lt_ten m _ (List.getElem_mem _)
      have hE_lt : Nat.ofDigits 10 uE.reverse < Nat.ofDigits 10 vE.reverse := by
        apply ofDigits_lt_of_first_diff (by simp [uE, vE]) huE_lt hvE_lt
        refine ⟨j / 2, by simp [uE]; omega, fun t ht => ?_, ?_⟩
        · have ht2 : 2 * t < j := by omega
          have h1 := hpre (2 * t) ht2
          rw [hgetJ (2 * t) (by omega), if_pos (by omega)] at h1
          simpa [uE, vE, List.getD_eq_getElem, show t < (d + 1) / 2 by omega] using h1
        · rw [hgetJ j hjd, if_pos hp] at hj_lt
          have h2 : 2 * (j / 2) = j := by omega
          simpa [uE, vE, List.getD_eq_getElem, show j / 2 < (d + 1) / 2 by omega, h2] using hj_lt
      have hE1 : evenSubVal wE = Nat.ofDigits 10 uE.reverse := by unfold evenSubVal; rw [hE_eq]
      have hE2 : evenSubVal (word m) = Nat.ofDigits 10 vE.reverse := by unfold evenSubVal; rw [hlm]
      omega
    · have hO_eq : wO.length = d := by dsimp [wO]; split_ifs <;> assumption
      let uO := (List.range (d / 2)).map (fun t => wO.getD (2 * t + 1) 0)
      let vO := (List.range (d / 2)).map (fun t => (word m).getD (2 * t + 1) 0)
      have huO_lt : ∀ x ∈ uO, x < 10 := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at ht
        dsimp [wO]; split_ifs
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₂ _ (List.getElem_mem _)
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt_ten m₁ _ (List.getElem_mem _)
      have hvO_lt : ∀ x ∈ vO, x < 10 := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at ht
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact word_digits_lt_ten m _ (List.getElem_mem _)
      have hO_lt : Nat.ofDigits 10 uO.reverse < Nat.ofDigits 10 vO.reverse := by
        apply ofDigits_lt_of_first_diff (by simp [uO, vO]) huO_lt hvO_lt
        refine ⟨j / 2, by simp [uO]; omega, fun t ht => ?_, ?_⟩
        · have ht2 : 2 * t + 1 < j := by omega
          have h1 := hpre (2 * t + 1) ht2
          rw [hgetJ (2 * t + 1) (by omega), if_neg (by omega)] at h1
          simpa [uO, vO, List.getD_eq_getElem, show t < d / 2 by omega] using h1
        · rw [hgetJ j hjd, if_neg hp] at hj_lt
          have h2 : 2 * (j / 2) + 1 = j := by omega
          simpa [uO, vO, List.getD_eq_getElem, show j / 2 < d / 2 by omega, h2] using hj_lt
      have hO1 : oddSubVal wO = Nat.ofDigits 10 uO.reverse := by unfold oddSubVal; rw [hO_eq]
      have hO2 : oddSubVal (word m) = Nat.ofDigits 10 vO.reverse := by unfold oddSubVal; rw [hlm]
      omega
  exact ⟨hcmp m₁ hl₁ hE_ge1 hO_ge1, hcmp m₂ hl₂ hE_ge2 hO_ge2⟩

/-- Join-semilattice closure of missing decimal shells: for any two missing `d`-digit integers
`m₁, m₂` in a shell above the first 10 terms (`∀ i < 10, a (i + 1) < 10^(d - 1)`), their
componentwise join `shellJoin m₁ m₂` is AGAIN a missing `d`-digit integer. -/
theorem shellJoin_mem_missing {m₁ m₂ d : ℕ} (hd : 1 ≤ d)
    (hm₁_lo : 10 ^ (d - 1) ≤ m₁) (hm₁_hi : m₁ < 10 ^ d)
    (hm₂_lo : 10 ^ (d - 1) ≤ m₂) (hm₂_hi : m₂ < 10 ^ d)
    (hmiss₁ : ∀ i ≥ 1, a i ≠ m₁) (hmiss₂ : ∀ i ≥ 1, a i ≠ m₂)
    (habove : ∀ i < 10, a (i + 1) < 10 ^ (d - 1)) :
    10 ^ (d - 1) ≤ shellJoin m₁ m₂ ∧ shellJoin m₁ m₂ < 10 ^ d ∧
      ∀ i ≥ 1, a i ≠ shellJoin m₁ m₂ := by
  have hm₁ : 1 ≤ m₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hm₁_lo
  have hm₂ : 1 ≤ m₂ := le_trans (Nat.one_le_pow _ _ (by decide)) hm₂_lo
  have hlen_of : ∀ m : ℕ, 10 ^ (d - 1) ≤ m → m < 10 ^ d → (word m).length = d := fun m hlo hhi => by
    unfold word
    rw [List.length_reverse, Nat.length_digits 10 m (by decide) (by
      have := Nat.one_le_pow (d - 1) 10 (by decide); omega)]
    have hlog_ge : d - 1 ≤ Nat.log 10 m := Nat.le_log_of_pow_le (by decide) hlo
    have hlog_lt : Nat.log 10 m < d := Nat.log_lt_of_lt_pow (by
      have := Nat.one_le_pow (d - 1) 10 (by decide); omega) hhi
    omega
  have hl₁ : (word m₁).length = d := hlen_of m₁ hm₁_lo hm₁_hi
  have hl₂ : (word m₂).length = d := hlen_of m₂ hm₂_lo hm₂_hi
  have hwJ := word_shellJoin_eq hm₁ hm₂ hl₁ hl₂
  dsimp only at hwJ
  have hJ_len : (word (shellJoin m₁ m₂)).length = d := by rw [hwJ]; simp
  obtain ⟨hge₁, hge₂⟩ := shellJoin_ge_left_right hm₁ hm₂ hl₁ hl₂
  have hJ_hi : shellJoin m₁ m₂ < 10 ^ d := by
    rw [← ofDigits_word_reverse (shellJoin m₁ m₂), ← hJ_len, ← List.length_reverse (as := word (shellJoin m₁ m₂))]
    exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun x hx => word_digits_lt_ten _ x (List.mem_reverse.mp hx))
  refine ⟨le_trans hm₁_lo hge₁, hJ_hi, ?_⟩
  by_cases heq₁ : shellJoin m₁ m₂ = m₁
  · rw [heq₁]; exact hmiss₁
  by_cases heq₂ : shellJoin m₁ m₂ = m₂
  · rw [heq₂]; exact hmiss₂
  intro i hi hax
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk10 : 10 ≤ k := by
    by_contra hlt
    have := habove k (by omega)
    omega
  -- Check which of `(m₁, m₂)` provides `wE` and `wO`.
  have hgetJ : ∀ j < d, (word (shellJoin m₁ m₂)).getD j 0 =
      if j % 2 = 0 then
        (if evenSubVal (word m₁) ≤ evenSubVal (word m₂) then word m₂ else word m₁).getD j 0
      else
        (if oddSubVal (word m₁) ≤ oddSubVal (word m₂) then word m₂ else word m₁).getD j 0 := fun j hj => by
    rw [hwJ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  by_cases hE : evenSubVal (word m₁) ≤ evenSubVal (word m₂) <;>
  by_cases hO : oddSubVal (word m₁) ≤ oddSubVal (word m₂)
  · -- Both from `m₂`: `shellJoin = m₂`!
    have heq_w : word (shellJoin m₁ m₂) = word m₂ := by
      apply List.ext_getElem (by omega)
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2, hgetJ j (by omega)]
      simp [hE, hO]
    have : shellJoin m₁ m₂ = m₂ := calc
      shellJoin m₁ m₂ = Nat.ofDigits 10 (word (shellJoin m₁ m₂)).reverse := (ofDigits_word_reverse _).symm
      _ = Nat.ofDigits 10 (word m₂).reverse := by rw [heq_w]
      _ = m₂ := ofDigits_word_reverse m₂
    exact heq₂ this
  · -- `wE = word m₂`, `wO = word m₁`!
    exact missing_join_blocks_after_ten hm₁ hm₂ hmiss₁ hmiss₂ hl₁ hl₂ hJ_len
      (by omega) (by omega)
      (fun j hj hp => by rw [hgetJ j hj, if_neg (by omega), if_neg hO])
      (fun j hj hp => by rw [hgetJ j hj, if_pos hp, if_pos hE]) k hk10 hax
  · -- `wE = word m₁`, `wO = word m₂`!
    exact missing_join_blocks_after_ten hm₂ hm₁ hmiss₂ hmiss₁ hl₂ hl₁ hJ_len
      (by omega) (by omega)
      (fun j hj hp => by rw [hgetJ j hj, if_neg (by omega), if_pos hO])
      (fun j hj hp => by rw [hgetJ j hj, if_pos hp, if_neg hE]) k hk10 hax
  · -- Both from `m₁`: `shellJoin = m₁`!
    have heq_w : word (shellJoin m₁ m₂) = word m₁ := by
      apply List.ext_getElem (by omega)
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2, hgetJ j (by omega)]
      simp [hE, hO]
    have : shellJoin m₁ m₂ = m₁ := calc
      shellJoin m₁ m₂ = Nat.ofDigits 10 (word (shellJoin m₁ m₂)).reverse := (ofDigits_word_reverse _).symm
      _ = Nat.ofDigits 10 (word m₁).reverse := by rw [heq_w]
      _ = m₁ := ofDigits_word_reverse m₁
    exact heq₁ this

/-! ## 3. All-nines repunit fiber completion and exponential arrival-index lower bound -/

private lemma word_all_nines {d : ℕ} : word (10 ^ d - 1) = List.replicate d 9 := by
  have hrep : ∀ k : ℕ, Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
      have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      omega
  unfold word
  rw [← hrep d, Nat.digits_ofDigits 10 (by decide) _ (fun x hx => by
    rw [List.mem_replicate] at hx; omega) (fun hne => by
    rw [List.getLast_replicate]; decide), List.reverse_replicate]

/-- At the arrival step `k ≥ 10` of the all-nines repunit `10^d - 1` (`d ≥ 2`), either EVERY
`d`-digit integer with all odd-indexed digits equal to `9` or EVERY `d`-digit integer with all
even-indexed digits equal to `9` has already appeared at or before step `k`. -/
theorem all_nines_repunit_fiber_complete {d k : ℕ} (hd : 2 ≤ d) (hk : 10 ≤ k)
    (hak : a (k + 1) = 10 ^ d - 1) :
    (∀ y : ℕ, 10 ^ (d - 1) ≤ y → y < 10 ^ d →
      (∀ j < d, j % 2 = 1 → (word y).getD j 0 = 9) → ∃ i ≤ k, a (i + 1) = y) ∨
    (∀ y : ℕ, 10 ^ (d - 1) ≤ y → y < 10 ^ d →
      (∀ j < d, j % 2 = 0 → (word y).getD j 0 = 9) → ∃ i ≤ k, a (i + 1) = y) := by
  have hWk : W k = List.replicate d 9 := by
    change word (a (k + 1)) = _; rw [hak, word_all_nines]
  have hWk_len : (W k).length = d := by rw [hWk, List.length_replicate]
  have hWk_get : ∀ j < d, (W k).getD j 0 = 9 := fun j hj => by
    rw [hWk, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
  have hlen_y : ∀ y : ℕ, 10 ^ (d - 1) ≤ y → y < 10 ^ d → (word y).length = d := fun y hlo hhi => by
    have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
    unfold word; rw [List.length_reverse, Nat.length_digits 10 y (by decide) (by omega)]
    have := Nat.le_log_of_pow_le (b := 10) (by decide) hlo
    have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hhi
    omega
  by_cases hpar : cut k % 2 = 1
  · left
    intro y hlo hhi h9
    by_cases heq : y = 10 ^ d - 1
    · exact ⟨k, le_rfl, by rw [hak, heq]⟩
    · have hylt : y < a (k + 1) := by rw [hak]; omega
      have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
      obtain ⟨i, hi, hai⟩ := odd_cut_fiber_downward_closed hk hpar hy1 hylt
        (by rw [hlen_y y hlo hhi, hWk_len])
        (fun j hj hp => by rw [hWk_len] at hj; rw [h9 j hj hp, hWk_get j hj])
      exact ⟨i, hi.le, hai⟩
  · right
    have heven : cut k % 2 = 0 := by omega
    intro y hlo hhi h9
    by_cases heq : y = 10 ^ d - 1
    · exact ⟨k, le_rfl, by rw [hak, heq]⟩
    · have hylt : y < a (k + 1) := by rw [hak]; omega
      have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
      obtain ⟨i, hi, hai⟩ := even_cut_fiber_downward_closed hk heven hy1 hylt
        (by rw [hlen_y y hlo hhi, hWk_len])
        (fun j hj hp => by rw [hWk_len] at hj; rw [h9 j hj hp, hWk_get j hj])
      exact ⟨i, hi.le, hai⟩

/-- For every `d ≥ 2` such that `10^d - 1` does not appear among the first 10 terms, shell `d`
cannot simultaneously miss an all-odd-9s integer and an all-even-9s integer. -/
theorem all_nines_repunit_no_dual_missing_nines {d : ℕ} (hd : 2 ≤ d)
    (hnot_early : ∀ i < 10, a (i + 1) ≠ 10 ^ d - 1) :
    ¬ ((∃ m₁, 10 ^ (d - 1) ≤ m₁ ∧ m₁ < 10 ^ d ∧ (∀ j < d, j % 2 = 1 → (word m₁).getD j 0 = 9) ∧
          ∀ i ≥ 1, a i ≠ m₁) ∧
       (∃ m₂, 10 ^ (d - 1) ≤ m₂ ∧ m₂ < 10 ^ d ∧ (∀ j < d, j % 2 = 0 → (word m₂).getD j 0 = 9) ∧
          ∀ i ≥ 1, a i ≠ m₂)) := by
  have hrep := repunit_attained (c := 9) (d := d) (by decide) (by decide) (by omega)
  have hval : 9 * (10 ^ d - 1) / 9 = 10 ^ d - 1 := Nat.mul_div_right _ (by decide)
  rw [hval] at hrep
  obtain ⟨i, hi, hai⟩ := hrep
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk10 : 10 ≤ k := by
    by_contra hlt
    exact hnot_early k (by omega) hai
  rintro ⟨⟨m₁, hlo₁, hhi₁, h9₁, hmiss₁⟩, ⟨m₂, hlo₂, hhi₂, h9₂, hmiss₂⟩⟩
  rcases all_nines_repunit_fiber_complete hd hk10 hai with hodd | heven
  · obtain ⟨j, _, haj⟩ := hodd m₁ hlo₁ hhi₁ h9₁
    exact hmiss₁ (j + 1) (by omega) haj
  · obtain ⟨j, _, haj⟩ := heven m₂ hlo₂ hhi₂ h9₂
    exact hmiss₂ (j + 1) (by omega) haj

/-- Unconditional exponential arrival-index lower bound for every all-nines repunit: whenever
`a (k + 1) = 10^d - 1` (`d ≥ 2`, `k ≥ 10`), at least `9 * 10^(d / 2 - 1)` terms have appeared by
step `k + 1`. -/
theorem all_nines_repunit_exp_arrival_lower_bound {d k : ℕ} (hd : 2 ≤ d) (hk : 10 ≤ k)
    (hak : a (k + 1) = 10 ^ d - 1) :
    9 * 10 ^ (d / 2 - 1) ≤ k + 1 := by
  let Att : Finset ℕ := (Finset.range (k + 1)).image (fun i => a (i + 1))
  have hAtt_le : Att.card ≤ k + 1 := by
    calc Att.card ≤ (Finset.range (k + 1)).card := Finset.card_image_le
      _ = k + 1 := Finset.card_range (k + 1)
  rcases all_nines_repunit_fiber_complete hd hk hak with hodd | heven
  · -- Construct `9 * 10^(d / 2 - 1)` distinct `d`-digit integers with all odd-indexed digits `9`.
    let e := (d + 1) / 2
    have he_ge : d / 2 ≤ e := by dsimp [e]; omega
    let mkOdd (n : ℕ) : ℕ :=
      Nat.ofDigits 10 ((List.range d).map fun j =>
        if j % 2 = 1 then 9 else (word n).getD (j / 2) 0).reverse
    let Dom := Finset.Ico (10 ^ (e - 1)) (10 ^ e)
    have hDom_card : Dom.card = 9 * 10 ^ (e - 1) := by
      dsimp [Dom]; rw [Nat.card_Ico]
      have hpow : 10 ^ e = 10 * 10 ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by dsimp [e]; omega, pow_succ']
      omega
    have hword_mk : ∀ n ∈ Dom,
        word (mkOdd n) = (List.range d).map fun j =>
          if j % 2 = 1 then 9 else (word n).getD (j / 2) 0 := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by decide)) hn.1
      have hlen_n : (word n).length = e := by
        unfold word; rw [List.length_reverse, Nat.length_digits 10 n (by decide) (by omega)]
        have := Nat.le_log_of_pow_le (b := 10) (by decide) hn.1
        have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hn.2
        omega
      let L := (List.range d).map fun j => if j % 2 = 1 then 9 else (word n).getD (j / 2) 0
      have hL_lt : ∀ x ∈ L, x < 10 := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hj
        split_ifs
        · decide
        · have hj2 : j / 2 < (word n).length := by dsimp [e] at hlen_n; omega
          rw [List.getD_eq_getElem _ _ hj2]
          exact word_digits_lt_ten n _ (List.getElem_mem _)
      have hL_ne : L ≠ [] := fun h => by have := congrArg List.length h; simp [L] at this; omega
      have hL_head : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hL_ne) ≠ 0 := by
        rw [List.getLast_reverse, List.head_eq_getElem_zero]
        have : L[0]'(List.length_pos_iff.mpr hL_ne) = (word n).getD 0 0 := by simp [L]
        rw [this]; exact lead (by omega)
      change word (Nat.ofDigits 10 L.reverse) = L
      unfold word
      rw [Nat.digits_ofDigits 10 (by decide) L.reverse (fun x hx => hL_lt x (List.mem_reverse.mp hx))
        (fun _ => hL_head), List.reverse_reverse]
    have hsub : Dom.image mkOdd ⊆ Att := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      have hw := hword_mk n hn
      have hlen_y : (word (mkOdd n)).length = d := by rw [hw]; simp
      have hy_hi : mkOdd n < 10 ^ d := by
        rw [← ofDigits_word_reverse (mkOdd n), ← hlen_y, ← List.length_reverse (as := word (mkOdd n))]
        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
          (fun x hx => word_digits_lt_ten _ x (List.mem_reverse.mp hx))
      have hy_pos : 1 ≤ mkOdd n := by
        by_contra h0
        have : mkOdd n = 0 := by omega
        rw [this] at hlen_y; simp [word] at hlen_y; omega
      have hy_lo : 10 ^ (d - 1) ≤ mkOdd n := by
        have hlog := Nat.length_digits 10 (mkOdd n) (by decide) (by omega)
        have hml : (Nat.digits 10 (mkOdd n)).length = d := by
          have := hlen_y; unfold word at this; rwa [List.length_reverse] at this
        have h1 : d - 1 = Nat.log 10 (mkOdd n) := by omega
        rw [h1]; exact Nat.pow_log_le_self 10 (by omega)
      have h9 : ∀ j < d, j % 2 = 1 → (word (mkOdd n)).getD j 0 = 9 := fun j hj hp => by
        rw [hw, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, if_pos hp]
      obtain ⟨i, hik, hai⟩ := hodd (mkOdd n) hy_lo hy_hi h9
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hai⟩
    have hinj : Set.InjOn mkOdd (Dom : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hword_mk n₁ (Finset.mem_coe.mp hn₁)
      have h2 := hword_mk n₂ (Finset.mem_coe.mp hn₂)
      rw [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
      have hlen1 : (word n₁).length = e := by
        have hpos : 1 ≤ n₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hn₁.1
        unfold word; rw [List.length_reverse, Nat.length_digits 10 n₁ (by decide) (by omega)]
        have := Nat.le_log_of_pow_le (b := 10) (by decide) hn₁.1
        have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hn₁.2; omega
      have hlen2 : (word n₂).length = e := by
        have hpos : 1 ≤ n₂ := le_trans (Nat.one_le_pow _ _ (by decide)) hn₂.1
        unfold word; rw [List.length_reverse, Nat.length_digits 10 n₂ (by decide) (by omega)]
        have := Nat.le_log_of_pow_le (b := 10) (by decide) hn₂.1
        have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hn₂.2; omega
      have hw_eq : word n₁ = word n₂ := by
        apply List.ext_getElem (by omega)
        intro t ht1 ht2
        have h12 : word (mkOdd n₁) = word (mkOdd n₂) := by rw [heq]
        rw [h1, h2] at h12
        have h2t : 2 * t < d := by dsimp [e] at hlen1; omega
        have hget := congrArg (fun l => l.getD (2 * t) 0) h12
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_map, List.getElem_map, List.getElem_range,
          if_neg (by omega), if_neg (by omega), show 2 * t / 2 = t by omega] at hget
        rwa [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hget
      rw [← ofDigits_word_reverse n₁, ← ofDigits_word_reverse n₂, hw_eq]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hDom_card] at hcard
    have hpow_le : 9 * 10 ^ (d / 2 - 1) ≤ 9 * 10 ^ (e - 1) :=
      Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · -- Construct `10^(d / 2)` distinct `d`-digit integers with all even-indexed digits `9`.
    let o := d / 2
    let mkEven (n : ℕ) : ℕ :=
      Nat.ofDigits 10 ((List.range d).map fun j =>
        if j % 2 = 0 then 9 else (n / 10 ^ (j / 2)) % 10).reverse
    let Dom := Finset.range (10 ^ o)
    have hword_mk : ∀ n ∈ Dom,
        word (mkEven n) = (List.range d).map fun j =>
          if j % 2 = 0 then 9 else (n / 10 ^ (j / 2)) % 10 := by
      intro n _
      let L := (List.range d).map fun j => if j % 2 = 0 then 9 else (n / 10 ^ (j / 2)) % 10
      have hL_lt : ∀ x ∈ L, x < 10 := by
        intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        split_ifs
        · decide
        · exact Nat.mod_lt _ (by decide)
      have hL_ne : L ≠ [] := fun h => by have := congrArg List.length h; simp [L] at this; omega
      have hL_head : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hL_ne) ≠ 0 := by
        rw [List.getLast_reverse, List.head_eq_getElem_zero]
        have : L[0]'(List.length_pos_iff.mpr hL_ne) = 9 := by simp [L]
        rw [this]; decide
      change word (Nat.ofDigits 10 L.reverse) = L
      unfold word
      rw [Nat.digits_ofDigits 10 (by decide) L.reverse (fun x hx => hL_lt x (List.mem_reverse.mp hx))
        (fun _ => hL_head), List.reverse_reverse]
    have hsub : Dom.image mkEven ⊆ Att := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      have hw := hword_mk n hn
      have hlen_y : (word (mkEven n)).length = d := by rw [hw]; simp
      have hy_hi : mkEven n < 10 ^ d := by
        rw [← ofDigits_word_reverse (mkEven n), ← hlen_y, ← List.length_reverse (as := word (mkEven n))]
        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
          (fun x hx => word_digits_lt_ten _ x (List.mem_reverse.mp hx))
      have hy_pos : 1 ≤ mkEven n := by
        by_contra h0
        have : mkEven n = 0 := by omega
        rw [this] at hlen_y; simp [word] at hlen_y; omega
      have hy_lo : 10 ^ (d - 1) ≤ mkEven n := by
        have hlog := Nat.length_digits 10 (mkEven n) (by decide) (by omega)
        have hml : (Nat.digits 10 (mkEven n)).length = d := by
          have := hlen_y; unfold word at this; rwa [List.length_reverse] at this
        have h1 : d - 1 = Nat.log 10 (mkEven n) := by omega
        rw [h1]; exact Nat.pow_log_le_self 10 (by omega)
      have h9 : ∀ j < d, j % 2 = 0 → (word (mkEven n)).getD j 0 = 9 := fun j hj hp => by
        rw [hw, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, if_pos hp]
      obtain ⟨i, hik, hai⟩ := heven (mkEven n) hy_lo hy_hi h9
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hai⟩
    have hinj : Set.InjOn mkEven (Dom : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hword_mk n₁ (Finset.mem_coe.mp hn₁)
      have h2 := hword_mk n₂ (Finset.mem_coe.mp hn₂)
      rw [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂
      have hdig_eq : ∀ t < o, (n₁ / 10 ^ t) % 10 = (n₂ / 10 ^ t) % 10 := fun t ht => by
        have h12 : word (mkEven n₁) = word (mkEven n₂) := by rw [heq]
        rw [h1, h2] at h12
        have h2t : 2 * t + 1 < d := by dsimp [o] at ht; omega
        have hget := congrArg (fun l => l.getD (2 * t + 1) 0) h12
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_map, List.getElem_map, List.getElem_range,
          if_neg (by omega), if_neg (by omega), show (2 * t + 1) / 2 = t by omega] at hget
        exact hget
      have hsplit_mod : ∀ (n k : ℕ), n % 10 ^ (k + 1) = n % 10 ^ k + 10 ^ k * ((n / 10 ^ k) % 10) := by
        intro n k
        have hpos : 0 < 10 ^ k := by positivity
        have h1' : n = 10 ^ k * (n / 10 ^ k) + n % 10 ^ k := (Nat.div_add_mod n (10 ^ k)).symm
        have h2' : n / 10 ^ k = 10 * ((n / 10 ^ k) / 10) + (n / 10 ^ k) % 10 := (Nat.div_add_mod (n / 10 ^ k) 10).symm
        have h3' : n = (n % 10 ^ k + 10 ^ k * ((n / 10 ^ k) % 10)) + 10 ^ (k + 1) * ((n / 10 ^ k) / 10) := by
          rw [pow_succ]; calc
            n = 10 ^ k * (10 * ((n / 10 ^ k) / 10) + (n / 10 ^ k) % 10) + n % 10 ^ k := by rw [← h2']; exact h1'
            _ = _ := by ring
        have hlt1 : n % 10 ^ k < 10 ^ k := Nat.mod_lt n hpos
        have hlt2 : (n / 10 ^ k) % 10 < 10 := Nat.mod_lt _ (by decide)
        have hlt_tot : n % 10 ^ k + 10 ^ k * ((n / 10 ^ k) % 10) < 10 ^ (k + 1) := by
          rw [pow_succ]
          have hmul : 10 ^ k * ((n / 10 ^ k) % 10 + 1) ≤ 10 ^ k * 10 := Nat.mul_le_mul_left _ (by omega)
          have hexp : 10 ^ k * ((n / 10 ^ k) % 10 + 1) = 10 ^ k * ((n / 10 ^ k) % 10) + 10 ^ k := by ring
          omega
        conv_lhs => rw [h3']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_tot]
      have hmod_all : ∀ k : ℕ, k ≤ o → n₁ % 10 ^ k = n₂ % 10 ^ k := by
        intro k hk_le
        induction k with
        | zero => simp [Nat.mod_one]
        | succ k ihk =>
          rw [hsplit_mod n₁ k, hsplit_mod n₂ k, ihk (by omega), hdig_eq k (by omega)]
      have hfin := hmod_all o le_rfl
      rwa [Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at hfin
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hpow : 10 ^ o = 10 * 10 ^ (d / 2 - 1) := by
      conv_lhs => rw [show o = (d / 2 - 1) + 1 by dsimp [o]; omega, pow_succ']
    omega

end
end Suffix303

#print axioms Suffix303.same_length_fiber_fits
#print axioms Suffix303.odd_cut_fiber_downward_closed
#print axioms Suffix303.even_cut_fiber_downward_closed
#print axioms Suffix303.missing_locks_larger_odd_sibling_even_cut
#print axioms Suffix303.missing_locks_larger_even_sibling_odd_cut
#print axioms Suffix303.missing_join_blocks_after_ten
#print axioms Suffix303.shellJoin_mem_missing
#print axioms Suffix303.all_nines_repunit_fiber_complete
#print axioms Suffix303.all_nines_repunit_no_dual_missing_nines
#print axioms Suffix303.all_nines_repunit_exp_arrival_lower_bound
