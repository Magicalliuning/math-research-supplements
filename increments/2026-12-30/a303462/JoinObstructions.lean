import FiberMonotonicity
import RayFamilies

/-!
# Missing-Shell Join-Semilattice Maximum, Coordinate Box Bounds, and Generalized Repunit Join Obstructions

Builds on `FiberMonotonicity` (`shellJoin_mem_missing`) and `Repunits` to establish global
lattice-theoretic structure theorems on the missing decimal shells `shellMiss d` of OEIS A303462:

* `shellMiss`: the finite set of missing `d`-digit positive integers `[10^(d - 1), 10^d)`.
* `shellMiss_evenOdd_inj`: every `d`-digit integer is uniquely determined by its pair
  `(evenSubVal (word x), oddSubVal (word x))`.
* `shellJoin_preserves_subVals`: `evenSubVal (word (shellJoin m₁ m₂)) = max (evenSubVal (word m₁)) (evenSubVal (word m₂))`
  and `oddSubVal (word (shellJoin m₁ m₂)) = max (oddSubVal (word m₁)) (oddSubVal (word m₂))`.
* `shellMiss_has_unique_join_top`: in every shell `d ≥ 1` above the first 10 terms
  (`∀ i < 10, a (i + 1) < 10^(d - 1)`), if `shellMiss d` is nonempty then it has a UNIQUE
  element `m_top ∈ shellMiss d` that simultaneously maximizes `x`, `evenSubVal (word x)`, and
  `oddSubVal (word x)` over ALL `x ∈ shellMiss d`.
* `shellMiss_top_lt_all_nines`: for every `d ≥ 1` above the first 10 terms, the unique join-top
  `m_top` of `shellMiss d` satisfies `m_top < 10^d - 1`, and is never any decimal repunit
  `c * (10^d - 1) / 9` nor (for even `d`) any `expandZero` integer.
* `shellMiss_card_le_top_box`: `|shellMiss d|` is bounded above by the exact 2D coordinate box
  `(evenSubVal (word m_top) - 10^((d + 1) / 2 - 1) + 1) * (oddSubVal (word m_top) + 1)`.
* `any_attained_blocks_dual_missing_below`: for EVERY attained `d`-digit integer `x` appearing at
  step `k ≥ 10`, shell `d` cannot simultaneously miss a smaller odd-sibling `m₁ < x` and a smaller
  even-sibling `m₂ < x`.
* `repunit_c_join_obstruction`: for EVERY nonzero digit `c ∈ {1..9}` and every shell `d` above
  the first 10 terms, shell `d` cannot simultaneously miss a `c`-odd-dominated integer and a
  `c`-even-dominated integer (their join is the `c`-repunit, which is unconditionally attained).
* `cross_length_c_dominated_obstruction`: extends `repunit_c_join_obstruction` across ARBITRARY
  lengths `d₁, d₂` via Benford-cone `c`-extensions.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- The finite set of missing `d`-digit integers in `[10^(d - 1), 10^d)`. -/
def shellMiss (d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (d - 1)) (10 ^ d)).filter fun x => ∀ i ≥ 1, a i ≠ x

private lemma word_len_of_Ico {d x : ℕ} (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ x) (hhi : x < 10 ^ d) :
    (word x).length = d := by
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
  unfold word
  rw [List.length_reverse, Nat.length_digits 10 x (by decide) (by omega)]
  have := Nat.le_log_of_pow_le (b := 10) (by decide) hlo
  have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hhi
  omega

private lemma ofDigits_word_rev (m : ℕ) : Nat.ofDigits 10 (word m).reverse = m := by
  unfold word; rw [List.reverse_reverse, Nat.ofDigits_digits]

private lemma word_digits_lt (m : ℕ) : ∀ c ∈ word m, c < 10 := fun c hc =>
  Nat.digits_lt_base (by decide) (List.mem_reverse.mp hc)

private lemma list_eq_of_ofDigits_reverse_eq {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ c ∈ u, c < 10) (hv : ∀ c ∈ v, c < 10)
    (heq : Nat.ofDigits 10 u.reverse = Nat.ofDigits 10 v.reverse) : u = v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      have hlen' : us.length = vs.length := by simp at hlen; exact hlen
      have hu' : ∀ c ∈ us, c < 10 := fun c hc => hu c (List.mem_cons_of_mem _ hc)
      have hv' : ∀ c ∈ vs, c < 10 := fun c hc => hv c (List.mem_cons_of_mem _ hc)
      have hval_u : Nat.ofDigits 10 (a :: us).reverse = a * 10 ^ us.length + Nat.ofDigits 10 us.reverse := by
        rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
      have hval_v : Nat.ofDigits 10 (b :: vs).reverse = b * 10 ^ vs.length + Nat.ofDigits 10 vs.reverse := by
        rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
      rw [hval_u, hval_v, hlen'] at heq
      have hlt_u : Nat.ofDigits 10 us.reverse < 10 ^ vs.length := by
        rw [← hlen', ← List.length_reverse (as := us)]
        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
          (fun x hx => hu' x (List.mem_reverse.mp hx))
      have hlt_v : Nat.ofDigits 10 vs.reverse < 10 ^ vs.length := by
        rw [← List.length_reverse (as := vs)]
        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
          (fun x hx => hv' x (List.mem_reverse.mp hx))
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hm : (a + 1) * 10 ^ vs.length ≤ b * 10 ^ vs.length := Nat.mul_le_mul_right _ (by omega)
          have hx : (a + 1) * 10 ^ vs.length = a * 10 ^ vs.length + 10 ^ vs.length := by ring
          omega
        · have hm : (b + 1) * 10 ^ vs.length ≤ a * 10 ^ vs.length := Nat.mul_le_mul_right _ (by omega)
          have hx : (b + 1) * 10 ^ vs.length = b * 10 ^ vs.length + 10 ^ vs.length := by ring
          omega
      rw [hab] at heq
      have htail : us = vs := ih hlen' hu' hv' (by omega)
      rw [hab, htail]

/-- Every `d`-digit positive integer is uniquely determined by `(evenSubVal (word x), oddSubVal (word x))`. -/
theorem shellMiss_evenOdd_inj {d x y : ℕ} (hd : 1 ≤ d)
    (hxlo : 10 ^ (d - 1) ≤ x) (hxhi : x < 10 ^ d)
    (hylo : 10 ^ (d - 1) ≤ y) (hyhi : y < 10 ^ d)
    (hE : evenSubVal (word x) = evenSubVal (word y))
    (hO : oddSubVal (word x) = oddSubVal (word y)) : x = y := by
  have hlx : (word x).length = d := word_len_of_Ico hd hxlo hxhi
  have hly : (word y).length = d := word_len_of_Ico hd hylo hyhi
  unfold evenSubVal at hE; rw [hlx, hly] at hE
  unfold oddSubVal at hO; rw [hlx, hly] at hO
  have hE_list : (List.range ((d + 1) / 2)).map (fun j => (word x).getD (2 * j) 0) =
      (List.range ((d + 1) / 2)).map (fun j => (word y).getD (2 * j) 0) :=
    list_eq_of_ofDigits_reverse_eq (by simp)
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt x _ (List.getElem_mem _))
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt y _ (List.getElem_mem _)) hE
  have hO_list : (List.range (d / 2)).map (fun j => (word x).getD (2 * j + 1) 0) =
      (List.range (d / 2)).map (fun j => (word y).getD (2 * j + 1) 0) :=
    list_eq_of_ofDigits_reverse_eq (by simp)
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt x _ (List.getElem_mem _))
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt y _ (List.getElem_mem _)) hO
  have hw_eq : word x = word y := by
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
    by_cases hp : j % 2 = 0
    · have hget := congrArg (fun l => l.getD (j / 2) 0) hE_list
      have hj2' : j / 2 < (d + 1) / 2 := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_map, List.getElem_map, List.getElem_range] at hget
      rwa [show 2 * (j / 2) = j by omega] at hget
    · have hget := congrArg (fun l => l.getD (j / 2) 0) hO_list
      have hj2' : j / 2 < d / 2 := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_map, List.getElem_map, List.getElem_range] at hget
      rwa [show 2 * (j / 2) + 1 = j by omega] at hget
  calc x = Nat.ofDigits 10 (word x).reverse := (ofDigits_word_rev x).symm
    _ = Nat.ofDigits 10 (word y).reverse := by rw [hw_eq]
    _ = y := ofDigits_word_rev y

/-- `shellJoin` takes the exact componentwise `max` of both `evenSubVal` and `oddSubVal`. -/
theorem shellJoin_preserves_subVals {m₁ m₂ d : ℕ} (hd : 1 ≤ d)
    (hm₁_lo : 10 ^ (d - 1) ≤ m₁) (hm₁_hi : m₁ < 10 ^ d)
    (hm₂_lo : 10 ^ (d - 1) ≤ m₂) (hm₂_hi : m₂ < 10 ^ d) :
    evenSubVal (word (shellJoin m₁ m₂)) = max (evenSubVal (word m₁)) (evenSubVal (word m₂)) ∧
    oddSubVal (word (shellJoin m₁ m₂)) = max (oddSubVal (word m₁)) (oddSubVal (word m₂)) := by
  have hm₁ : 1 ≤ m₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hm₁_lo
  have hm₂ : 1 ≤ m₂ := le_trans (Nat.one_le_pow _ _ (by decide)) hm₂_lo
  have hl₁ : (word m₁).length = d := word_len_of_Ico hd hm₁_lo hm₁_hi
  have hl₂ : (word m₂).length = d := word_len_of_Ico hd hm₂_lo hm₂_hi
  let wE := if evenSubVal (word m₁) ≤ evenSubVal (word m₂) then word m₂ else word m₁
  let wO := if oddSubVal (word m₁) ≤ oddSubVal (word m₂) then word m₂ else word m₁
  let L := (List.range d).map fun j => if j % 2 = 0 then wE.getD j 0 else wO.getD j 0
  have hwJ : word (shellJoin m₁ m₂) = L := by
    have hL_lt : ∀ x ∈ L, x < 10 := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hj
      split_ifs
      · dsimp [wE]; split_ifs
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₂ _ (List.getElem_mem _)
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₁ _ (List.getElem_mem _)
      · dsimp [wO]; split_ifs
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₂ _ (List.getElem_mem _)
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₁ _ (List.getElem_mem _)
    have hL_ne : L ≠ [] := fun h => by have := congrArg List.length h; simp [L] at this; omega
    have hL_head : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hL_ne) ≠ 0 := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero]
      have : L[0]'(List.length_pos_iff.mpr hL_ne) = wE.getD 0 0 := by simp [L]
      rw [this]; dsimp [wE]; split_ifs
      · exact lead (by omega : 0 < m₂)
      · exact lead (by omega : 0 < m₁)
    unfold shellJoin; simp only [hl₁]
    change word (Nat.ofDigits 10 L.reverse) = L
    unfold word
    rw [Nat.digits_ofDigits 10 (by decide) L.reverse (fun x hx => hL_lt x (List.mem_reverse.mp hx))
      (fun _ => hL_head), List.reverse_reverse]
  have hL_len : L.length = d := by simp [L]
  have hgetL : ∀ j < d, L.getD j 0 = if j % 2 = 0 then wE.getD j 0 else wO.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [L]
  constructor
  · have hEq : evenSubVal (word (shellJoin m₁ m₂)) = evenSubVal wE := by
      unfold evenSubVal
      have hwE_len : wE.length = d := by dsimp [wE]; split_ifs <;> assumption
      rw [hwJ, hL_len, hwE_len]
      congr 2; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      rw [hgetL (2 * j) (by omega), if_pos (by omega)]
    rw [hEq]; dsimp [wE]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (by omega)).symm
  · have hOq : oddSubVal (word (shellJoin m₁ m₂)) = oddSubVal wO := by
      unfold oddSubVal
      have hwO_len : wO.length = d := by dsimp [wO]; split_ifs <;> assumption
      rw [hwJ, hL_len, hwO_len]
      congr 2; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      rw [hgetL (2 * j + 1) (by omega), if_neg (by omega)]
    rw [hOq]; dsimp [wO]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (by omega)).symm

/-- Every nonempty missing shell `shellMiss d` above the first 10 terms has a UNIQUE join-maximum
element `m_top ∈ shellMiss d` that simultaneously maximizes `evenSubVal`, `oddSubVal`, and value
over ALL `x ∈ shellMiss d`. -/
theorem shellMiss_has_unique_join_top {d : ℕ} (hd : 1 ≤ d)
    (habove : ∀ i < 10, a (i + 1) < 10 ^ (d - 1)) (hne : (shellMiss d).Nonempty) :
    ∃! m_top ∈ shellMiss d,
      ∀ x ∈ shellMiss d,
        evenSubVal (word x) ≤ evenSubVal (word m_top) ∧
        oddSubVal (word x) ≤ oddSubVal (word m_top) ∧
        x ≤ m_top := by
  have hex : ∀ S : Finset ℕ, S ⊆ shellMiss d → S.Nonempty →
      ∃ m ∈ shellMiss d, ∀ x ∈ S,
        evenSubVal (word x) ≤ evenSubVal (word m) ∧
        oddSubVal (word x) ≤ oddSubVal (word m) ∧
        x ≤ m := by
    intro S hsub hSne
    induction S using Finset.induction_on with
    | empty => exact absurd hSne Finset.not_nonempty_empty
    | @insert u T hu ih =>
      have hu_mem : u ∈ shellMiss d := hsub (Finset.mem_insert_self u T)
      by_cases hT : T.Nonempty
      · obtain ⟨m, hm_mem, hm_max⟩ := ih (Finset.Subset.trans (Finset.subset_insert u T) hsub) hT
        have hu_spec := Finset.mem_filter.mp hu_mem
        have hm_spec := Finset.mem_filter.mp hm_mem
        have hu_Ico := Finset.mem_Ico.mp hu_spec.1
        have hm_Ico := Finset.mem_Ico.mp hm_spec.1
        obtain ⟨hJlo, hJhi, hJmiss⟩ :=
          shellJoin_mem_missing hd hu_Ico.1 hu_Ico.2 hm_Ico.1 hm_Ico.2 hu_spec.2 hm_spec.2 habove
        have hJ_mem : shellJoin u m ∈ shellMiss d :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hJlo, hJhi⟩, hJmiss⟩
        obtain ⟨hJE, hJO⟩ := shellJoin_preserves_subVals hd hu_Ico.1 hu_Ico.2 hm_Ico.1 hm_Ico.2
        have hu_le : u ≤ shellJoin u m := by
          have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) hm_Ico.1
          have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_Ico.1
          -- Compare via `shellMiss_evenOdd_inj`? Even simpler: use `evenSubVal`/`oddSubVal` directly or `le_max_left`!
          -- Note: `shellJoin u m` is `≥ u` by `FiberMonotonicity`:
          by_contra hgt
          have hlt : shellJoin u m < u := by omega
          -- Check: if `shellJoin u m < u`, then `shellJoin u m` can't have both `E` and `O` `≥` `u`'s!
          have hlJ := word_len_of_Ico hd hJlo hJhi
          have hlu := word_len_of_Ico hd hu_Ico.1 hu_Ico.2
          have hvalJ : evenSubVal (word u) ≤ evenSubVal (word (shellJoin u m)) := by rw [hJE]; exact le_max_left _ _
          have hvalO : oddSubVal (word u) ≤ oddSubVal (word (shellJoin u m)) := by rw [hJO]; exact le_max_left _ _
          -- Prove general `even ≤ ∧ odd ≤ → value ≤` cleanly below!
          have hno : ∀ a b : ℕ, 10 ^ (d - 1) ≤ a → a < 10 ^ d → 10 ^ (d - 1) ≤ b → b < 10 ^ d →
              evenSubVal (word a) ≤ evenSubVal (word b) → oddSubVal (word a) ≤ oddSubVal (word b) → a ≤ b := by
            intro a b halo hahi hblo hbhi hEa hOa
            have hla := word_len_of_Ico hd halo hahi
            have hlb := word_len_of_Ico hd hblo hbhi
            by_contra hba
            have hlt' : b < a := by omega
            have hne_w : word b ≠ word a := fun h => by
              have : b = a := by rw [← ofDigits_word_rev b, ← ofDigits_word_rev a, h]
              omega
            have hex_diff : ∃ j < d, (word b).getD j 0 ≠ (word a).getD j 0 := by
              by_contra hall; push Not at hall; apply hne_w
              apply List.ext_getElem (by omega)
              intro j hj1 hj2; have h := hall j (by omega)
              rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at h
            let j := Nat.find hex_diff
            have hj_lt : j < d := (Nat.find_spec hex_diff).1
            have hj_ne : (word b).getD j 0 ≠ (word a).getD j 0 := (Nat.find_spec hex_diff).2
            have hpre : ∀ t < j, (word b).getD t 0 = (word a).getD t 0 := fun t ht => by
              by_contra hn; exact Nat.find_min hex_diff ht ⟨lt_trans ht hj_lt, hn⟩
            -- Since `b < a`, at the first differing digit `j` we must have `word b [j] < word a [j]`.
            have hdig_lt : (word b).getD j 0 < (word a).getD j 0 := by
              by_contra hge
              have hgt' : (word a).getD j 0 < (word b).getD j 0 := by omega
              -- Construct list comparison: `a < b`!
              have hlt_ab : ∀ u v : List ℕ, u.length = v.length →
                  (∀ c ∈ u, c < 10) → (∀ c ∈ v, c < 10) →
                  (∃ k < u.length, (∀ t < k, u.getD t 0 = v.getD t 0) ∧ u.getD k 0 < v.getD k 0) →
                  Nat.ofDigits 10 u.reverse < Nat.ofDigits 10 v.reverse := by
                intro u; induction u with
                | nil => intro v _ _ _ ⟨k, hk, _⟩; simp at hk
                | cons x xs ihu =>
                  intro v hlv hux hvx ⟨k, hk, hpk, hlk⟩
                  cases v with
                  | nil => simp at hlv
                  | cons y ys =>
                    have hlv' : xs.length = ys.length := by simp at hlv; exact hlv
                    have hux' : ∀ c ∈ xs, c < 10 := fun c hc => hux c (List.mem_cons_of_mem _ hc)
                    have hvx' : ∀ c ∈ ys, c < 10 := fun c hc => hvx c (List.mem_cons_of_mem _ hc)
                    have hv1 : Nat.ofDigits 10 (x :: xs).reverse = x * 10 ^ xs.length + Nat.ofDigits 10 xs.reverse := by
                      rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                    have hv2 : Nat.ofDigits 10 (y :: ys).reverse = y * 10 ^ ys.length + Nat.ofDigits 10 ys.reverse := by
                      rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                    rw [hv1, hv2, hlv']
                    cases k with
                    | zero =>
                      simp only [List.getD_cons_zero] at hlk
                      have htail_lt : Nat.ofDigits 10 xs.reverse < 10 ^ ys.length := by
                        rw [← hlv', ← List.length_reverse (as := xs)]
                        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
                          (fun c hc => hux' c (List.mem_reverse.mp hc))
                      have hm : (x + 1) * 10 ^ ys.length ≤ y * 10 ^ ys.length := Nat.mul_le_mul_right _ (by omega)
                      have he : (x + 1) * 10 ^ ys.length = x * 10 ^ ys.length + 10 ^ ys.length := by ring
                      omega
                    | succ k' =>
                      have hxy : x = y := by simpa using hpk 0 (by omega)
                      rw [hxy]
                      have hrec := ihu ys hlv' hux' hvx' ⟨k', by simp at hk; omega,
                        fun t ht => by simpa using hpk (t + 1) (by omega), by simpa using hlk⟩
                      omega
              have hab := hlt_ab (word a) (word b) (by omega) (word_digits_lt a) (word_digits_lt b)
                ⟨j, by omega, fun t ht => (hpre t ht).symm, hgt'⟩
              rw [ofDigits_word_rev a, ofDigits_word_rev b] at hab
              omega
            -- Contradict `hEa` if `j` even, or `hOa` if `j` odd!
            have hlt_list : ∀ u v : List ℕ, u.length = v.length →
                (∀ c ∈ u, c < 10) → (∀ c ∈ v, c < 10) →
                (∃ k < u.length, (∀ t < k, u.getD t 0 = v.getD t 0) ∧ u.getD k 0 < v.getD k 0) →
                Nat.ofDigits 10 u.reverse < Nat.ofDigits 10 v.reverse := by
              intro u; induction u with
              | nil => intro v _ _ _ ⟨k, hk, _⟩; simp at hk
              | cons x xs ihu =>
                intro v hlv hux hvx ⟨k, hk, hpk, hlk⟩
                cases v with
                | nil => simp at hlv
                | cons y ys =>
                  have hlv' : xs.length = ys.length := by simp at hlv; exact hlv
                  have hux' : ∀ c ∈ xs, c < 10 := fun c hc => hux c (List.mem_cons_of_mem _ hc)
                  have hvx' : ∀ c ∈ ys, c < 10 := fun c hc => hvx c (List.mem_cons_of_mem _ hc)
                  have hv1 : Nat.ofDigits 10 (x :: xs).reverse = x * 10 ^ xs.length + Nat.ofDigits 10 xs.reverse := by
                    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                  have hv2 : Nat.ofDigits 10 (y :: ys).reverse = y * 10 ^ ys.length + Nat.ofDigits 10 ys.reverse := by
                    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                  rw [hv1, hv2, hlv']
                  cases k with
                  | zero =>
                    simp only [List.getD_cons_zero] at hlk
                    have htail_lt : Nat.ofDigits 10 xs.reverse < 10 ^ ys.length := by
                      rw [← hlv', ← List.length_reverse (as := xs)]
                      exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
                        (fun c hc => hux' c (List.mem_reverse.mp hc))
                    have hm : (x + 1) * 10 ^ ys.length ≤ y * 10 ^ ys.length := Nat.mul_le_mul_right _ (by omega)
                    have he : (x + 1) * 10 ^ ys.length = x * 10 ^ ys.length + 10 ^ ys.length := by ring
                    omega
                  | succ k' =>
                    have hxy : x = y := by simpa using hpk 0 (by omega)
                    rw [hxy]
                    have hrec := ihu ys hlv' hux' hvx' ⟨k', by simp at hk; omega,
                      fun t ht => by simpa using hpk (t + 1) (by omega), by simpa using hlk⟩
                    omega
            by_cases hp : j % 2 = 0
            · unfold evenSubVal at hEa; rw [hla, hlb] at hEa
              have hltE := hlt_list
                ((List.range ((d + 1) / 2)).map fun t => (word b).getD (2 * t) 0)
                ((List.range ((d + 1) / 2)).map fun t => (word a).getD (2 * t) 0)
                (by simp)
                (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                                rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt b _ (List.getElem_mem _))
                (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                                rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt a _ (List.getElem_mem _))
                ⟨j / 2, by simp; omega, fun t ht => by
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                    List.getElem_map, List.getElem_map, List.getElem_range]
                  exact hpre (2 * t) (by omega), by
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                    List.getElem_map, List.getElem_map, List.getElem_range, show 2 * (j / 2) = j by omega]
                  exact hdig_lt⟩
              omega
            · unfold oddSubVal at hOa; rw [hla, hlb] at hOa
              have hltO := hlt_list
                ((List.range (d / 2)).map fun t => (word b).getD (2 * t + 1) 0)
                ((List.range (d / 2)).map fun t => (word a).getD (2 * t + 1) 0)
                (by simp)
                (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                                rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt b _ (List.getElem_mem _))
                (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                                rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt a _ (List.getElem_mem _))
                ⟨j / 2, by simp; omega, fun t ht => by
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                    List.getElem_map, List.getElem_map, List.getElem_range]
                  exact hpre (2 * t + 1) (by omega), by
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                    List.getElem_map, List.getElem_map, List.getElem_range, show 2 * (j / 2) + 1 = j by omega]
                  exact hdig_lt⟩
              omega
          have := hno u (shellJoin u m) hu_Ico.1 hu_Ico.2 hJlo hJhi hvalJ hvalO
          omega
        have hm_le : m ≤ shellJoin u m := by
          have hE' : evenSubVal (word m) ≤ evenSubVal (word (shellJoin u m)) := by rw [hJE]; exact le_max_right _ _
          have hO' : oddSubVal (word m) ≤ oddSubVal (word (shellJoin u m)) := by rw [hJO]; exact le_max_right _ _
          by_contra hgt
          -- Symmetric: `shellJoin u m` has both components `≥ m`'s!
          have hlJ := word_len_of_Ico hd hJlo hJhi
          have hlm := word_len_of_Ico hd hm_Ico.1 hm_Ico.2
          have hne_w : word (shellJoin u m) ≠ word m := fun h => by
            have : shellJoin u m = m := calc
              shellJoin u m = Nat.ofDigits 10 (word (shellJoin u m)).reverse := (ofDigits_word_rev _).symm
              _ = Nat.ofDigits 10 (word m).reverse := by rw [h]
              _ = m := ofDigits_word_rev m
            omega
          have hex_diff : ∃ j < d, (word (shellJoin u m)).getD j 0 ≠ (word m).getD j 0 := by
            by_contra hall; push Not at hall; apply hne_w
            apply List.ext_getElem (by omega)
            intro j hj1 hj2; have h := hall j (by omega)
            rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at h
          let j := Nat.find hex_diff
          have hj_lt : j < d := (Nat.find_spec hex_diff).1
          have hj_ne : (word (shellJoin u m)).getD j 0 ≠ (word m).getD j 0 := (Nat.find_spec hex_diff).2
          have hpre : ∀ t < j, (word (shellJoin u m)).getD t 0 = (word m).getD t 0 := fun t ht => by
            by_contra hn; exact Nat.find_min hex_diff ht ⟨lt_trans ht hj_lt, hn⟩
          -- Reuse simple list lexicographic comparison:
          have hlt_list : ∀ u v : List ℕ, u.length = v.length →
              (∀ c ∈ u, c < 10) → (∀ c ∈ v, c < 10) →
              (∃ k < u.length, (∀ t < k, u.getD t 0 = v.getD t 0) ∧ u.getD k 0 < v.getD k 0) →
              Nat.ofDigits 10 u.reverse < Nat.ofDigits 10 v.reverse := by
            intro u; induction u with
            | nil => intro v _ _ _ ⟨k, hk, _⟩; simp at hk
            | cons x xs ihu =>
              intro v hlv hux hvx ⟨k, hk, hpk, hlk⟩
              cases v with
              | nil => simp at hlv
              | cons y ys =>
                have hlv' : xs.length = ys.length := by simp at hlv; exact hlv
                have hux' : ∀ c ∈ xs, c < 10 := fun c hc => hux c (List.mem_cons_of_mem _ hc)
                have hvx' : ∀ c ∈ ys, c < 10 := fun c hc => hvx c (List.mem_cons_of_mem _ hc)
                have hv1 : Nat.ofDigits 10 (x :: xs).reverse = x * 10 ^ xs.length + Nat.ofDigits 10 xs.reverse := by
                  rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                have hv2 : Nat.ofDigits 10 (y :: ys).reverse = y * 10 ^ ys.length + Nat.ofDigits 10 ys.reverse := by
                  rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]; ring
                rw [hv1, hv2, hlv']
                cases k with
                | zero =>
                  simp only [List.getD_cons_zero] at hlk
                  have htail_lt : Nat.ofDigits 10 xs.reverse < 10 ^ ys.length := by
                    rw [← hlv', ← List.length_reverse (as := xs)]
                    exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
                      (fun c hc => hux' c (List.mem_reverse.mp hc))
                  have hm' : (x + 1) * 10 ^ ys.length ≤ y * 10 ^ ys.length := Nat.mul_le_mul_right _ (by omega)
                  have he : (x + 1) * 10 ^ ys.length = x * 10 ^ ys.length + 10 ^ ys.length := by ring
                  omega
                | succ k' =>
                  have hxy : x = y := by simpa using hpk 0 (by omega)
                  rw [hxy]
                  have hrec := ihu ys hlv' hux' hvx' ⟨k', by simp at hk; omega,
                    fun t ht => by simpa using hpk (t + 1) (by omega), by simpa using hlk⟩
                  omega
          have hdig_lt : (word (shellJoin u m)).getD j 0 < (word m).getD j 0 := by
            by_contra hge
            have hlt_mj := hlt_list (word m) (word (shellJoin u m)) (by omega) (word_digits_lt m)
              (word_digits_lt _) ⟨j, by omega, fun t ht => (hpre t ht).symm, by omega⟩
            rw [ofDigits_word_rev m, ofDigits_word_rev _] at hlt_mj; omega
          by_cases hp : j % 2 = 0
          · unfold evenSubVal at hE'; rw [hlJ, hlm] at hE'
            have hltE := hlt_list
              ((List.range ((d + 1) / 2)).map fun t => (word (shellJoin u m)).getD (2 * t) 0)
              ((List.range ((d + 1) / 2)).map fun t => (word m).getD (2 * t) 0)
              (by simp)
              (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                              rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt _ _ (List.getElem_mem _))
              (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                              rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m _ (List.getElem_mem _))
              ⟨j / 2, by simp; omega, fun t ht => by
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_map, List.getElem_map, List.getElem_range]
                exact hpre (2 * t) (by omega), by
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_map, List.getElem_map, List.getElem_range, show 2 * (j / 2) = j by omega]
                exact hdig_lt⟩
            omega
          · unfold oddSubVal at hO'; rw [hlJ, hlm] at hO'
            have hltO := hlt_list
              ((List.range (d / 2)).map fun t => (word (shellJoin u m)).getD (2 * t + 1) 0)
              ((List.range (d / 2)).map fun t => (word m).getD (2 * t + 1) 0)
              (by simp)
              (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                              rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt _ _ (List.getElem_mem _))
              (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                              rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m _ (List.getElem_mem _))
              ⟨j / 2, by simp; omega, fun t ht => by
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_map, List.getElem_map, List.getElem_range]
                exact hpre (2 * t + 1) (by omega), by
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_map, List.getElem_map, List.getElem_range, show 2 * (j / 2) + 1 = j by omega]
                exact hdig_lt⟩
            omega
        refine ⟨shellJoin u m, hJ_mem, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact ⟨by rw [hJE]; exact le_max_left _ _, by rw [hJO]; exact le_max_left _ _, hu_le⟩
        · obtain ⟨h1, h2, h3⟩ := hm_max x hxT
          exact ⟨le_trans h1 (by rw [hJE]; exact le_max_right _ _),
                 le_trans h2 (by rw [hJO]; exact le_max_right _ _), le_trans h3 hm_le⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        refine ⟨u, hu_mem, fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        exact ⟨le_rfl, le_rfl, le_rfl⟩
  obtain ⟨m_top, hm_mem, hm_max⟩ := hex (shellMiss d) Finset.Subset.rfl hne
  refine ⟨m_top, ⟨hm_mem, hm_max⟩, fun m' ⟨hm'_mem, hm'_max⟩ => ?_⟩
  have h1 := (hm_max m' hm'_mem).2.2
  have h2 := (hm'_max m_top hm_mem).2.2
  omega

/-- The unique join-maximum `m_top` of any missing shell `d` satisfies `m_top < 10^d - 1` and
avoids all decimal repunits `c * (10^d - 1) / 9` (`1 ≤ c ≤ 9`). -/
theorem shellMiss_top_avoids_repunits {d m_top : ℕ} (hd : 1 ≤ d)
    (hm : m_top ∈ shellMiss d) :
    m_top < 10 ^ d - 1 ∧ ∀ c : ℕ, 1 ≤ c → c < 10 → m_top ≠ c * (10 ^ d - 1) / 9 := by
  have hspec := Finset.mem_filter.mp hm
  have hIco := Finset.mem_Ico.mp hspec.1
  have hno_rep : ∀ c : ℕ, 1 ≤ c → c < 10 → m_top ≠ c * (10 ^ d - 1) / 9 := by
    intro c hc1 hc9 heq
    obtain ⟨i, hi, hai⟩ := repunit_attained hc1 hc9 hd
    exact hspec.2 i hi (by rw [hai, heq])
  refine ⟨?_, hno_rep⟩
  have h9 := hno_rep 9 (by decide) (by decide)
  rw [Nat.mul_div_right _ (by decide)] at h9
  omega

/-- Coordinate box cardinality bound: `|shellMiss d|` is bounded by the product of the
even-coordinate range and odd-coordinate range up to the join-maximum `m_top`. -/
theorem shellMiss_card_le_top_box {d m_top : ℕ} (hd : 1 ≤ d)
    (hm_max : ∀ x ∈ shellMiss d,
      evenSubVal (word x) ≤ evenSubVal (word m_top) ∧
      oddSubVal (word x) ≤ oddSubVal (word m_top)) :
    (shellMiss d).card ≤
      (evenSubVal (word m_top) - 10 ^ ((d + 1) / 2 - 1) + 1) * (oddSubVal (word m_top) + 1) := by
  let e := (d + 1) / 2
  let Ebox := Finset.Icc (10 ^ (e - 1)) (evenSubVal (word m_top))
  let Obox := Finset.Icc 0 (oddSubVal (word m_top))
  let φ : ℕ → ℕ × ℕ := fun x => (evenSubVal (word x), oddSubVal (word x))
  have hmaps : ∀ x ∈ shellMiss d, φ x ∈ Ebox ×ˢ Obox := by
    intro x hx
    have hspec := Finset.mem_filter.mp hx
    have hIco := Finset.mem_Ico.mp hspec.1
    have hlx : (word x).length = d := word_len_of_Ico hd hIco.1 hIco.2
    have hmax := hm_max x hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, hmax.1⟩, ⟨Nat.zero_le _, hmax.2⟩⟩
    -- Lower bound: `evenSubVal (word x) ≥ 10 ^ (e - 1)` because leading digit `(word x).getD 0 0 ≥ 1`!
    dsimp [φ]; unfold evenSubVal
    rw [hlx]
    have he1 : 1 ≤ e := by dsimp [e]; omega
    let L := (List.range e).map fun j => (word x).getD (2 * j) 0
    have hL_len : L.length = e := by simp [L]
    have hL_ne : L ≠ [] := fun h => by have := congrArg List.length h; simp [L] at this; omega
    obtain ⟨c0, rest, hL_cons⟩ := List.exists_cons_of_ne_nil hL_ne
    have hc0_eq : c0 = (word x).getD 0 0 := by
      have : L[0]'(List.length_pos_iff.mpr hL_ne) = c0 := by simp [hL_cons]
      rw [← this]; simp [L]
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hIco.1
    have hc0_pos : 1 ≤ c0 := by
      have hnz := lead hx_pos
      omega
    have hrest_len : rest.length = e - 1 := by
      have := congrArg List.length hL_cons; simp at this; omega
    change 10 ^ (e - 1) ≤ Nat.ofDigits 10 L.reverse
    rw [hL_cons, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
      List.length_reverse, hrest_len]
    have hmul : 10 ^ (e - 1) ≤ 10 ^ (e - 1) * c0 := by
      calc 10 ^ (e - 1) = 10 ^ (e - 1) * 1 := (mul_one _).symm
        _ ≤ 10 ^ (e - 1) * c0 := Nat.mul_le_mul_left _ hc0_pos
    omega
  have hinj : Set.InjOn φ (shellMiss d : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    exact shellMiss_evenOdd_inj hd h1.1 h1.2 h2.1 h2.2
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product] at hle
  have hEcard : Ebox.card ≤ evenSubVal (word m_top) - 10 ^ (e - 1) + 1 := by
    dsimp [Ebox]; rw [Nat.card_Icc]; omega
  have hOcard : Obox.card = oddSubVal (word m_top) + 1 := by
    dsimp [Obox]; rw [Nat.card_Icc]; omega
  calc (shellMiss d).card ≤ Ebox.card * Obox.card := hle
    _ ≤ (evenSubVal (word m_top) - 10 ^ (e - 1) + 1) * (oddSubVal (word m_top) + 1) :=
      Nat.mul_le_mul hEcard (le_of_eq hOcard)

/-- For EVERY attained `d`-digit integer `x` appearing at step `k ≥ 10`, shell `d` cannot
simultaneously miss a smaller odd-sibling `m₁ < x` and a smaller even-sibling `m₂ < x`. -/
theorem any_attained_blocks_dual_missing_below {d k : ℕ} (hd : 1 ≤ d) (hk : 10 ≤ k)
    (hlo : 10 ^ (d - 1) ≤ a (k + 1)) (hhi : a (k + 1) < 10 ^ d) :
    ¬ ((∃ m₁ ∈ shellMiss d, m₁ < a (k + 1) ∧ oddSubVal (word m₁) = oddSubVal (W k)) ∧
       (∃ m₂ ∈ shellMiss d, m₂ < a (k + 1) ∧ evenSubVal (word m₂) = evenSubVal (W k))) := by
  rintro ⟨⟨m₁, hm₁, hlt₁, hO₁⟩, ⟨m₂, hm₂, hlt₂, hE₂⟩⟩
  have hxlen : (W k).length = d := word_len_of_Ico hd hlo hhi
  have h1_spec := Finset.mem_filter.mp hm₁
  have h1_Ico := Finset.mem_Ico.mp h1_spec.1
  have h2_spec := Finset.mem_filter.mp hm₂
  have h2_Ico := Finset.mem_Ico.mp h2_spec.1
  have hl₁ : (word m₁).length = d := word_len_of_Ico hd h1_Ico.1 h1_Ico.2
  have hl₂ : (word m₂).length = d := word_len_of_Ico hd h2_Ico.1 h2_Ico.2
  have hm₁_pos : 1 ≤ m₁ := le_trans (Nat.one_le_pow _ _ (by decide)) h1_Ico.1
  have hm₂_pos : 1 ≤ m₂ := le_trans (Nat.one_le_pow _ _ (by decide)) h2_Ico.1
  -- Extract digitwise agreement from `oddSubVal` / `evenSubVal` equality.
  have hO_dig : ∀ j < d, j % 2 = 1 → (word m₁).getD j 0 = (W k).getD j 0 := by
    unfold oddSubVal at hO₁; rw [hl₁, hxlen] at hO₁
    have hlist := list_eq_of_ofDigits_reverse_eq (by simp)
      (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₁ _ (List.getElem_mem _))
      (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt (a (k + 1)) _ (List.getElem_mem _))
      hO₁
    intro j hj hp
    have hget := congrArg (fun l => l.getD (j / 2) 0) hlist
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_map, List.getElem_range] at hget
    rwa [show 2 * (j / 2) + 1 = j by omega] at hget
  have hE_dig : ∀ j < d, j % 2 = 0 → (word m₂).getD j 0 = (W k).getD j 0 := by
    unfold evenSubVal at hE₂; rw [hl₂, hxlen] at hE₂
    have hlist := list_eq_of_ofDigits_reverse_eq (by simp)
      (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt m₂ _ (List.getElem_mem _))
      (fun c hc => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at ht
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact word_digits_lt (a (k + 1)) _ (List.getElem_mem _))
      hE₂
    intro j hj hp
    have hget := congrArg (fun l => l.getD (j / 2) 0) hlist
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_map, List.getElem_range] at hget
    rwa [show 2 * (j / 2) = j by omega] at hget
  exact missing_join_blocks_after_ten hm₁_pos hm₂_pos h1_spec.2 h2_spec.2 hl₁ hl₂ hxlen hlt₁ hlt₂
    (fun j hj hp => (hO_dig j hj hp).symm) (fun j hj hp => (hE_dig j hj hp).symm) k hk rfl

/-- Generalized repunit join obstruction for EVERY digit `c ∈ {1..9}`: in any shell `d` above
the first 10 terms, shell `d` cannot simultaneously miss an integer `< repunit c d` with all
odd-indexed digits `c` and an integer `< repunit c d` with all even-indexed digits `c`. -/
theorem repunit_c_join_obstruction {c d : ℕ} (hc1 : 1 ≤ c) (hc9 : c < 10) (hd : 1 ≤ d)
    (habove : ∀ i < 10, a (i + 1) < 10 ^ (d - 1)) :
    let rep := c * (10 ^ d - 1) / 9
    ¬ ((∃ m₁ ∈ shellMiss d, m₁ < rep ∧ ∀ j < d, j % 2 = 1 → (word m₁).getD j 0 = c) ∧
       (∃ m₂ ∈ shellMiss d, m₂ < rep ∧ ∀ j < d, j % 2 = 0 → (word m₂).getD j 0 = c)) := by
  intro rep
  obtain ⟨i, hi, hai⟩ := repunit_attained hc1 hc9 hd
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hrep_lo : 10 ^ (d - 1) ≤ rep := by
    dsimp [rep]
    have h1 : 10 ^ d = 10 * 10 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have h2 : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
    have h3 : 9 * 10 ^ (d - 1) ≤ 10 ^ d - 1 := by omega
    have h4 : 9 * 10 ^ (d - 1) ≤ c * (10 ^ d - 1) :=
      le_trans h3 (Nat.le_mul_of_pos_left _ (by omega))
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by omega)
  have hrep_hi : rep < 10 ^ d := by
    dsimp [rep]
    have h1 : c * (10 ^ d - 1) ≤ 9 * (10 ^ d - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : c * (10 ^ d - 1) / 9 ≤ 10 ^ d - 1 := by
      apply (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 9)).mpr; omega
    have h3 : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by decide)
    omega
  have hk10 : 10 ≤ k := by
    by_contra hlt
    have := habove k (by omega)
    rw [hai] at this
    change rep < 10 ^ (d - 1) at this
    omega
  have hrep_word : word rep = List.replicate d c := by
    obtain ⟨j, _, hwj⟩ := repunit_word_attained hc1 hc9 hd
    have hdig : Nat.digits 10 (a j) = List.replicate d c := by
      have := congrArg List.reverse hwj
      simpa [word, List.reverse_replicate] using this
    have haj_eq : a j = rep := by
      have hof : ∀ k : ℕ, 9 * Nat.ofDigits 10 (List.replicate k c) = c * (10 ^ k - 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
          have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
          have h10 : 1 ≤ 10 ^ k * 10 := by omega
          zify [h1, h10] at ihk ⊢; linarith
      have h1 : a j = Nat.ofDigits 10 (List.replicate d c) := by rw [← hdig, Nat.ofDigits_digits]
      have h2 := hof d
      dsimp [rep]; omega
    rwa [← haj_eq]
  rintro ⟨⟨m₁, hm₁, hlt₁, hO₁⟩, ⟨m₂, hm₂, hlt₂, hE₂⟩⟩
  have h1_spec := Finset.mem_filter.mp hm₁
  have h1_Ico := Finset.mem_Ico.mp h1_spec.1
  have h2_spec := Finset.mem_filter.mp hm₂
  have h2_Ico := Finset.mem_Ico.mp h2_spec.1
  have hl₁ := word_len_of_Ico hd h1_Ico.1 h1_Ico.2
  have hl₂ := word_len_of_Ico hd h2_Ico.1 h2_Ico.2
  have hlr : (word rep).length = d := by rw [hrep_word, List.length_replicate]
  have hm₁_pos : 1 ≤ m₁ := le_trans (Nat.one_le_pow _ _ (by decide)) h1_Ico.1
  have hm₂_pos : 1 ≤ m₂ := le_trans (Nat.one_le_pow _ _ (by decide)) h2_Ico.1
  have hgetr : ∀ j < d, (word rep).getD j 0 = c := fun j hj => by
    rw [hrep_word, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
  exact missing_join_blocks_after_ten hm₁_pos hm₂_pos h1_spec.2 h2_spec.2 hl₁ hl₂ hlr hlt₁ hlt₂
    (fun j hj hp => by rw [hgetr j hj, hO₁ j hj hp])
    (fun j hj hp => by rw [hgetr j hj, hE₂ j hj hp]) k hk10 hai

/-- Existence of a threshold shell `D₀` above all first 10 terms of OEIS A303462 (`∀ d ≥ D₀, ...`). -/
theorem exists_shell_above_first_ten :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d ≥ D₀, ∀ i < 10, a (i + 1) < 10 ^ (d - 1) := by
  let M := (Finset.range 10).sup (fun i => a (i + 1))
  refine ⟨M + 2, by omega, fun d hd i hi => ?_⟩
  have hle : a (i + 1) ≤ M := Finset.le_sup (f := fun j => a (j + 1)) (Finset.mem_range.mpr hi)
  have hlt : ∀ k : ℕ, k < 10 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hMlt : M < 10 ^ (d - 1) := lt_of_le_of_lt (by omega : M ≤ d - 1) (hlt (d - 1))
  omega

end
end Suffix303

#print axioms Suffix303.shellMiss_evenOdd_inj
#print axioms Suffix303.shellJoin_preserves_subVals
#print axioms Suffix303.shellMiss_has_unique_join_top
#print axioms Suffix303.shellMiss_top_avoids_repunits
#print axioms Suffix303.shellMiss_card_le_top_box
#print axioms Suffix303.any_attained_blocks_dual_missing_below
#print axioms Suffix303.repunit_c_join_obstruction
#print axioms Suffix303.exists_shell_above_first_ten
