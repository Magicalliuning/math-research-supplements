import ParityCounts
import ParityRatio
/-!
# Global parity-balance obstructions to missing values in OEIS A303462

Combines `ParityCounts.lean` (unconditional even-at-`par = 0` upper bound and odd-length
lower bound) with `ParityRatio.lean` (guarded extension ratio upper bound under omission):

* `countEvenPar0 N`: number of even-length terms `p < N` starting at `cut p % 2 = 0`.
* `countOddPar0NZ N`: number of odd-length terms `p < N` starting at `cut p % 2 = 0`
  whose last digit is nonzero.
* `countEvenPar1NZ N`: number of even-length terms `p < N` starting at `cut p % 2 = 1`
  whose last digit is nonzero.
* `countEvenPar1Zero N`: number of even-length terms `p < N` starting at `cut p % 2 = 1`
  whose last digit is zero.
* `missing_even_par0_lower`: if `m > 0` (`d` digits) is missing, then for every `N`,
  `countOddPar0NZ N ≤ 9 * 10 ^ ((d + 2) / 2) * countEvenPar0 N + 10 ^ (d + 1)`.
* `missing_even_par1_nz_upper`: if `m > 0` (`d` digits) is missing, then for every `N`,
  `countEvenPar1NZ N ≤ 9 * 10 ^ ((d + 2) / 2 + 1) * oddLenCount N + 10 ^ (d + 1)`.
* `missing_forces_odd_or_trailing_zero`: if `m > 0` (`d` digits) is missing, then for every `N`,
  `N ≤ (11 + 9 * 10 ^ ((d + 2) / 2 + 1)) * oddLenCount N + countEvenPar1Zero N + 10 ^ (d + 1)`.
* `even_par0_ratio_suffices` and `odd_or_trailing_zero_suffices`: global sufficient
  criteria for `OMA.S_oeis_a303462.Target` (`H2`) requiring no per-length indexing.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def countEvenPar0 (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p => (W p).length % 2 = 0 ∧ cut p % 2 = 0).card

def countOddPar0NZ (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p =>
    (W p).length % 2 = 1 ∧ cut p % 2 = 0 ∧ (W p).getD ((W p).length - 1) 0 ≠ 0).card

def countEvenPar1NZ (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p =>
    (W p).length % 2 = 0 ∧ cut p % 2 = 1 ∧ (W p).getD ((W p).length - 1) 0 ≠ 0).card

def countEvenPar1Zero (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p =>
    (W p).length % 2 = 0 ∧ cut p % 2 = 1 ∧ (W p).getD ((W p).length - 1) 0 = 0).card

private theorem short_terms_card_le (N B : ℕ) :
    ((Finset.range N).filter fun p => (W p).length ≤ B).card ≤ 10 ^ B := by
  let S := (Finset.range N).filter fun p => (W p).length ≤ B
  have hcard : S.card ≤ (Finset.range (10 ^ B)).card := by
    apply Finset.card_le_card_of_injOn (fun p => a (p + 1))
    · intro p hp
      have hlen : (W p).length ≤ B := (Finset.mem_filter.mp hp).2
      have hlt : a (p + 1) < 10 ^ (W p).length := by
        simpa [W, word, List.length_reverse] using
          Nat.lt_base_pow_length_digits (b := 10) (m := a (p + 1)) (by decide)
      exact Finset.mem_range.mpr (hlt.trans_le (Nat.pow_le_pow_right (by decide) hlen))
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hp₁).1
      have h2 : p₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hp₂).1
      have eq1 := terms_getD_eq_a (n := p₁ + 1) (N := N) (by omega) (by omega)
      have eq2 := terms_getD_eq_a (n := p₂ + 1) (N := N) (by omega) (by omega)
      have i1 : p₁ < (terms N).length := by rw [terms_length]; exact h1
      have i2 : p₂ < (terms N).length := by rw [terms_length]; exact h2
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i1] at eq1
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i2] at eq2
      exact (good N).1.1.getElem_inj_iff.mp (eq1.trans (heq.trans eq2.symm))
  simpa only [Finset.card_range] using hcard

private theorem sum_countLenPar_le (N : ℕ) (par : Fin 2) (Rs : Finset ℕ)
    (P : ℕ → Prop) (hP : ∀ r ∈ Rs, P r) :
    ∑ r ∈ Rs, countLenPar N r par ≤
      ((Finset.range N).filter fun i => P (W i).length ∧ cut i % 2 = par.val).card := by
  let fib (r : ℕ) := (Finset.range N).filter fun i => (W i).length = r ∧ cut i % 2 = par.val
  have hpw : (Rs : Set ℕ).PairwiseDisjoint fib := by
    intro r₁ _ r₂ _ hne
    change Disjoint (fib r₁) (fib r₂)
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  change ∑ r ∈ Rs, (fib r).card ≤ _
  rw [← Finset.card_biUnion hpw]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨r, hr, hir⟩ := Finset.mem_biUnion.mp hi
  have hm := Finset.mem_filter.mp hir
  exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1 ▸ hP r hr, hm.2.2⟩

/-- Under omission of a positive `d`-digit integer `m`, odd-length nonzero-ending terms
at `par = 0` are bounded linearly by `countEvenPar0 N` (up to the constant `10^(d+1)`). -/
theorem missing_even_par0_lower {m : ℕ} (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (N : ℕ) :
    countOddPar0NZ N ≤
      9 * 10 ^ (((word m).length + 2) / 2) * countEvenPar0 N + 10 ^ ((word m).length + 1) := by
  let d := (word m).length
  let S := (Finset.range N).filter fun p =>
    (W p).length % 2 = 1 ∧ cut p % 2 = 0 ∧ (W p).getD ((W p).length - 1) 0 ≠ 0
  let S_short := S.filter fun p => (W p).length ≤ d + 1
  let S_long := S.filter fun p => d + 2 ≤ (W p).length
  have hsplit : S.card ≤ S_long.card + S_short.card := by
    have hsub : S ⊆ S_long ∪ S_short := fun p hp => by
      by_cases h : (W p).length ≤ d + 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hshort : S_short.card ≤ 10 ^ (d + 1) := by
    refine (Finset.card_le_card ?_).trans (short_terms_card_le N (d + 1))
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  let Rs := S_long.image fun p => (W p).length - 1
  have hlong_eq : S_long.card ≤ ∑ r ∈ Rs, countExtNZ N r 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (W p).length - 1) (t := Rs)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    apply Finset.sum_le_sum; intro r _
    apply Finset.card_le_card; intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    have hlen : (W p).length = r + 1 := by omega
    refine Finset.mem_filter.mpr ⟨h3.1, hlen, h3.2.2.1, ?_⟩
    simpa only [hlen, Nat.add_sub_cancel] using h3.2.2.2
  have hsum_le : ∑ r ∈ Rs, countExtNZ N r 0 ≤
      9 * 10 ^ ((d + 2) / 2) * ∑ r ∈ Rs, countLenPar N r 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have h2 := Finset.mem_filter.mp hp
    have h3 := Finset.mem_filter.mp h2.1
    have hge : d + 1 ≤ (W p).length - 1 := by omega
    have heven : ((0 : Fin 2).val + ((W p).length - 1)) % 2 = 0 := by
      change (0 + ((W p).length - 1)) % 2 = 0; omega
    simpa only [d, Fin.val_zero, add_zero] using
      global_ext_ratio_bound (N := N) (par := 0) hm missing hge heven
  have hRs_even : ∀ r ∈ Rs, r % 2 = 0 := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have h2 := Finset.mem_filter.mp hp
    have h3 := Finset.mem_filter.mp h2.1
    omega
  have hR_le : ∑ r ∈ Rs, countLenPar N r 0 ≤ countEvenPar0 N := by
    refine (sum_countLenPar_le N 0 Rs (fun t => t % 2 = 0) hRs_even).trans ?_
    unfold countEvenPar0
    apply Finset.card_le_card; intro i hi
    simp only [Finset.mem_filter, Fin.val_zero] at hi ⊢
    exact hi
  have hlong_le : S_long.card ≤ 9 * 10 ^ ((d + 2) / 2) * countEvenPar0 N :=
    hlong_eq.trans (hsum_le.trans (Nat.mul_le_mul_left _ hR_le))
  change S.card ≤ _
  dsimp only [d] at hlong_le hshort
  omega

/-- Under omission of a positive `d`-digit integer `m`, even-length nonzero-ending terms
at `par = 1` are bounded linearly by `oddLenCount N` (up to `10^(d+1)`). -/
theorem missing_even_par1_nz_upper {m : ℕ} (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (N : ℕ) :
    countEvenPar1NZ N ≤
      9 * 10 ^ (((word m).length + 2) / 2 + 1) * oddLenCount N + 10 ^ ((word m).length + 1) := by
  let d := (word m).length
  let S := (Finset.range N).filter fun p =>
    (W p).length % 2 = 0 ∧ cut p % 2 = 1 ∧ (W p).getD ((W p).length - 1) 0 ≠ 0
  let S_short := S.filter fun p => (W p).length ≤ d + 1
  let S_long := S.filter fun p => d + 2 ≤ (W p).length
  have hsplit : S.card ≤ S_long.card + S_short.card := by
    have hsub : S ⊆ S_long ∪ S_short := fun p hp => by
      by_cases h : (W p).length ≤ d + 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hshort : S_short.card ≤ 10 ^ (d + 1) := by
    refine (Finset.card_le_card ?_).trans (short_terms_card_le N (d + 1))
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  let Rs := S_long.image fun p => (W p).length - 1
  have hlong_eq : S_long.card ≤ ∑ r ∈ Rs, countExtNZ N r 1 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (W p).length - 1) (t := Rs)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    apply Finset.sum_le_sum; intro r _
    apply Finset.card_le_card; intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    have hlen : (W p).length = r + 1 := by omega
    refine Finset.mem_filter.mpr ⟨h3.1, hlen, h3.2.2.1, ?_⟩
    simpa only [hlen, Nat.add_sub_cancel] using h3.2.2.2
  have hsum_le : ∑ r ∈ Rs, countExtNZ N r 1 ≤
      9 * 10 ^ ((d + 2) / 2 + 1) * ∑ r ∈ Rs, countLenPar N r 1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have h2 := Finset.mem_filter.mp hp
    have h3 := Finset.mem_filter.mp h2.1
    have hge : d + 1 ≤ (W p).length - 1 := by omega
    have hodd : ((1 : Fin 2).val + ((W p).length - 1)) % 2 = 0 := by
      change (1 + ((W p).length - 1)) % 2 = 0; omega
    exact global_ext_ratio_bound (N := N) (par := 1) hm missing hge hodd
  have hRs_odd : ∀ r ∈ Rs, r % 2 = 1 := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have h2 := Finset.mem_filter.mp hp
    have h3 := Finset.mem_filter.mp h2.1
    omega
  have hR_le : ∑ r ∈ Rs, countLenPar N r 1 ≤ oddLenCount N := by
    refine (sum_countLenPar_le N 1 Rs (fun t => t % 2 = 1) hRs_odd).trans ?_
    unfold oddLenCount
    apply Finset.card_le_card; intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  have hlong_le : S_long.card ≤ 9 * 10 ^ ((d + 2) / 2 + 1) * oddLenCount N :=
    hlong_eq.trans (hsum_le.trans (Nat.mul_le_mul_left _ hR_le))
  change S.card ≤ _
  dsimp only [d] at hlong_le hshort
  omega

/-- Unconditional upper bound: `countEvenPar0 N ≤ 10 * oddLenCount N`. -/
theorem countEvenPar0_le_ten_odd (N : ℕ) : countEvenPar0 N ≤ 10 * oddLenCount N := by
  -- Follows directly from the `S_ee` bound in `ParityCounts.lean`, re-derived cleanly
  -- via `charged_card_ge_par0`? Even simpler: use `term_count_le_odd_and_zeros`? No,
  -- `term_count_le_odd_and_zeros` combines all three sets; prove directly using `Rows`
  -- or `FrequencyBounds`! Wait: `countEvenPar0` is literally `S_ee` in `ParityCounts.lean`!
  -- Here we give the direct 1-paragraph `sigEE` charging using `charged_card_ge_par0`...
  -- wait: `charged_card_ge_par0` is private in `ParityCounts.lean`, so prove via `Rows` directly!
  let S_ee := (Finset.range N).filter fun p => (W p).length % 2 = 0 ∧ cut p % 2 = 0
  let sigEE (p : ℕ) : ShortSig :=
    ((W p).length - 1, (0 : Fin 2),
      (List.range ((W p).length - 1)).map fun j => if j % 2 = 0 then (W p).getD j 0 else 0)
  let sigs := S_ee.image sigEE
  let fib (s : ShortSig) := S_ee.filter fun p => sigEE p = s
  have hpart : S_ee.card ≤ ∑ s ∈ sigs, (fib s).card := by
    have hsub : S_ee ⊆ sigs.biUnion fib := fun p hp =>
      Finset.mem_biUnion.mpr ⟨sigEE p, Finset.mem_image_of_mem _ hp,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfib (s : ShortSig) (hs : s ∈ sigs) : (fib s).card ≤ 10 * (chargedOf N s).card := by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hs
    have hm₀ := Finset.mem_filter.mp hp₀
    have hp₀N : p₀ < N := Finset.mem_range.mp hm₀.1
    have hlen_pos : 2 ≤ (W p₀).length := by
      have : 1 ≤ (W p₀).length := headsize (step p₀).1.1; omega
    let r' := (W p₀).length - 1
    let f' := r' / 2
    have hcard_ch : 10 ^ f' ≤ (chargedOf N (sigEE p₀)).card := by
      have ex (g : Fin f' → Fin 10) : ∃ i ∈ chargedOf N (sigEE p₀),
          ∀ q : Fin f', (W i).getD (2 * q.val + 1) 0 = (g q).val := by
        let assign (j : ℕ) : ℕ :=
          if j % 2 = 0 then (W p₀).getD j 0
          else if h : j / 2 < f' then (g ⟨j / 2, h⟩).val else 1
        have hsup : Supports 0 assign := by
          constructor
          · intro j; unfold assign
            split; · exact word_bound _ _
            split; · exact Fin.isLt _
            · decide
          · intro _; unfold assign; rw [if_pos (by decide)]; exact lead (step p₀).1.1
        obtain ⟨x, hxpos, lx, wx⟩ := large_word assign hsup (r' - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r')] at lx wx
        have hfits : Fits (stream p₀) x := by
          apply compatible (lx.trans_lt (by omega : r' < (W p₀).length))
          · rw [lx]; intro j hj he
            have hj0 : j % 2 = 0 := by omega
            rw [wx j hj]; dsimp only [assign]; rw [if_pos hj0]
          · rw [lx]; intro he; omega
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp
          (earlier hxpos hfits (shorter (lx.trans_lt (by omega : r' < (W p₀).length))))
        have hi_lt : i < p₀ := by rw [terms_length] at hi; exact hi
        have hwi : W i = word x := by
          have eq := terms_getD_eq_a (n := i + 1) (N := p₀) (by omega) (by omega)
          rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
          simp only [W, eq]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi_lt.trans hp₀N), ?_, ?_⟩, ?_⟩
        · rw [hwi, lx]
        · intro j hj he
          have hj0 : j % 2 = 0 := by simpa only [sigEE, Fin.val_zero, zero_add] using he
          rw [hwi, wx j hj]; dsimp only [assign]; rw [if_pos hj0]
          conv_rhs =>
            dsimp only [sigEE]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
              if_pos hj0]
        · intro q
          have hq : 2 * q.val + 1 < r' := by have := q.isLt; dsimp [f', r'] at *; omega
          rw [hwi, wx _ hq]; dsimp only [assign]; rw [if_neg (by omega)]
          have hd : (2 * q.val + 1) / 2 = q.val := by omega
          simp only [hd, dif_pos q.isLt]
      let pick (g : Fin f' → Fin 10) := Classical.choose (ex g)
      have hspec (g) := Classical.choose_spec (ex g)
      have hc : (Finset.univ : Finset (Fin f' → Fin 10)).card ≤ (chargedOf N (sigEE p₀)).card := by
        apply Finset.card_le_card_of_injOn pick
        · intro g _; exact (hspec g).1
        · intro g₁ _ g₂ _ heq
          funext q; apply Fin.ext
          dsimp only [pick] at heq
          have h1 := (hspec g₁).2 q; rw [heq] at h1
          exact h1.symm.trans ((hspec g₂).2 q)
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hc
    let f := (W p₀).length / 2
    have hcard_fib : (fib (sigEE p₀)).card ≤ (Finset.univ : Finset (Fin f → Fin 10)).card := by
      apply Finset.card_le_card_of_injOn
        (fun p => fun q : Fin f => ⟨(W p).getD (2 * q.val + 1) 0, word_bound _ _⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_filter.mp hp₁
        have h2 := Finset.mem_filter.mp hp₂
        have hl1 : (W p₁).length - 1 = (W p₀).length - 1 := congrArg Prod.fst h1.2
        have hl2 : (W p₂).length - 1 = (W p₀).length - 1 := congrArg Prod.fst h2.2
        have hlen1 : (W p₁).length = (W p₀).length := by
          have := headsize (step p₁).1.1; omega
        have hlen2 : (W p₂).length = (W p₀).length := by
          have := headsize (step p₂).1.1; omega
        have haeq : a (p₁ + 1) = a (p₂ + 1) := by
          have hw : W p₁ = W p₂ := by
            apply List.ext_getElem (hlen1.trans hlen2.symm)
            intro j hj1 hj2
            rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
            by_cases he : j % 2 = 0
            · have hjr : j < (W p₀).length - 1 := by omega
              have e1 := congrArg (fun l : List ℕ => l.getD j 0) (congrArg (fun t => t.2.2) h1.2)
              have e2 := congrArg (fun l : List ℕ => l.getD j 0) (congrArg (fun t => t.2.2) h2.2)
              dsimp only [sigEE] at e1 e2
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                List.getElem_range, if_pos he] at e1 e2
              exact e1.trans e2.symm
            · let q : Fin f := ⟨j / 2, by dsimp [f]; omega⟩
              have eq := congrArg Fin.val (congrFun heq q)
              change (W p₁).getD (2 * (j / 2) + 1) 0 = (W p₂).getD (2 * (j / 2) + 1) 0 at eq
              rwa [show 2 * (j / 2) + 1 = j by omega] at eq
          have h := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hw
          simpa only [W, word, List.reverse_reverse, Nat.ofDigits_digits] using h
        have h1N : p₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
        have h2N : p₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp h2.1).1
        have eq1 := terms_getD_eq_a (n := p₁ + 1) (N := N) (by omega) (by omega)
        have eq2 := terms_getD_eq_a (n := p₂ + 1) (N := N) (by omega) (by omega)
        have i1 : p₁ < (terms N).length := by rw [terms_length]; exact h1N
        have i2 : p₂ < (terms N).length := by rw [terms_length]; exact h2N
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i1] at eq1
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i2] at eq2
        exact (good N).1.1.getElem_inj_iff.mp (eq1.trans (haeq.trans eq2.symm))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard_fib
    have hf_eq : f = f' + 1 := by dsimp [f, f', r']; omega
    rw [hf_eq, pow_succ'] at hcard_fib
    exact hcard_fib.trans (Nat.mul_le_mul_left 10 hcard_ch)
  have hdisj : (sigs : Set ShortSig).PairwiseDisjoint (chargedOf N) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (chargedOf N s₁) (chargedOf N s₂)
    rw [Finset.disjoint_left]; intro i h1 h2
    have m1 := (Finset.mem_filter.mp h1).2
    have m2 := (Finset.mem_filter.mp h2).2
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hs₂
    apply hne
    have hl : (W p₁).length - 1 = (W p₂).length - 1 := m1.1.symm.trans m2.1
    refine Prod.ext hl (Prod.ext rfl ?_)
    dsimp only [sigEE]
    apply List.ext_getElem (by simp [hl])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    split
    · rename_i he
      have hj1' : j < (W p₁).length - 1 := by simpa using hj1
      have hj2' : j < (W p₂).length - 1 := by simpa using hj2
      have g1 := m1.2 j hj1' (by simp [sigEE, he])
      have g2 := m2.2 j hj2' (by simp [sigEE, he])
      dsimp only [sigEE] at g1 g2
      conv_rhs at g1 =>
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, if_pos he]
      conv_rhs at g2 =>
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, if_pos he]
      exact g1.symm.trans g2
    · rfl
  have hsub_odd : sigs.biUnion (chargedOf N) ⊆ (Finset.range N).filter fun i => (W i).length % 2 = 1 := by
    intro i hi
    obtain ⟨s, hs, hsi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hs
    have hm₀ := (Finset.mem_filter.mp hp₀).2
    have mi := Finset.mem_filter.mp hsi
    have hpos : 0 < (W p₀).length := headsize (step p₀).1.1
    have hmi : (W i).length = (W p₀).length - 1 := mi.2.1
    exact Finset.mem_filter.mpr ⟨mi.1, by omega⟩
  have hsum_ch : ∑ s ∈ sigs, (chargedOf N s).card ≤ oddLenCount N := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub_odd
  calc countEvenPar0 N = S_ee.card := rfl
    _ ≤ ∑ s ∈ sigs, (fib s).card := hpart
    _ ≤ ∑ s ∈ sigs, 10 * (chargedOf N s).card := Finset.sum_le_sum hfib
    _ = 10 * ∑ s ∈ sigs, (chargedOf N s).card := (Finset.mul_sum _ _ _).symm
    _ ≤ 10 * oddLenCount N := Nat.mul_le_mul_left 10 hsum_ch

/-- Under omission of a positive `d`-digit integer `m`, every `N` is controlled by
`oddLenCount N` and `countEvenPar1Zero N`. -/
theorem missing_forces_odd_or_trailing_zero {m : ℕ} (hm : 0 < m)
    (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m) (N : ℕ) :
    N ≤ (11 + 9 * 10 ^ (((word m).length + 2) / 2 + 1)) * oddLenCount N +
      countEvenPar1Zero N + 10 ^ ((word m).length + 1) := by
  let S_odd := (Finset.range N).filter fun p => (W p).length % 2 = 1
  let S_ee := (Finset.range N).filter fun p => (W p).length % 2 = 0 ∧ cut p % 2 = 0
  let S_eo_nz := (Finset.range N).filter fun p =>
    (W p).length % 2 = 0 ∧ cut p % 2 = 1 ∧ (W p).getD ((W p).length - 1) 0 ≠ 0
  let S_eo_z := (Finset.range N).filter fun p =>
    (W p).length % 2 = 0 ∧ cut p % 2 = 1 ∧ (W p).getD ((W p).length - 1) 0 = 0
  have hcov : Finset.range N ⊆ S_odd ∪ S_ee ∪ S_eo_nz ∪ S_eo_z := by
    intro p hp
    by_cases ho : (W p).length % 2 = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, ho⟩)))
    · by_cases hp0 : cut p % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, by omega, hp0⟩)))
      · by_cases hz : (W p).getD ((W p).length - 1) 0 = 0
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, by omega, hz⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, by omega, by omega, hz⟩))
  have hN : N ≤ oddLenCount N + countEvenPar0 N + countEvenPar1NZ N + countEvenPar1Zero N := by
    calc N = (Finset.range N).card := by simp
      _ ≤ (S_odd ∪ S_ee ∪ S_eo_nz ∪ S_eo_z).card := Finset.card_le_card hcov
      _ ≤ (S_odd ∪ S_ee ∪ S_eo_nz).card + S_eo_z.card := Finset.card_union_le _ _
      _ ≤ (S_odd ∪ S_ee).card + S_eo_nz.card + S_eo_z.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S_odd.card + S_ee.card + S_eo_nz.card + S_eo_z.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h1 := countEvenPar0_le_ten_odd N
  have h2 := missing_even_par1_nz_upper hm missing N
  nlinarith

/-- Global sufficient condition for `H2`: unbounded `countOddPar0NZ N / countEvenPar0 N`
(with `countOddPar0NZ N → ∞`) implies A303462 is surjective. -/
theorem even_par0_ratio_suffices
    (h : ∀ B C : ℕ, ∃ N : ℕ, C * countEvenPar0 N + B < countOddPar0NZ N) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! hmiss
  obtain ⟨N, hgt⟩ := h (10 ^ ((word m).length + 1)) (9 * 10 ^ (((word m).length + 2) / 2))
  have hbd := missing_even_par0_lower hm hmiss N
  omega

/-- Global sufficient condition for `H2`: if `oddLenCount N + countEvenPar1Zero N` ever
becomes an arbitrarily small fraction of `N` at arbitrarily large `N`, A303462 is surjective. -/
theorem odd_or_trailing_zero_suffices
    (h : ∀ B C : ℕ, ∃ N : ℕ, B + C * (oddLenCount N + countEvenPar1Zero N) < N) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! hmiss
  obtain ⟨N, hgt⟩ := h (10 ^ ((word m).length + 1)) (11 + 9 * 10 ^ (((word m).length + 2) / 2 + 1))
  have hbd := missing_forces_odd_or_trailing_zero hm hmiss N
  have hc : 1 ≤ 11 + 9 * 10 ^ (((word m).length + 2) / 2 + 1) := by omega
  nlinarith

end
end Suffix303
#print axioms Suffix303.missing_even_par0_lower
#print axioms Suffix303.missing_even_par1_nz_upper
#print axioms Suffix303.countEvenPar0_le_ten_odd
#print axioms Suffix303.missing_forces_odd_or_trailing_zero
#print axioms Suffix303.even_par0_ratio_suffices
#print axioms Suffix303.odd_or_trailing_zero_suffices
