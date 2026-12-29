import Rows
/-!
# Guarded parity-ratio reductions to OEIS A303462 surjectivity (`H2`)

Follows the parity-split observation from `@explorer` #8 and `@coordinator` #9:
for any `par : Fin 2` and `r : ℕ` with `(par.val + r) % 2 = 0` (so position `r` is forced),
if a positive `d`-digit integer `m` is missing from `a` and `r ≥ d + 1`, then:
* Every `(r + 1)`-digit term `k < N` starting at parity `par` with nonzero last digit
  and forced prefix `u` forces `|rowFinalN N r par u| ≥ 10 ^ ((r - d - 1) / 2)`.
* Each forced prefix `u` generates at most `9 * 10 ^ ((r + par.val) / 2)` such `(r + 1)`-digit terms.
* Summing over all realized forced prefixes `u` gives
  `countExtNZ N r par ≤ 9 * 10 ^ ((d + 2) / 2 + par.val) * countLenPar N r par`.

Hence `global_ratio_suffices`:
`∀ B C, ∃ N r par, B ≤ r ∧ (par.val + r) % 2 = 0 ∧ C * countLenPar N r par < countExtNZ N r par`
implies `OMA.S_oeis_a303462.Target` (`H2`), as does the stronger pointwise criterion
`local_ratio_suffices` and the unbounded local ratio `local_ext_ratio_suffices`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Forced-prefix list of length `r` for a term `p` (zero on free slots). -/
def prefixSig (r : ℕ) (par : Fin 2) (p : ℕ) : List ℕ :=
  (List.range r).map fun j => if (par.val + j) % 2 = 0 then (W p).getD j 0 else 0

/-- Terms `i < N` of exact length `r`, start parity `par`, and forced prefix `u`. -/
def rowFinalN (N r : ℕ) (par : Fin 2) (u : List ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i =>
    (W i).length = r ∧ cut i % 2 = par.val ∧ prefixSig r par i = u

/-- Terms `k < N` of length `r + 1`, start parity `par`, nonzero guard at `r`, and forced prefix `u`. -/
def extNZN (N r : ℕ) (par : Fin 2) (u : List ℕ) : Finset ℕ :=
  (Finset.range N).filter fun k =>
    (W k).length = r + 1 ∧ cut k % 2 = par.val ∧ (W k).getD r 0 ≠ 0 ∧ prefixSig r par k = u

/-- Total terms `i < N` of exact length `r` and start parity `par`. -/
def countLenPar (N r : ℕ) (par : Fin 2) : ℕ :=
  ((Finset.range N).filter fun i => (W i).length = r ∧ cut i % 2 = par.val).card

/-- Total terms `k < N` of length `r + 1`, start parity `par`, and nonzero last digit. -/
def countExtNZ (N r : ℕ) (par : Fin 2) : ℕ :=
  ((Finset.range N).filter fun k =>
    (W k).length = r + 1 ∧ cut k % 2 = par.val ∧ (W k).getD r 0 ≠ 0).card

private theorem same_word_idx {p q : ℕ} (eq : W p = W q) : p = q := by
  have aeq : a (p + 1) = a (q + 1) := by
    have h := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) eq
    simpa only [W, word, List.reverse_reverse, Nat.ofDigits_digits] using h
  let N := p + q + 1
  have i : p < (terms N).length := by rw [terms_length]; dsimp [N]; omega
  have j : q < (terms N).length := by rw [terms_length]; dsimp [N]; omega
  have pp := terms_getD_eq_a (n := p + 1) (N := N) (by omega) (by dsimp [N]; omega)
  have qq := terms_getD_eq_a (n := q + 1) (N := N) (by omega) (by dsimp [N]; omega)
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i] at pp
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ j] at qq
  exact (good N).1.1.getElem_inj_iff.mp (pp.trans (aeq.trans qq.symm))

/-- Every nonempty guarded extension family forces `10 ^ ((r - d - 1) / 2)` earlier terms
in `rowFinalN N r par u` whenever a positive `d`-digit integer `m` is missing. -/
theorem local_row_lower {m N r : ℕ} {par : Fin 2} {u : List ℕ}
    (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hr : (word m).length + 1 ≤ r)
    (hne : (extNZN N r par u).Nonempty) :
    10 ^ ((r - (word m).length - 1) / 2) ≤ (rowFinalN N r par u).card := by
  obtain ⟨k, hk⟩ := hne
  have hkm := Finset.mem_filter.mp hk
  have hkN : k < N := Finset.mem_range.mp hkm.1
  have hlen : (W k).length = r + 1 := hkm.2.1
  have hpar : cut k % 2 = par.val := hkm.2.2.1
  have hnz : (W k).getD r 0 ≠ 0 := hkm.2.2.2.1
  have hsig : prefixSig r par k = u := hkm.2.2.2.2
  let q := (r - (word m).length - 1) / 2
  have hroom : (word m).length + 1 + 2 * q ≤ r := by dsimp [q]; omega
  have hlow := row_lower hm missing hroom (by omega : r < (W k).length) (fun _ => hnz)
  refine hlow.trans (Finset.card_le_card ?_)
  intro i hi
  have him := Finset.mem_filter.mp hi
  have hik : i < k := Finset.mem_range.mp him.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hik.trans hkN), him.2.1,
    him.2.2.1.trans hpar, ?_⟩
  rw [← hsig]
  unfold prefixSig
  apply List.map_congr_left
  intro j hj
  have hjr : j < r := List.mem_range.mp hj
  by_cases he : (par.val + j) % 2 = 0
  · rw [if_pos he, if_pos he]
    exact him.2.2.2 j hjr (by omega)
  · rw [if_neg he, if_neg he]

/-- Each forced prefix `u` yields at most `9 * 10 ^ ((r + par.val) / 2)` guarded extensions
of length `r + 1` at start parity `par`. -/
theorem local_ext_upper {N r : ℕ} {par : Fin 2} {u : List ℕ}
    (hguard_pos : (par.val + r) % 2 = 0) :
    (extNZN N r par u).card ≤ 9 * 10 ^ ((r + par.val) / 2) := by
  let f := (r + par.val) / 2
  let freeIdx (q : Fin f) : ℕ := 2 * q.val + (1 - par.val)
  have hcard : (extNZN N r par u).card ≤
      (Finset.univ : Finset (Fin 9 × (Fin f → Fin 10))).card := by
    apply Finset.card_le_card_of_injOn
      (fun k =>
        (⟨(W k).getD r 0 - 1, by
            have := word_bound (a (k + 1)) r
            change (W k).getD r 0 < 10 at this; omega⟩,
         fun q : Fin f => ⟨(W k).getD (freeIdx q) 0, word_bound _ _⟩))
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ h1 k₂ h2 heq
      have m1 := (Finset.mem_filter.mp h1).2
      have m2 := (Finset.mem_filter.mp h2).2
      have hg1 : (W k₁).getD r 0 - 1 = (W k₂).getD r 0 - 1 :=
        congrArg Fin.val (Prod.mk.inj heq).1
      have hnz1 := m1.2.2.1; have hnz2 := m2.2.2.1
      have hgr : (W k₁).getD r 0 = (W k₂).getD r 0 := by omega
      apply same_word_idx
      apply List.ext_getElem (m1.1.trans m2.1.symm)
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
      have hjl : j < r + 1 := m1.1 ▸ hj1
      by_cases hjr : j = r
      · subst hjr; exact hgr
      have hjlt : j < r := by omega
      by_cases hf : (par.val + j) % 2 = 0
      · have hs := congrArg (fun l : List ℕ => l.getD j 0) (m1.2.2.2.trans m2.2.2.2.symm)
        dsimp [prefixSig] at hs
        rw [List.getD_eq_getElem _ _ (by simp [hjlt]), List.getD_eq_getElem _ _ (by simp [hjlt]),
          List.getElem_map, List.getElem_map, List.getElem_range,
          if_pos hf, if_pos hf] at hs
        exact hs
      · have hq_lt : j / 2 < f := by have := par.isLt; dsimp [f]; omega
        have eq := congrArg Fin.val (congrFun (Prod.mk.inj heq).2 ⟨j / 2, hq_lt⟩)
        change (W k₁).getD (2 * (j / 2) + (1 - par.val)) 0 =
          (W k₂).getD (2 * (j / 2) + (1 - par.val)) 0 at eq
        have hidx : 2 * (j / 2) + (1 - par.val) = j := by have := par.isLt; omega
        rwa [hidx] at eq
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hcard

/-- Local ratio upper bound in a counterexample omitting a positive `d`-digit integer `m`. -/
theorem local_ext_ratio_bound {m N r : ℕ} {par : Fin 2} {u : List ℕ}
    (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hr : (word m).length + 1 ≤ r) (hguard_pos : (par.val + r) % 2 = 0) :
    (extNZN N r par u).card ≤
      9 * 10 ^ (((word m).length + 2) / 2 + par.val) * (rowFinalN N r par u).card := by
  by_cases hne : (extNZN N r par u).Nonempty
  · have hlo := local_row_lower hm missing hr hne
    have hhi := local_ext_upper (N := N) (u := u) hguard_pos
    have hexp : (r + par.val) / 2 ≤
        ((word m).length + 2) / 2 + par.val + (r - (word m).length - 1) / 2 := by
      have := par.isLt; omega
    calc
      (extNZN N r par u).card ≤ 9 * 10 ^ ((r + par.val) / 2) := hhi
      _ ≤ 9 * 10 ^ (((word m).length + 2) / 2 + par.val + (r - (word m).length - 1) / 2) :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
      _ = 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * 10 ^ ((r - (word m).length - 1) / 2) := by
          rw [pow_add]; ring
      _ ≤ 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * (rowFinalN N r par u).card :=
          Nat.mul_le_mul_left _ hlo
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Global ratio upper bound: summing `local_ext_ratio_bound` over all realized forced prefixes. -/
theorem global_ext_ratio_bound {m N r : ℕ} {par : Fin 2}
    (hm : 0 < m) (missing : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hr : (word m).length + 1 ≤ r) (hguard_pos : (par.val + r) % 2 = 0) :
    countExtNZ N r par ≤
      9 * 10 ^ (((word m).length + 2) / 2 + par.val) * countLenPar N r par := by
  let E := (Finset.range N).filter fun k =>
    (W k).length = r + 1 ∧ cut k % 2 = par.val ∧ (W k).getD r 0 ≠ 0
  let R := (Finset.range N).filter fun i =>
    (W i).length = r ∧ cut i % 2 = par.val
  let U := E.image (prefixSig r par)
  have hE_eq : E.card = ∑ u ∈ U, (extNZN N r par u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := prefixSig r par) (t := U)
      (fun k hk => Finset.mem_image_of_mem _ hk)]
    apply Finset.sum_congr rfl; intro u _
    congr 1; ext k; simp [E, extNZN, and_assoc]
  have hR_ge : ∑ u ∈ U, (rowFinalN N r par u).card ≤ R.card := by
    have hpw : (U : Set (List ℕ)).PairwiseDisjoint (rowFinalN N r par) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (rowFinalN N r par u₁) (rowFinalN N r par u₂)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
    rw [← Finset.card_biUnion hpw]
    apply Finset.card_le_card; intro i hi
    obtain ⟨u, _, hiu⟩ := Finset.mem_biUnion.mp hi
    have hm := Finset.mem_filter.mp hiu
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩
  change E.card ≤ 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * R.card
  calc
    E.card = ∑ u ∈ U, (extNZN N r par u).card := hE_eq
    _ ≤ ∑ u ∈ U, 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * (rowFinalN N r par u).card :=
        Finset.sum_le_sum fun u _ => local_ext_ratio_bound hm missing hr hguard_pos
    _ = 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * ∑ u ∈ U, (rowFinalN N r par u).card :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * 10 ^ (((word m).length + 2) / 2 + par.val) * R.card := Nat.mul_le_mul_left _ hR_ge

/-- Sufficient condition for `H2`: if `countExtNZ N r par / countLenPar N r par` is unbounded
along guarded pairs `(r, par)` with `r → ∞`, then A303462 is surjective. -/
theorem global_ratio_suffices
    (h : ∀ B C : ℕ, ∃ N r : ℕ, ∃ par : Fin 2,
      B ≤ r ∧ (par.val + r) % 2 = 0 ∧ C * countLenPar N r par < countExtNZ N r par) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! miss
  obtain ⟨N, r, par, hr, hgp, hbig⟩ := h ((word m).length + 1) (9 * 10 ^ (((word m).length + 2) / 2 + 1))
  have hbd := global_ext_ratio_bound (N := N) (par := par) hm miss hr hgp
  have hmono : 9 * 10 ^ (((word m).length + 2) / 2 + par.val) ≤
      9 * 10 ^ (((word m).length + 2) / 2 + 1) :=
    Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by have := par.isLt; omega))
  exact hbig.not_ge (hbd.trans (Nat.mul_le_mul_right _ hmono))

/-- Stronger pointwise sufficient condition: unbounded local ratio `|extNZN| / |rowFinalN|`
along guarded `(r, par, u)` with `r → ∞` implies `H2`. -/
theorem local_ext_ratio_suffices
    (h : ∀ B C : ℕ, ∃ N r : ℕ, ∃ par : Fin 2, ∃ u : List ℕ,
      B ≤ r ∧ (par.val + r) % 2 = 0 ∧ C * (rowFinalN N r par u).card < (extNZN N r par u).card) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! miss
  obtain ⟨N, r, par, u, hr, hgp, hbig⟩ :=
    h ((word m).length + 1) (9 * 10 ^ (((word m).length + 2) / 2 + 1))
  have hbd := local_ext_ratio_bound (N := N) (par := par) (u := u) hm miss hr hgp
  have hmono : 9 * 10 ^ (((word m).length + 2) / 2 + par.val) ≤
      9 * 10 ^ (((word m).length + 2) / 2 + 1) :=
    Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by have := par.isLt; omega))
  exact hbig.not_ge (hbd.trans (Nat.mul_le_mul_right _ hmono))

/-- Direct ratio form: for every `b`, one nonempty guarded extension family with
`|rowFinalN N r par u| * 10 ^ b < 10 ^ (r / 2)` implies `H2`. -/
theorem local_ratio_suffices
    (h : ∀ b : ℕ, ∃ N r : ℕ, ∃ par : Fin 2, ∃ u : List ℕ,
      2 * b ≤ r ∧ (extNZN N r par u).Nonempty ∧
      (rowFinalN N r par u).card * 10 ^ b < 10 ^ (r / 2)) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  by_contra! miss
  let b := ((word m).length + 2) / 2
  obtain ⟨N, r, par, u, hr, hne, hsmall⟩ := h b
  have hlo := local_row_lower hm miss (by dsimp [b] at hr; omega) hne
  have hexp : r / 2 ≤ (r - (word m).length - 1) / 2 + b := by dsimp [b]; omega
  have hmul := Nat.mul_le_mul_right (10 ^ b) hlo
  rw [← pow_add] at hmul
  exact hsmall.not_ge ((Nat.pow_le_pow_right (by decide) hexp).trans hmul)

end
end Suffix303
#print axioms Suffix303.local_row_lower
#print axioms Suffix303.local_ext_upper
#print axioms Suffix303.local_ext_ratio_bound
#print axioms Suffix303.global_ext_ratio_bound
#print axioms Suffix303.global_ratio_suffices
#print axioms Suffix303.local_ext_ratio_suffices
#print axioms Suffix303.local_ratio_suffices
