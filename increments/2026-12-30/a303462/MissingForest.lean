import StuckDensity

/-!
# Canonical Root-Missing Forest, Kraft–Benford Deficit Inequality, and Least-Missing Obstructions

Decomposes the set of missing positive integers of OEIS A303462 into a canonical pairwise-disjoint
forest of Benford cones rooted at `IsRootMissing` integers, derives the exact Kraft–Benford
shell-density deficit inequality, and collects the sharp structural laws for the least missing
positive integer `m₀ = mex(range a)`:

* `IsRootMissing`: a missing positive integer `m` none of whose proper nonzero-followed decimal
  prefixes is missing.
* `surjective_iff_no_rootMissing`: OEIS A303462 is surjective onto `ℕ₊` iff no `IsRootMissing`
  integer exists.
* `rootMissing_cones_pairwise_disjoint`: distinct root-missing integers have 100% disjoint Benford
  cones in every decimal shell `[10^(n - 1), 10^n)`.
* `missing_has_unique_root_cover`: EVERY missing positive integer `x` has a UNIQUE root-missing
  ancestor `m` such that either `x = m` or `x` lies in `m`'s Benford cone.
* `rootMissing_kraft_nat`: exact integer Kraft–Benford inequality
  `|shellAttained n| + ∑ m ∈ P, 9 * 10^(n - |word m| - 1) ≤ 9 * 10^(n - 1)` for every finite set
  `P` of root-missing integers and every `n ≥ P.sup (|word ·|) + 1`.
* `rootMissing_kraft_density_deficit`: `shellDensity n + ∑ m ∈ P, 1 / 10^|word m| ≤ 1`.
* `rootMissing_kraft_limsup_bound`: if `shellDensity n ≥ δ` for arbitrarily large `n`, then every
  finite set `P` of root-missing integers satisfies `∑ m ∈ P, 1 / 10^|word m| ≤ 1 - δ`.
* `least_missing_is_rootMissing`: the least missing positive integer is always root-missing.
* `least_missing_rejected_eventually`: if `m₀` is the least missing positive integer, then there
  exists `K₀` such that `{1, ..., m₀ - 1} ⊆ terms K₀`, `¬ Fits (stream k) m₀` for every `k ≥ K₀`,
  and conversely any `k ≥ K₀` with `Fits (stream k) m₀` would force `a (k + 1) = m₀`.
* `least_missing_structural_exclusions`: compiles all unconditional exclusions on the least missing
  positive integer (`m₀ ≥ 10`, non-repunit, non-`expandZero`, non-odd-power-of-10, non-`10 d`,
  reversal-attained if 2-digit, and all nonzero extensions `10 * m₀ + c` missing).
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Benford cone membership: `x` is a proper extension of `m` whose first appended digit is nonzero,
i.e. `∃ t ≥ 1, (10 * m + 1) * 10^(t - 1) ≤ x < (10 * m + 10) * 10^(t - 1)`. -/
def InBenfordCone (m x : ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ (10 * m + 1) * 10 ^ (t - 1) ≤ x ∧ x < (10 * m + 10) * 10 ^ (t - 1)

/-- The finite slice of `m`'s Benford cone inside the `n`-digit shell `[10^(n - 1), 10^n)`. -/
def benfordShellCone (n m : ℕ) : Finset ℕ :=
  Finset.Ico ((10 * m + 1) * 10 ^ (n - (word m).length - 1))
    ((10 * m + 10) * 10 ^ (n - (word m).length - 1))

/-- A root-missing integer is a missing positive integer `m` not already lying in the Benford cone
of any smaller missing positive integer `m'`. -/
def IsRootMissing (m : ℕ) : Prop :=
  1 ≤ m ∧ (∀ i : ℕ, 1 ≤ i → a i ≠ m) ∧
    ∀ m' : ℕ, 1 ≤ m' → InBenfordCone m' m → ∃ i : ℕ, 1 ≤ i ∧ a i = m'

/-! ## Elementary Benford-cone geometry -/

private lemma inBenfordCone_lt {m x : ℕ} (hm : 1 ≤ m) (h : InBenfordCone m x) : m < x := by
  obtain ⟨t, ht, hlo, _⟩ := h
  have h1 : 1 ≤ 10 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  nlinarith

private lemma inBenfordCone_div {m x t : ℕ} (ht : 1 ≤ t)
    (hlo : (10 * m + 1) * 10 ^ (t - 1) ≤ x) (hhi : x < (10 * m + 10) * 10 ^ (t - 1)) :
    x / 10 ^ t = m ∧ 1 ≤ (x / 10 ^ (t - 1)) % 10 := by
  have hpow : 10 ^ t = 10 * 10 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hpos1 : 0 < 10 ^ (t - 1) := by positivity
  have hpos : 0 < 10 ^ t := by positivity
  have hlo' : m * 10 ^ t ≤ x := by
    have : m * 10 ^ t = 10 * m * 10 ^ (t - 1) := by rw [hpow]; ring
    have : 10 * m * 10 ^ (t - 1) ≤ (10 * m + 1) * 10 ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hhi' : x < (m + 1) * 10 ^ t := by
    have : (m + 1) * 10 ^ t = (10 * m + 10) * 10 ^ (t - 1) := by rw [hpow]; ring
    omega
  have hdiv : x / 10 ^ t = m := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hhi')
    · exact (Nat.le_div_iff_mul_le hpos).mpr hlo'
  have hq_lo : 10 * m + 1 ≤ x / 10 ^ (t - 1) := (Nat.le_div_iff_mul_le hpos1).mpr hlo
  have hq_hi : x / 10 ^ (t - 1) < 10 * m + 10 := (Nat.div_lt_iff_lt_mul hpos1).mpr hhi
  have hmod_ge : 1 ≤ (x / 10 ^ (t - 1)) % 10 := by
    have hq_eq : x / 10 ^ (t - 1) = 10 * m + (x / 10 ^ (t - 1) - 10 * m) := by omega
    have hlt10 : x / 10 ^ (t - 1) - 10 * m < 10 := by omega
    have hmod_eq : (x / 10 ^ (t - 1)) % 10 = x / 10 ^ (t - 1) - 10 * m := by
      conv_lhs => rw [hq_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt10]
    omega
  exact ⟨hdiv, hmod_ge⟩

private lemma word_len_of_pos {m : ℕ} (hm : 1 ≤ m) :
    10 ^ ((word m).length - 1) ≤ m ∧ m < 10 ^ (word m).length := by
  have hne : m ≠ 0 := by omega
  have hdig : (Nat.digits 10 m).length = (word m).length := by unfold word; simp
  have hlog := Nat.length_digits 10 m (by decide) hne
  refine ⟨?_, ?_⟩
  · rw [show (word m).length - 1 = Nat.log 10 m by omega]
    exact Nat.pow_log_le_self 10 hne
  · rw [← hdig]; exact Nat.lt_base_pow_length_digits (by decide)

private lemma inBenfordCone_word_len {m x t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hlo : (10 * m + 1) * 10 ^ (t - 1) ≤ x) (hhi : x < (10 * m + 10) * 10 ^ (t - 1)) :
    (word x).length = (word m).length + t := by
  obtain ⟨hmlo, hmhi⟩ := word_len_of_pos hm
  have hmlen : 1 ≤ (word m).length := by
    unfold word; rw [List.length_reverse]
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hx_lo : 10 ^ ((word m).length + t - 1) ≤ x := by
    have h1 : 10 ^ (word m).length ≤ 10 * m + 1 := by
      have : 10 ^ (word m).length = 10 * 10 ^ ((word m).length - 1) := by
        conv_lhs => rw [show (word m).length = ((word m).length - 1) + 1 by omega, pow_succ']
      omega
    calc 10 ^ ((word m).length + t - 1)
        = 10 ^ (word m).length * 10 ^ (t - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (10 * m + 1) * 10 ^ (t - 1) := Nat.mul_le_mul_right _ h1
      _ ≤ x := hlo
  have hx_hi : x < 10 ^ ((word m).length + t) := by
    have h1 : 10 * m + 10 ≤ 10 * 10 ^ (word m).length := by omega
    calc x < (10 * m + 10) * 10 ^ (t - 1) := hhi
      _ ≤ (10 * 10 ^ (word m).length) * 10 ^ (t - 1) := Nat.mul_le_mul_right _ h1
      _ = 10 ^ ((word m).length + t) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have hx_ne : x ≠ 0 := by have := Nat.one_le_pow ((word m).length + t - 1) 10 (by decide); omega
  have h1 : (word x).length = (Nat.digits 10 x).length := by unfold word; simp
  rw [h1, Nat.length_digits 10 x (by decide) hx_ne]
  have hge : (word m).length + t - 1 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hx_lo
  have hlt : Nat.log 10 x < (word m).length + t := (Nat.log_lt_iff_lt_pow (by decide) hx_ne).mpr hx_hi
  omega

/-- If `x` lies in the Benford cones of both `m₁` and `m₂` with `m₁ ≠ m₂`, then one of `m₁, m₂` lies
in the Benford cone of the other. -/
private lemma inBenfordCone_nested {m₁ m₂ x : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : InBenfordCone m₁ x) (h₂ : InBenfordCone m₂ x) (hne : m₁ ≠ m₂) :
    InBenfordCone m₁ m₂ ∨ InBenfordCone m₂ m₁ := by
  obtain ⟨t₁, ht₁, hlo₁, hhi₁⟩ := h₁
  obtain ⟨t₂, ht₂, hlo₂, hhi₂⟩ := h₂
  have hlen₁ := inBenfordCone_word_len hm₁ ht₁ hlo₁ hhi₁
  have hlen₂ := inBenfordCone_word_len hm₂ ht₂ hlo₂ hhi₂
  have hd₁ := inBenfordCone_div ht₁ hlo₁ hhi₁
  have hd₂ := inBenfordCone_div ht₂ hlo₂ hhi₂
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · -- `t₁ < t₂`, so `|word m₂| < |word m₁|`, hence `m₁ ∈ cone(m₂)` with step `t₂ - t₁`!
    right
    refine ⟨t₂ - t₁, by omega, ?_⟩
    have hpow : 10 ^ (t₂ - 1) = 10 ^ (t₂ - t₁ - 1) * 10 ^ t₁ := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 10 ^ t₁ := by positivity
    have hdiv_lo : (10 * m₂ + 1) * 10 ^ (t₂ - t₁ - 1) ≤ x / 10 ^ t₁ := by
      apply (Nat.le_div_iff_mul_le hpos).mpr
      rw [mul_assoc, ← hpow]; exact hlo₂
    have hdiv_hi : x / 10 ^ t₁ < (10 * m₂ + 10) * 10 ^ (t₂ - t₁ - 1) := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [mul_assoc, ← hpow]; exact hhi₂
    rw [hd₁.1] at hdiv_lo hdiv_hi
    exact ⟨hdiv_lo, hdiv_hi⟩
  · subst heq
    exact absurd (hd₁.1.symm.trans hd₂.1) hne
  · -- `t₂ < t₁`, so `m₂ ∈ cone(m₁)` with step `t₁ - t₂`!
    left
    refine ⟨t₁ - t₂, by omega, ?_⟩
    have hpow : 10 ^ (t₁ - 1) = 10 ^ (t₁ - t₂ - 1) * 10 ^ t₂ := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 10 ^ t₂ := by positivity
    have hdiv_lo : (10 * m₁ + 1) * 10 ^ (t₁ - t₂ - 1) ≤ x / 10 ^ t₂ := by
      apply (Nat.le_div_iff_mul_le hpos).mpr
      rw [mul_assoc, ← hpow]; exact hlo₁
    have hdiv_hi : x / 10 ^ t₂ < (10 * m₁ + 10) * 10 ^ (t₁ - t₂ - 1) := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [mul_assoc, ← hpow]; exact hhi₁
    rw [hd₂.1] at hdiv_lo hdiv_hi
    exact ⟨hdiv_lo, hdiv_hi⟩

/-! ## Canonical root-missing forest & Kraft–Benford deficit inequality -/

/-- Every missing positive integer `x` has a UNIQUE root-missing ancestor `m` (`IsRootMissing m`)
such that either `x = m` or `InBenfordCone m x`. -/
theorem missing_has_unique_root_cover {x : ℕ} (hx : 1 ≤ x) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ x) :
    ∃! m : ℕ, IsRootMissing m ∧ (x = m ∨ InBenfordCone m x) := by
  -- Existence by strong induction on `x`.
  have hex : ∀ y : ℕ, 1 ≤ y → (∀ i : ℕ, 1 ≤ i → a i ≠ y) →
      ∃ m : ℕ, IsRootMissing m ∧ (y = m ∨ InBenfordCone m y) := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro hy hmy
      by_cases hroot : IsRootMissing y
      · exact ⟨y, hroot, Or.inl rfl⟩
      · unfold IsRootMissing at hroot
        push Not at hroot
        obtain ⟨m', hm', hcone, hmiss'⟩ := hroot hy hmy
        have hlt : m' < y := inBenfordCone_lt hm' hcone
        obtain ⟨m, hm_root, hm_cov⟩ := ih m' hlt hm' hmiss'
        refine ⟨m, hm_root, Or.inr ?_⟩
        rcases hm_cov with rfl | hm_cone
        · exact hcone
        · -- Transitivity of `InBenfordCone`: `m' ∈ cone(m)` and `y ∈ cone(m')` ⇒ `y ∈ cone(m)`.
          obtain ⟨t₁, ht₁, hlo₁, hhi₁⟩ := hm_cone
          obtain ⟨t₂, ht₂, hlo₂, hhi₂⟩ := hcone
          refine ⟨t₁ + t₂, by omega, ?_⟩
          have hpow : 10 ^ (t₁ + t₂ - 1) = 10 ^ (t₁ - 1) * 10 ^ t₂ := by rw [← pow_add]; congr 1; omega
          have hpow2 : 10 ^ t₂ = 10 * 10 ^ (t₂ - 1) := by
            conv_lhs => rw [show t₂ = (t₂ - 1) + 1 by omega, pow_succ']
          have hlo' : (10 * m + 1) * 10 ^ (t₁ + t₂ - 1) ≤ (10 * m' + 1) * 10 ^ (t₂ - 1) := by
            rw [hpow, hpow2]
            have h1 : (10 * m + 1) * 10 ^ (t₁ - 1) * 10 ≤ 10 * m' + 1 := by omega
            have h2 := Nat.mul_le_mul_right (10 ^ (t₂ - 1)) h1
            have h3 : (10 * m + 1) * (10 ^ (t₁ - 1) * (10 * 10 ^ (t₂ - 1))) =
                (10 * m + 1) * 10 ^ (t₁ - 1) * 10 * 10 ^ (t₂ - 1) := by ring
            omega
          have hhi' : (10 * m' + 10) * 10 ^ (t₂ - 1) ≤ (10 * m + 10) * 10 ^ (t₁ + t₂ - 1) := by
            rw [hpow, hpow2]
            have h1 : 10 * m' + 10 ≤ (10 * m + 10) * 10 ^ (t₁ - 1) * 10 := by omega
            have h2 := Nat.mul_le_mul_right (10 ^ (t₂ - 1)) h1
            have h3 : (10 * m + 10) * (10 ^ (t₁ - 1) * (10 * 10 ^ (t₂ - 1))) =
                (10 * m + 10) * 10 ^ (t₁ - 1) * 10 * 10 ^ (t₂ - 1) := by ring
            omega
          exact ⟨hlo'.trans hlo₂, lt_of_lt_of_le hhi₂ hhi'⟩
  obtain ⟨m, hm_root, hm_cov⟩ := hex x hx hmiss
  refine ⟨m, ⟨hm_root, hm_cov⟩, fun m' ⟨hm'_root, hm'_cov⟩ => ?_⟩
  by_contra hne
  rcases hm_cov with rfl | hc1
  · rcases hm'_cov with hEq | hc2
    · exact hne hEq.symm
    · obtain ⟨i, hi, hai⟩ := hm_root.2.2 m' hm'_root.1 hc2
      exact hm'_root.2.1 i hi hai
  · rcases hm'_cov with rfl | hc2
    · obtain ⟨i, hi, hai⟩ := hm'_root.2.2 m hm_root.1 hc1
      exact hm_root.2.1 i hi hai
    · rcases inBenfordCone_nested hm_root.1 hm'_root.1 hc1 hc2 (Ne.symm hne) with h12 | h21
      · obtain ⟨i, hi, hai⟩ := hm'_root.2.2 m hm_root.1 h12
        exact hm_root.2.1 i hi hai
      · obtain ⟨i, hi, hai⟩ := hm_root.2.2 m' hm'_root.1 h21
        exact hm'_root.2.1 i hi hai

/-- Surjectivity of OEIS A303462 is equivalent to the nonexistence of any root-missing integer. -/
theorem surjective_iff_no_rootMissing :
    (∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m) ↔ ¬ ∃ m : ℕ, IsRootMissing m := by
  constructor
  · rintro hsurj ⟨m, hm_root⟩
    obtain ⟨i, hi, hai⟩ := hsurj m hm_root.1
    exact hm_root.2.1 i hi hai
  · intro hno x hx
    by_contra hmiss
    push Not at hmiss
    obtain ⟨m, ⟨hm_root, _⟩, _⟩ := missing_has_unique_root_cover hx hmiss
    exact hno ⟨m, hm_root⟩

/-- Distinct root-missing integers have 100% pairwise-disjoint Benford shell cones. -/
theorem rootMissing_cones_pairwise_disjoint {n m₁ m₂ : ℕ}
    (h₁ : IsRootMissing m₁) (h₂ : IsRootMissing m₂)
    (hn₁ : (word m₁).length + 1 ≤ n) (hn₂ : (word m₂).length + 1 ≤ n) (hne : m₁ ≠ m₂) :
    Disjoint (benfordShellCone n m₁) (benfordShellCone n m₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ico.mp hx₁
  obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ico.mp hx₂
  have hc₁ : InBenfordCone m₁ x := ⟨n - (word m₁).length, by omega, hlo₁, hhi₁⟩
  have hc₂ : InBenfordCone m₂ x := ⟨n - (word m₂).length, by omega, hlo₂, hhi₂⟩
  rcases inBenfordCone_nested h₁.1 h₂.1 hc₁ hc₂ hne with h12 | h21
  · obtain ⟨i, hi, hai⟩ := h₂.2.2 m₁ h₁.1 h12
    exact h₁.2.1 i hi hai
  · obtain ⟨i, hi, hai⟩ := h₁.2.2 m₂ h₂.1 h21
    exact h₂.2.1 i hi hai

/-- Exact integer Kraft–Benford deficit inequality: for EVERY finite set `P` of root-missing
integers and EVERY `n ≥ P.sup (|word ·|) + 1`,
`|shellAttained n| + ∑ m ∈ P, 9 * 10^(n - |word m| - 1) ≤ 9 * 10^(n - 1)`. -/
theorem rootMissing_kraft_nat {P : Finset ℕ} (hP : ∀ m ∈ P, IsRootMissing m)
    {n : ℕ} (hn : P.sup (fun m => (word m).length) + 1 ≤ n) :
    (shellAttained n).card + ∑ m ∈ P, 9 * 10 ^ (n - (word m).length - 1) ≤ 9 * 10 ^ (n - 1) := by
  let U := P.biUnion (benfordShellCone n)
  have hsub_miss : U ⊆ shellMissing n := by
    intro x hx
    obtain ⟨m, hmP, hxC⟩ := Finset.mem_biUnion.mp hx
    have hm_root := hP m hmP
    have hm_le : (word m).length + 1 ≤ n := by
      have := Finset.le_sup (f := fun m => (word m).length) hmP; omega
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hxC
    have hmlen_pos : 1 ≤ (word m).length := by
      have hm_pos := hm_root.1
      unfold word; rw [List.length_reverse]
      exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    obtain ⟨hmlo, hmhi⟩ := word_len_of_pos hm_root.1
    have hx_lo : 10 ^ (n - 1) ≤ x := by
      have h1 : 10 ^ (word m).length ≤ 10 * m + 1 := by
        have : 10 ^ (word m).length = 10 * 10 ^ ((word m).length - 1) := by
          conv_lhs => rw [show (word m).length = ((word m).length - 1) + 1 by omega, pow_succ']
        omega
      calc 10 ^ (n - 1) = 10 ^ (word m).length * 10 ^ (n - (word m).length - 1) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ (10 * m + 1) * 10 ^ (n - (word m).length - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ x := hlo
    have hx_hi : x < 10 ^ n := by
      have h1 : 10 * m + 10 ≤ 10 * 10 ^ (word m).length := by omega
      calc x < (10 * m + 10) * 10 ^ (n - (word m).length - 1) := hhi
        _ ≤ (10 * 10 ^ (word m).length) * 10 ^ (n - (word m).length - 1) := Nat.mul_le_mul_right _ h1
        _ = 10 ^ n := by rw [← pow_succ', ← pow_add]; congr 1; omega
    have hx_miss := missing_kills_prefix_cone hm_root.1 hm_root.2.1
      (t := n - (word m).length) (by omega) hlo hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx_lo, hx_hi⟩, hx_miss⟩
  have hU_card : U.card = ∑ m ∈ P, 9 * 10 ^ (n - (word m).length - 1) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro m _
      unfold benfordShellCone
      rw [Nat.card_Ico]
      have : (10 * m + 10) * 10 ^ (n - (word m).length - 1) =
          (10 * m + 1) * 10 ^ (n - (word m).length - 1) + 9 * 10 ^ (n - (word m).length - 1) := by ring
      omega
    · intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint _ _
      have h1 : (word m₁).length + 1 ≤ n := by
        have := Finset.le_sup (f := fun m => (word m).length) (Finset.mem_coe.mp hm₁); omega
      have h2 : (word m₂).length + 1 ≤ n := by
        have := Finset.le_sup (f := fun m => (word m).length) (Finset.mem_coe.mp hm₂); omega
      exact rootMissing_cones_pairwise_disjoint (hP m₁ (Finset.mem_coe.mp hm₁))
        (hP m₂ (Finset.mem_coe.mp hm₂)) h1 h2 hne
  have hdisj_att : Disjoint (shellAttained n) U := by
    rw [Finset.disjoint_left]
    intro x hxAtt hxU
    obtain ⟨_, i, hi, hai⟩ := Finset.mem_filter.mp hxAtt
    exact (Finset.mem_filter.mp (hsub_miss hxU)).2 i hi hai
  have hunion_sub : shellAttained n ∪ U ⊆ Finset.Ico (10 ^ (n - 1)) (10 ^ n) := by
    apply Finset.union_subset
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · intro x hx; exact (Finset.mem_filter.mp (hsub_miss hx)).1
  have hcard_le : (shellAttained n).card + U.card ≤ (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_att]
    exact Finset.card_le_card hunion_sub
  rw [hU_card, Nat.card_Ico] at hcard_le
  have h10 : 10 ^ n = 10 * 10 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

/-- Kraft–Benford shell-density deficit inequality: for EVERY finite set `P` of root-missing
integers and EVERY `n ≥ P.sup (|word ·|) + 1`,
`shellDensity n + ∑ m ∈ P, 1 / 10^|word m| ≤ 1`. -/
theorem rootMissing_kraft_density_deficit {P : Finset ℕ} (hP : ∀ m ∈ P, IsRootMissing m)
    {n : ℕ} (hn : P.sup (fun m => (word m).length) + 1 ≤ n) :
    shellDensity n + ∑ m ∈ P, (1 / (10 : ℝ) ^ (word m).length) ≤ 1 := by
  have hnat := rootMissing_kraft_nat hP hn
  have hnatR : ((shellAttained n).card : ℝ) +
      ∑ m ∈ P, (9 * (10 : ℝ) ^ (n - (word m).length - 1)) ≤ 9 * (10 : ℝ) ^ (n - 1) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hnatR hpos.le
  rw [div_self hpos.ne', add_div, Finset.sum_div] at hdiv
  have hsum_eq : ∑ m ∈ P, (9 * (10 : ℝ) ^ (n - (word m).length - 1)) / (9 * (10 : ℝ) ^ (n - 1)) =
      ∑ m ∈ P, (1 / (10 : ℝ) ^ (word m).length) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm_le : (word m).length + 1 ≤ n := by
      have := Finset.le_sup (f := fun m => (word m).length) hm; omega
    have hpow : (10 : ℝ) ^ (n - 1) = (10 : ℝ) ^ (n - (word m).length - 1) * (10 : ℝ) ^ (word m).length := by
      rw [← pow_add]; congr 1; omega
    have h10ne : (10 : ℝ) ^ (word m).length ≠ 0 := by positivity
    have h9ne : (9 : ℝ) * (10 : ℝ) ^ (n - (word m).length - 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp [h10ne, h9ne]
  unfold shellDensity
  rw [← hsum_eq]
  exact hdiv

/-- Limsup Kraft bound on the root-missing forest: if `shellDensity n ≥ δ` for arbitrarily large
`n`, then EVERY finite set `P` of root-missing integers satisfies `∑ m ∈ P, 1 / 10^|word m| ≤ 1 - δ`. -/
theorem rootMissing_kraft_limsup_bound {P : Finset ℕ} (hP : ∀ m ∈ P, IsRootMissing m)
    {δ : ℝ} (hinf : ∀ N : ℕ, ∃ n ≥ N, δ ≤ shellDensity n) :
    ∑ m ∈ P, (1 / (10 : ℝ) ^ (word m).length) ≤ 1 - δ := by
  obtain ⟨n, hn, hdn⟩ := hinf (P.sup (fun m => (word m).length) + 1)
  have hdef := rootMissing_kraft_density_deficit hP hn
  linarith

/-! ## Exact structural laws for the least missing positive integer `m₀ = mex(range a)` -/

/-- `m₀` is the least missing positive integer (`mex`) of OEIS A303462. -/
def IsLeastMissing (m₀ : ℕ) : Prop :=
  1 ≤ m₀ ∧ (∀ i : ℕ, 1 ≤ i → a i ≠ m₀) ∧ ∀ x : ℕ, 1 ≤ x → x < m₀ → ∃ i : ℕ, 1 ≤ i ∧ a i = x

/-- The least missing positive integer is always a root-missing integer. -/
theorem least_missing_is_rootMissing {m₀ : ℕ} (h : IsLeastMissing m₀) : IsRootMissing m₀ := by
  refine ⟨h.1, h.2.1, fun m' hm' hcone => ?_⟩
  exact h.2.2 m' hm' (inBenfordCone_lt hm' hcone)

/-- Exact step-by-step capture/rejection law for the least missing integer `m₀`: once all smaller
positive integers `1 .. m₀ - 1` have appeared (after some `K₀`), `Fits (stream k) m₀` fails at
EVERY step `k ≥ K₀`, and conversely if `Fits (stream k) m₀` ever held at `k ≥ K₀` then `a(k+1) = m₀`. -/
theorem least_missing_rejected_eventually {m₀ : ℕ} (h : IsLeastMissing m₀) :
    ∃ K₀ : ℕ,
      (∀ x : ℕ, 1 ≤ x → x < m₀ → x ∈ terms K₀) ∧
      (∀ k ≥ K₀, ¬ Fits (stream k) m₀) ∧
      (∀ k ≥ K₀, Fits (stream k) m₀ → a (k + 1) = m₀) := by
  let idx : ℕ → ℕ := fun x => if hx : ∃ i : ℕ, 1 ≤ i ∧ a i = x then hx.choose else 0
  let K₀ := (Finset.Ico 1 m₀).sup idx
  have hcov : ∀ x : ℕ, 1 ≤ x → x < m₀ → x ∈ terms K₀ := by
    intro x hx1 hxm
    have hex := h.2.2 x hx1 hxm
    let i := hex.choose
    have hi1 : 1 ≤ i := hex.choose_spec.1
    have hai : a i = x := hex.choose_spec.2
    have hi_le : i ≤ K₀ := by
      have hmem : x ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨hx1, hxm⟩
      have hsup := Finset.le_sup (f := idx) hmem
      have hidx : idx x = i := by dsimp [idx]; rw [dif_pos hex]
      omega
    have hlt : i - 1 < (terms K₀).length := by rw [terms_length]; omega
    rw [List.mem_iff_getElem]
    refine ⟨i - 1, hlt, ?_⟩
    have eq := terms_getD_eq_a (n := i) (N := K₀) hi1 (by omega)
    rw [List.getD_eq_getElem _ _ hlt] at eq
    exact eq.trans hai
  have hmono : ∀ k ≥ K₀, ∀ x : ℕ, 1 ≤ x → x < m₀ → x ∈ terms k := by
    intro k hk x hx1 hxm
    have hsub : terms K₀ <+: terms k := by
      induction k, hk using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ k _ ih =>
        rw [terms]; exact ih.trans (List.prefix_append _ _)
    exact hsub.subset (hcov x hx1 hxm)
  have hcap : ∀ k ≥ K₀, Fits (stream k) m₀ → a (k + 1) = m₀ := by
    intro k hk hfits
    have hnotmem : m₀ ∉ terms k := by
      intro hm
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
      have hj_lt : j < k := by rwa [terms_length] at hj
      have eq := terms_getD_eq_a (n := j + 1) (N := k) (by omega) hj_lt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj, he] at eq
      exact h.2.1 (j + 1) (by omega) eq.symm
    have hle : a (k + 1) ≤ m₀ := (step k).2 ⟨h.1, hnotmem, hfits⟩
    have hge : m₀ ≤ a (k + 1) := by
      by_contra hlt
      exact (step k).1.2.1 (hmono k hk (a (k + 1)) (step k).1.1 (by omega))
    omega
  refine ⟨K₀, hcov, fun k hk hfits => h.2.1 (k + 1) (by omega) (hcap k hk hfits), hcap⟩

/-- Compiled unconditional structural exclusions on the least missing positive integer `m₀`:
`m₀ ≥ 10`, non-repunit, non-`expandZero`, non-odd-power-of-10, non-`10 d`, all nonzero 1-digit
extensions `10 * m₀ + c` missing, and digit-reversal attained if 2-digit. -/
theorem least_missing_structural_exclusions {m₀ : ℕ} (h : IsLeastMissing m₀) :
    10 ≤ m₀ ∧
    (∀ c d : ℕ, 1 ≤ c → c ≤ 9 → 1 ≤ d → m₀ ≠ c * (10 ^ d - 1) / 9) ∧
    (∀ n : ℕ, 1 ≤ n → m₀ ≠ expandZero n) ∧
    (∀ k : ℕ, m₀ ≠ 10 ^ (2 * k + 1)) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 9 → m₀ ≠ 10 * d) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ 9 → ∀ i : ℕ, 1 ≤ i → a i ≠ 10 * m₀ + c) ∧
    (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → d₁ ≤ 9 → 1 ≤ d₂ → d₂ ≤ 9 →
      m₀ = 10 * d₁ + d₂ → ∃ i : ℕ, 1 ≤ i ∧ a i = 10 * d₂ + d₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hlt
    obtain ⟨i, hi, hai⟩ := single_digit_attained h.1 (by omega)
    exact h.2.1 i hi hai
  · intro c d hc1 hc9 hd heq
    obtain ⟨i, hi, hai⟩ := repunit_attained hc1 (by omega) hd
    exact h.2.1 i hi (hai.trans heq.symm)
  · intro n hn heq
    obtain ⟨i, hi, hai⟩ := expandZero_attained hn
    exact h.2.1 i hi (hai.trans heq.symm)
  · intro k heq
    obtain ⟨i, hi, hai⟩ := odd_pow_ten_attained k
    exact h.2.1 i hi (hai.trans heq.symm)
  · intro d hd1 hd9 heq
    obtain ⟨i, hi, hai⟩ := ten_mul_digit_attained hd1 (by omega)
    exact h.2.1 i hi (hai.trans heq.symm)
  · intro c hc1 hc9 i hi hai
    exact missing_kills_prefix_cone h.1 h.2.1 (t := 1) (by decide)
      (by simp; omega) (by simp; omega) i hi hai
  · intro d₁ d₂ h1a h1b h2a h2b heq
    rcases two_digit_pair_attained h1a (by omega) h2a (by omega) with ⟨i, hi, hai⟩ | ⟨i, hi, hai⟩
    · exact absurd (hai.trans heq.symm) (h.2.1 i hi)
    · exact ⟨i, hi, hai⟩

end
end Suffix303

#print axioms Suffix303.missing_has_unique_root_cover
#print axioms Suffix303.surjective_iff_no_rootMissing
#print axioms Suffix303.rootMissing_cones_pairwise_disjoint
#print axioms Suffix303.rootMissing_kraft_nat
#print axioms Suffix303.rootMissing_kraft_density_deficit
#print axioms Suffix303.rootMissing_kraft_limsup_bound
#print axioms Suffix303.least_missing_is_rootMissing
#print axioms Suffix303.least_missing_rejected_eventually
#print axioms Suffix303.least_missing_structural_exclusions
