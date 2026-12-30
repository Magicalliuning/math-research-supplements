import Mathlib.Tactic

/- Local algebra for the layer transport problem. The coloring and the
   coupling of weighted transversals are proved separately in the note. -/
namespace Erdos564LayerTransport

open Finset

variable {I J : Type*} [Fintype I]

/-- A chain keeps its component. The vectors p t are the target component
    masses. The numbers m i are the column minima, attained at a i.
    This is the exact feasibility criterion at the component level. -/
theorem cap_iff (p : J → I → ℝ) (m : I → ℝ) (a : I → J)
    (hm : ∀ i, 0 ≤ m i) (hle : ∀ t i, m i ≤ p t i)
    (heq : ∀ i, p (a i) i = m i)
    (hpos : 0 < ∑ i, m i) (R : ℝ) :
    (∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
      ∀ t i, θ i ≤ R * p t i) ↔ 1 ≤ R * ∑ i, m i := by
  constructor
  · rintro ⟨θ, _, hsum, hcap⟩
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [heq i] using hcap (a i) i
  · intro h
    refine ⟨fun i => m i / (∑ j, m j), fun i => div_nonneg (hm i) hpos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hpos.ne']
    · intro t i
      apply (div_le_iff₀ hpos).2
      calc
        m i ≤ p t i := hle t i
        _ ≤ p t i * (R * ∑ j, m j) := le_mul_of_one_le_right ((hm i).trans (hle t i)) h
        _ = _ := by ring

/-- Diagonal events give a lower bound on the worst rank TV error. -/
theorem diagonal_tv (θ d : I → ℝ) (ε δ : ℝ)
    (hs : ∑ i, θ i = 1)
    (hd : ∀ i, 1 - ε ≤ d i) (herr : ∀ i, d i - θ i ≤ δ) :
    (Fintype.card I : ℝ) * (1 - ε - δ) ≤ 1 := by
  have h : (∑ _i : I, (1 - ε - δ)) ≤ ∑ i, θ i :=
    Finset.sum_le_sum fun i _ => by linarith [hd i, herr i]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs] using h

/-- Exact minimax TV when the proposed center dominates all off-diagonal
    entries. TV is written as the maximum one-sided excess over events. -/
theorem exact_tv [Nonempty I] [DecidableEq I] (p : I → I → ℝ) (d δ : ℝ)
    (hd : 0 ≤ d) (hdiag : ∀ i, 0 ≤ p i i - d)
    (hs : ∑ i, (p i i - d) = 1)
    (hoff : ∀ t i, i ≠ t → p t i ≤ p i i - d) :
    (∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
      ∀ t (s : Finset I), ∑ i ∈ s, (p t i - θ i) ≤ δ) ↔ d ≤ δ := by
  constructor
  · rintro ⟨θ, _, ht, hb⟩
    by_contra! h
    have hlt : (∑ i, (p i i - d)) < ∑ i, θ i := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hi := hb i {i}
      rw [Finset.sum_singleton] at hi
      linarith
    rw [hs, ht] at hlt
    exact lt_irrefl _ hlt
  · intro h
    refine ⟨fun i => p i i - d, hdiag, hs, ?_⟩
    intro t s
    by_cases ht : t ∈ s
    · rw [← Finset.add_sum_erase s _ ht]
      have hrest : ∑ i ∈ s.erase t, (p t i - (p i i - d)) ≤ 0 :=
        Finset.sum_nonpos fun i hi => sub_nonpos.mpr (hoff t i (Finset.mem_erase.mp hi).1)
      linarith
    · apply le_trans _ (hd.trans h)
      apply Finset.sum_nonpos
      intro i hi
      exact sub_nonpos.mpr (hoff t i (by rintro rfl; exact ht hi))

/-- A common event at all top vertices (e.g. losing the core point)
    forces a large one-sided density after uniform deletion. -/
theorem deletion_cost (u v R w c j l : ℝ)
    (hr : 0 ≤ R) (hc : 0 ≤ c) (hj : 0 ≤ j)
    (hu : u * c ≤ w) (hv : l ≤ v * j) (hcap : v ≤ R * u) :
    l * c ≤ R * w * j := by
  calc
    l * c ≤ v * j * c := mul_le_mul_of_nonneg_right hv hc
    _ ≤ R * u * j * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap hj) hc
    _ = R * (u * c) * j := by ring
    _ ≤ R * w * j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hr) hj

/-- Adding a part of size w preserves local log concavity, given
    the two neighbouring inequalities and the outer minor. -/
theorem part_convolution (a b c d w : ℝ) (hw : 0 ≤ w)
    (hb : a * c ≤ b ^ 2) (hc : b * d ≤ c ^ 2) (hx : a * d ≤ b * c) :
    (b + w * a) * (d + w * c) ≤ (c + w * b) ^ 2 := by
  nlinarith only [hc, mul_le_mul_of_nonneg_left hx hw,
    mul_le_mul_of_nonneg_left hb (sq_nonneg w)]

/-- The common-threshold coupling for the last part is monotone. -/
theorem part_probability (a b c w : ℝ) (hw : 0 ≤ w)
    (h1 : 0 < b + w * a) (h2 : 0 < c + w * b)
    (hlc : a * c ≤ b ^ 2) :
    w * a / (b + w * a) ≤ w * b / (c + w * b) := by
  rw [div_le_div_iff₀ h1 h2]
  nlinarith only [mul_le_mul_of_nonneg_left hlc hw]

theorem peak_exponent (K k i t : ℤ) :
    K - 2 * i * (k - 1) - i ^ 2 + (2 * i + 1) * (k + t - 1) =
      K + k + t - 1 + t ^ 2 - (i - t) ^ 2 := by ring

/-- Iteration in logarithmic coordinates with fixed rounding loss. -/
theorem iterate_growth (x : ℕ → ℝ) (b : ℝ)
    (h : ∀ j, 2 * x j - b ≤ x (j + 1)) (j : ℕ) :
    2 ^ j * (x 0 - b) + b ≤ x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    linarith [h j]

section Splice
variable {V : Type*} [DecidableEq V]

def mono (f : Finset V → Bool) (X : Finset V) (b : Bool) : Prop :=
  ∀ e ⊆ X, e.card = 3 → f e = b

/-- True means red. The switch controls triples with just one old point. -/
def splice (C : Finset V) (f g : Finset V → Bool) (m : Bool) (e : Finset V) : Bool :=
  match (e ∩ C).card with
  | 0 => g e
  | 1 => m
  | 2 => !m
  | _ => f e

lemma profile {X C : Finset V} {a b : ℕ} (ha : a ≤ (X ∩ C).card)
    (hb : b ≤ (X \ C).card) :
    ∃ e ⊆ X, e.card = a + b ∧ (e ∩ C).card = a := by
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hb
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp (hB h₂)).2 (Finset.mem_inter.mp (hA h₁)).2
  have hEq : (A ∪ B) ∩ C = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact False.elim ((Finset.mem_sdiff.mp (hB h)).2 hx)
    · exact fun h => ⟨Or.inl h, (Finset.mem_inter.mp (hA h)).2⟩
  refine ⟨A ∪ B, Finset.union_subset (hA.trans Finset.inter_subset_left)
    (hB.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hAc, hBc]
  · rw [hEq, hAc]

/-- The old table avoids both colors at k. The inserted table avoids blue
    at k. Every larger clique is red and contains at most the indicated
    number of old points. No part-size or design assumptions are used. -/
theorem large_clique {C X : Finset V} {k : ℕ} {f g : Finset V → Bool} {m b : Bool}
    (hc : ∀ Y ⊆ C, ∀ z, mono f Y z → Y.card < k)
    (hg : ∀ Y, Disjoint Y C → mono g Y false → Y.card < k)
    (hm : mono (splice C f g m) X b) (hx : k < X.card) :
    b = true ∧ mono g (X \ C) true ∧ k ≤ (X \ C).card ∧
      (X ∩ C).card ≤ (if m then 1 else 0) := by
  have hc' : (X ∩ C).card < k := by
    apply hc _ Finset.inter_subset_right b
    intro e he he3
    have h := hm e (he.trans Finset.inter_subset_left) he3
    simpa only [splice, Finset.inter_eq_left.mpr (he.trans Finset.inter_subset_right),
      he3] using h
  have hdis : Disjoint (X \ C) C :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hg' : mono g (X \ C) b := by
    intro e he he3
    have h := hm e (he.trans Finset.sdiff_subset) he3
    have hempty : e ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left he hdis)
    simpa only [splice, hempty, Finset.card_empty] using h
  have hcard := Finset.card_sdiff_add_card_inter X C
  have h1 : 1 ≤ (X ∩ C).card → m = b := by
    intro h
    obtain ⟨e, he, he3, he1⟩ := profile h (show 2 ≤ (X \ C).card by omega)
    simpa only [splice, he1] using hm e he he3
  have hold : (X ∩ C).card ≤ 1 := by
    by_contra! h
    obtain ⟨e, he, he3, he2⟩ := profile h (show 1 ≤ (X \ C).card by omega)
    have hb : (!m) = b := by simpa only [splice, he2] using hm e he he3
    have hm' := h1 (by omega)
    cases m <;> simp_all
  have hs : k ≤ (X \ C).card := by omega
  cases b with
  | false => exact False.elim ((not_lt.mpr hs) (hg _ hdis hg'))
  | true =>
    refine ⟨rfl, hg', hs, ?_⟩
    cases m with
    | true => exact hold
    | false =>
      have : ¬ 1 ≤ (X ∩ C).card := fun h => Bool.false_ne_true (h1 h)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
/-- Exact classification, including the converse, on every rank above k. -/
theorem large_iff {C X : Finset V} {k : ℕ} {f g : Finset V → Bool} {m b : Bool}
    (hc : ∀ Y ⊆ C, ∀ z, mono f Y z → Y.card < k)
    (hg : ∀ Y, Disjoint Y C → mono g Y false → Y.card < k)
    (hx : k < X.card) :
    mono (splice C f g m) X b ↔
      b = true ∧ mono g (X \ C) true ∧
        (X ∩ C).card ≤ (if m then 1 else 0) := by
  constructor
  · intro h
    obtain ⟨hb, hred, _, hsize⟩ := large_clique hc hg h hx
    exact ⟨hb, hred, hsize⟩
  · rintro ⟨rfl, hred, hsize⟩ e he he3
    have hle : (e ∩ C).card ≤ (if m then 1 else 0) :=
      (Finset.card_le_card (Finset.inter_subset_inter he (Finset.Subset.refl C))).trans hsize
    by_cases h0 : (e ∩ C).card = 0
    · have hsub : e ⊆ X \ C := by
        intro x h
        exact Finset.mem_sdiff.mpr ⟨he h, fun hx' => by
          have hp := Finset.card_pos.mpr
            (show (e ∩ C).Nonempty from ⟨x, Finset.mem_inter.mpr ⟨h, hx'⟩⟩)
          omega⟩
      simpa only [splice, h0] using hred e hsub he3
    · cases m with
      | true =>
        have h1 : (e ∩ C).card = 1 := by change (e ∩ C).card ≤ 1 at hle; omega
        simp only [splice, h1]
      | false => change (e ∩ C).card ≤ 0 at hle; omega

#print axioms large_iff

end Splice

#print axioms large_clique

#print axioms exact_tv

#print axioms cap_iff
#print axioms diagonal_tv
#print axioms deletion_cost
#print axioms part_convolution
#print axioms part_probability
#print axioms peak_exponent
#print axioms iterate_growth

end Erdos564LayerTransport
