import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
open Matrix Polynomial

namespace SuffixSlope
open Finset

/-- A failed sorted Pascal matching leaves one more large column than
    the number of rows in a prefix. All but its last column are available. -/
def Failed (E G : Finset ℕ) : Prop :=
  ∀ A ⊆ E, A.Nonempty → ∃ (b : ℕ) (T : Finset ℕ), b ∈ T ∧
    (∀ d ∈ T, d ≤ b ∧ ∃ a ∈ A, a ≤ d) ∧
    (A.filter (· ≤ b)).card < T.card ∧ T.erase b ⊆ G

theorem pack (E G : Finset ℕ) (h : Failed E G) : E.card ≤ G.card := by
  induction E using Finset.strongInductionOn generalizing G with
  | _ E ih =>
    by_cases he : E.Nonempty
    · obtain ⟨b,T,hb,hT,hc,ht⟩ := h E (Finset.Subset.refl _) he
      obtain ⟨a,ha,hab⟩ := (hT b hb).2
      have hs : E.filter (fun i => ¬ i ≤ b) ⊂ E :=
        Finset.filter_ssubset.mpr ⟨a,ha,not_not.mpr hab⟩
      have h1 : (E.filter (· ≤ b)).card ≤ (G.filter (· ≤ b)).card := by
        have hl : T.erase b ⊆ G.filter (· ≤ b) := by
          intro i hi
          exact mem_filter.mpr ⟨ht hi,(hT i (mem_of_mem_erase hi)).1⟩
        have hh := card_le_card hl
        rw [card_erase_of_mem hb] at hh
        omega
      have h2 := ih _ hs (G.filter (fun i => ¬ i ≤ b)) (by
        intro A hA hne
        obtain ⟨c,U,hc',hu,hq,hug⟩ := h A (Subset.trans hA (filter_subset _ _)) hne
        refine ⟨c,U,hc',hu,hq,?_⟩
        intro d hd
        obtain ⟨e,he',hed⟩ := (hu d (mem_of_mem_erase hd)).2
        exact mem_filter.mpr ⟨hug hd,fun hdb => (mem_filter.mp (hA he')).2
          (le_trans hed hdb)⟩)
      have H := Nat.add_le_add h1 h2
      rw [card_filter_add_card_filter_not,card_filter_add_card_filter_not] at H
      exact H
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem suffixPack (E G : Finset ℕ) (h : Failed E G) (j : ℕ) :
    (E.filter (j ≤ ·)).card ≤ (G.filter (j ≤ ·)).card := by
  apply pack
  intro A hA ha
  obtain ⟨b,T,hb,hT,hc,ht⟩ := h A (Subset.trans hA (filter_subset _ _)) ha
  refine ⟨b,T,hb,hT,hc,?_⟩
  intro d hd
  obtain ⟨e,he,hed⟩ := (hT d (mem_of_mem_erase hd)).2
  exact mem_filter.mpr ⟨ht hd,le_trans (mem_filter.mp (hA he)).2 hed⟩

theorem overlap (S J : Finset ℕ) (G : ℕ → Finset ℕ)
    (hs : ∀ i ∈ J, G i ⊆ S) (hsize : S.card + J.card ≤ ∑ i ∈ J, (G i).card)
    (x : ℕ) (hx : x ∈ S) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∃ d ∈ G i, d ∈ G j ∧ d ≠ x := by
  by_contra! h
  have hd : (↑J : Set ℕ).PairwiseDisjoint (fun i => (G i).erase x) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    exact (mem_erase.mp hdi).1 (h i hi j hj hij d
      (mem_of_mem_erase hdi) (mem_of_mem_erase hdj))
  have hb : J.biUnion (fun i => (G i).erase x) ⊆ S.erase x := by
    intro d h'
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp h'
    exact mem_erase.mpr ⟨(mem_erase.mp hdi).1,hs i hi (mem_of_mem_erase hdi)⟩
  have ht := card_le_card hb
  rw [card_biUnion hd,card_erase_of_mem hx] at ht
  have hc : ∑ i ∈ J, (G i).card ≤ ∑ i ∈ J, (((G i).erase x).card + 1) := by
    refine sum_le_sum (fun i _ => ?_)
    by_cases hx' : x ∈ G i
    · rw [card_erase_of_mem hx']
      omega
    simp [erase_eq_of_notMem hx']
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hc
  have := card_pos.mpr ⟨x,hx⟩
  omega

theorem increasingMatch (E G : Finset ℕ)
    (h : ∀ j, (E.filter (j ≤ ·)).card ≤ (G.filter (j ≤ ·)).card) :
    ∃ f : ℕ → ℕ, StrictMonoOn f (↑E : Set ℕ) ∧ ∀ e ∈ E, e ≤ f e ∧ f e ∈ G := by
  induction E using Finset.induction_on_max generalizing G with
  | empty => exact ⟨id, strictMono_id.strictMonoOn _, by simp⟩
  | insert a E ha ih =>
    have hnot : a ∉ E := fun h' => lt_irrefl _ (ha a h')
    have hpos : (G.filter (a ≤ ·)).Nonempty := by
      apply Finset.card_pos.mp
      exact lt_of_lt_of_le (card_pos.mpr ⟨a,mem_filter.mpr
        ⟨mem_insert_self _ _, le_rfl⟩⟩) (h a)
    obtain ⟨y,hy⟩ := hpos
    have hym := (mem_filter.mp hy).1
    let b := G.max' ⟨y,hym⟩
    have hb : b ∈ G := max'_mem _ _
    have hab : a ≤ b := le_trans (mem_filter.mp hy).2 (le_max' _ _ hym)
    have hs : ∀ j, (E.filter (j ≤ ·)).card ≤ ((G.erase b).filter (j ≤ ·)).card := by
      intro j
      by_cases hj : j ≤ a
      · specialize h j
        rw [Finset.filter_insert, if_pos hj,card_insert_of_notMem (fun hh =>
          hnot (mem_filter.mp hh).1)] at h
        rw [Finset.filter_erase,card_erase_of_mem (mem_filter.mpr
          ⟨hb,le_trans hj hab⟩)]
        exact Nat.le_sub_one_of_lt h
      · have hz : E.filter (j ≤ ·) = ∅ := by
          ext e
          simp only [mem_filter, notMem_empty, iff_false]
          exact fun hh => hj (le_trans hh.2 (ha e hh.1).le)
        simp [hz]
    obtain ⟨f,hf,hg⟩ := ih _ hs
    have lt : ∀ e ∈ E, f e < b := by
      intro e he
      have hu := mem_erase.mp (hg e he).2
      exact lt_of_le_of_ne (le_max' _ _ hu.2) hu.1
    refine ⟨fun i => if i = a then b else f i, ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hii
      · rcases mem_insert.mp hj with rfl | hj
        · exact (lt_irrefl _ hij).elim
        exact (lt_asymm hij (ha j hj)).elim
      rcases mem_insert.mp hj with rfl | hj
      · simpa [hij.ne] using lt i hii
      simpa [(ha i hii).ne,(ha j hj).ne] using hf hii hj hij
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using And.intro hab hb
      simpa [(ha i hi).ne] using
        And.intro (hg i hi).1 (mem_of_mem_erase (hg i hi).2)

theorem distinctScaleBound (S J : Finset ℕ) (E G : ℕ → Finset ℕ)
    (hs : ∀ i ∈ J, G i ⊆ S) (h : ∀ i ∈ J, Failed (E i) (G i))
    (hd : (↑J : Set ℕ).PairwiseDisjoint G) :
    ∑ i ∈ J, (E i).card ≤ S.card := by
  refine le_trans (sum_le_sum (fun i hi => pack (E i) (G i) (h i hi))) ?_
  rw [← card_biUnion hd]
  apply card_le_card
  intro d hh
  obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hh
  exact hs i hi hdi

theorem slopeBand {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b l w x y z g u v M : R) (hu : g ≤ u) (hv : g ≤ v)
    (hx : w - M ≤ x) (hX : x ≤ w) (hy : y ≤ w) (hz : w - M ≤ z)
    (h1 : u*(b-l) = y-x) (h2 : z-x ≤ v*(b-l)) : g*|b-l| ≤ M := by
  rcases le_total 0 (b-l) with hp|hp
  · rw [abs_of_nonneg hp]
    linarith [mul_le_mul_of_nonneg_right hu hp]
  · rw [abs_of_nonpos hp]
    linarith [mul_le_mul_of_nonpos_right hv hp]

theorem separation {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b s g G M : R) (hg : 0 ≤ g) (hG : g ≤ G)
    (ha : G * |s-a| ≤ M) (hb : G * |s-b| ≤ M) : g*|a-b| ≤ 2*M := by
  have h := abs_sub_le a s b
  rw [abs_sub_comm a s] at h
  linarith [mul_le_mul_of_nonneg_left h (hg.trans hG),
    mul_le_mul_of_nonneg_right hG (abs_nonneg (a-b))]

theorem scaledJet {R : Type*} [CommRing R] (P : R[X]) (e : ℕ) (t : R) :
    (hasseDeriv e P).eval t * t^e =
      ∑ d ∈ P.support, (d.choose e : R) * P.coeff d * t^d := by
  conv_lhs => rw [P.as_sum_support, map_sum, Polynomial.eval_finsetSum, sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [hasseDeriv_monomial,eval_monomial]
  rcases lt_or_ge d e with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  rw [mul_assoc (_ * _), ← pow_add, Nat.sub_add_cancel h]

theorem sharpSwap (u v i j : ℕ) (h : v < u) (g : i < j) :
    u*i + v*j < u*j + v*i := by
  have ha : (0:ℤ) < (u:ℤ)-v := sub_pos.mpr (by exact_mod_cast h)
  have hb : (0:ℤ) < (j:ℤ)-i := sub_pos.mpr (by exact_mod_cast g)
  have hh : (u:ℤ)*i + (v:ℤ)*j < (u:ℤ)*j + (v:ℤ)*i := by
    linarith [mul_pos ha hb]
  exact_mod_cast hh

theorem model {R : Type*} [CommRing R] (p : R) :
    let P : R[X] := 1 + C (2*p-1)*X - C (3*p)*X^2 + C p*X^3
    P.eval 1 = 0 ∧ (hasseDeriv 2 P).eval 1 = 0 := by
  dsimp only
  constructor
  · simp; ring
  · rw [← taylor_coeff]
    simp only [taylor_apply, add_comp, sub_comp, mul_comp, C_comp, X_comp, pow_comp, one_comp]
    have h : (1 : R[X]) + C (2*p-1)*(X+C 1) - C (3*p)*(X+C 1)^2 +
        C p*(X+C 1)^3 = C p*X^3 + C (-p-1)*X := by
      simp only [map_one, map_neg, map_sub, map_mul, map_ofNat]
      ring
    rw [h]
    simp [coeff_C_mul, coeff_X_pow, coeff_one]

end SuffixSlope
#print axioms SuffixSlope.pack
#print axioms SuffixSlope.suffixPack
#print axioms SuffixSlope.overlap
#print axioms SuffixSlope.increasingMatch
#print axioms SuffixSlope.distinctScaleBound
#print axioms SuffixSlope.slopeBand
#print axioms SuffixSlope.separation
#print axioms SuffixSlope.scaledJet
#print axioms SuffixSlope.sharpSwap
#print axioms SuffixSlope.model
