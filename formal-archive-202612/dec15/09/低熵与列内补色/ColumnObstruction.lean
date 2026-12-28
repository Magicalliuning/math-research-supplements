import Mathlib.Tactic

/- Deterministic simultaneous selection and the algebra of the two extension
   thresholds. The random-table estimates are proved in the companion note. -/
namespace Erdos564ColumnObstruction

open Finset
open scoped Classical

section
variable {ι V α : Type*} [DecidableEq V] [Nonempty V]

/-- If every tuple of outside representatives is served by one allowed
    pattern, a single pattern serves at least m vertices in every part. -/
theorem reserve (I : Finset ι) (A : ι → Finset V) (P : Finset α)
    (use : α → V → Prop) (m : ℕ) (hm : 0 < m)
    (hsize : ∀ i ∈ I, P.card * m ≤ (A i).card ∧ 0 < (A i).card)
    (hit : ∀ f : ι → V, (∀ i ∈ I, f i ∈ A i) →
        ∃ p ∈ P, ∀ i ∈ I, use p (f i)) :
    ∃ p ∈ P, ∀ i ∈ I, m ≤ ((A i).filter (use p)).card := by
  let bad (i : ι) := P.filter fun p => ((A i).filter (use p)).card < m
  have one (i : ι) (hi : i ∈ I) :
      ∃ v ∈ A i, ∀ p ∈ P, use p v → m ≤ ((A i).filter (use p)).card := by
    let D (p : α) := (A i).filter (use p)
    have hc : ((bad i).biUnion D).card < (A i).card := by
      have he : ∑ p ∈ bad i, (D p).card ≤ (bad i).card * (m-1) := by
        have hh := sum_le_card_nsmul (bad i) (fun p => (D p).card) (m-1)
          (fun p hp => Nat.le_sub_one_of_lt (mem_filter.mp hp).2)
        simpa only [smul_eq_mul] using hh
      have hle : (bad i).card ≤ P.card := card_filter_le _ _
      have hs := hsize i hi
      apply lt_of_le_of_lt ((card_biUnion_le.trans he).trans
        (Nat.mul_le_mul_right (m-1) hle))
      by_cases hp : P.card = 0
      · simpa only [hp, zero_mul] using hs.2
      · exact lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left (by omega : m-1 < m) (by omega)) hs.1
    obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨v, hv, fun p hp hx => ?_⟩
    by_contra! h
    apply hn
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,h⟩, mem_filter.mpr ⟨hv,hx⟩⟩
  choose! f hf hg using one
  obtain ⟨p, hp, hh⟩ := hit f hf
  exact ⟨p, hp, fun i hi => hg i hi p hp (hh i hi)⟩

/-- X i are the original disjoint parts, A i the currently available
    subsets and S the vertices already selected, including an outside test.
    hit is exactly the finite graph-Ramsey input about one part. -/
theorem choose_pairs [DecidableEq ι] (I : Finset ι) (X A : ι → Finset V)
    (S : Finset V) (good : Finset V → V → Prop) (r K : ℕ)
    (hr : 2 ≤ r) (hK : S.card + 3 * I.card ≤ K)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j))
    (hs : ∀ i ∈ I, Disjoint S (X i))
    (ha : ∀ i ∈ I, A i ⊆ X i)
    (hl : ∀ i ∈ I, r * (r.choose 2)^I.card ≤ (A i).card)
    (hit : ∀ i ∈ I, ∀ T ⊆ X i, T.card = r →
      ∀ Z : Finset V, Disjoint Z (X i) → Z.card ≤ K →
      ∃ p ∈ T.powersetCard 2, ∀ z ∈ Z, good p z) :
    ∃ f : ι → Finset V, ∀ i ∈ I, f i ⊆ A i ∧ (f i).card = 2 ∧
      (∀ z ∈ S, good (f i) z) ∧
      ∀ j ∈ I, i ≠ j → ∀ z ∈ f j, good (f i) z := by
  induction I using Finset.induction_on generalizing A S with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i I hi ih =>
    have hB := Nat.choose_pos hr
    have hR : 0 < r := by omega
    rw [card_insert_of_notMem hi] at hK
    have ai := ha i (mem_insert_self _ _)
    have hiSize := hl i (mem_insert_self _ _)
    have hh : r ≤ (A i).card :=
      (Nat.le_mul_of_pos_right _ (pow_pos hB _)).trans hiSize
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hh
    let P := (T.powersetCard 2).filter fun p => ∀ z ∈ S, good p z
    let m := r * (r.choose 2)^I.card
    have hm : 0 < m := Nat.mul_pos hR (pow_pos hB _)
    have rest {j : ι} (hj : j ∈ I) : j ∈ insert i I := mem_insert.mpr (Or.inr hj)
    have hjne {j : ι} (hj : j ∈ I) : j ≠ i := by
      rintro rfl
      exact hi hj
    have hsize : ∀ j ∈ I, P.card * m ≤ (A j).card ∧ 0 < (A j).card := by
      intro j hj
      have hjl := hl j (rest hj)
      rw [card_insert_of_notMem hi, pow_succ, ← mul_assoc] at hjl
      have hp : P.card ≤ r.choose 2 := by
        apply (card_filter_le _ _).trans
        rw [card_powersetCard, ht]
      exact ⟨(Nat.mul_le_mul_right m hp).trans ((Nat.mul_comm _ _).le.trans hjl),
        (Nat.mul_pos hm hB).trans_le hjl⟩
    have hhits (u : ι → V) (hu : ∀ j ∈ I, u j ∈ A j) :
        ∃ p ∈ P, ∀ j ∈ I, good p (u j) := by
      have hdis : Disjoint (S ∪ I.image u) (X i) := by
        rw [disjoint_union_left]
        refine ⟨hs i (mem_insert_self _ _), disjoint_left.mpr ?_⟩
        intro z hz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
        exact disjoint_left.mp (hd j (rest hj) i (mem_insert_self _ _) (hjne hj))
          (ha j (rest hj) (hu j hj))
      have hcard : (S ∪ I.image u).card ≤ K :=
        (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans (by omega))
      obtain ⟨p, hp, hgood⟩ := hit i (mem_insert_self _ _) T (hT.trans ai) ht
        _ hdis hcard
      exact ⟨p, mem_filter.mpr ⟨hp, fun z hz => hgood z (mem_union_left _ hz)⟩,
        fun j hj => hgood _ (mem_union_right _ (mem_image_of_mem _ hj))⟩
    obtain ⟨p, hp, hkeep⟩ := reserve I A P good m hm hsize hhits
    obtain ⟨hpT, hps⟩ := mem_filter.mp hp
    obtain ⟨hpSub, hp2⟩ := mem_powersetCard.mp hpT
    have hpa := hpSub.trans hT
    let A' := fun j => (A j).filter (good p)
    have hs' : ∀ j ∈ I, Disjoint (S ∪ p) (X j) := by
      intro j hj
      rw [disjoint_union_left]
      exact ⟨hs j (rest hj), (hd i (mem_insert_self _ _) j (rest hj)
        (hjne hj).symm).mono_left (hpa.trans ai)⟩
    have hc := card_union_le S p
    obtain ⟨f, hf⟩ := ih A' (S ∪ p) (by omega)
      (fun j hj l hl' => hd j (rest hj) l (rest hl')) hs'
      (fun j hj => (filter_subset _ _).trans (ha j (rest hj))) hkeep
      (fun j hj => hit j (rest hj))
    let out := fun j => if j = i then p else f j
    refine ⟨out, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp only [out, if_true]
      refine ⟨hpa, hp2, hps, ?_⟩
      intro l hl' hne z hz
      rw [if_neg hne.symm] at hz
      have hlI := (mem_insert.mp hl').resolve_left hne.symm
      exact (mem_filter.mp ((hf l hlI).1 hz)).2
    · have hji := hjne hj
      have hfj := hf j hj
      simp only [out, if_neg hji]
      refine ⟨hfj.1.trans (filter_subset _ _), hfj.2.1,
        fun z hz => hfj.2.2.1 z (mem_union_left _ hz), ?_⟩
      intro l hl' hne z hz
      rcases mem_insert.mp hl' with hli | hli
      · rw [if_pos hli] at hz
        exact hfj.2.2.1 _ (mem_union_right _ hz)
      · rw [if_neg (hjne hli)] at hz
        exact hfj.2.2.2 l hli hne z hz

#print axioms reserve
#print axioms choose_pairs
end

noncomputable def overlap (a s j : ℝ) :=
  a*j + j*(j-1)*(j-2)/6 + s*j*(j-1)/2

/-- Convexity on [2,v] written in chord form, with s extra faces per pair. -/
theorem overlap_chord {a s j v : ℝ} (hs : 0 ≤ s) (hj : 2 ≤ j) (hv : j ≤ v) :
    (v-2) * overlap a s j ≤
      (v-j) * overlap a s 2 + (j-2) * overlap a s v := by
  have h : 0 ≤ (v-j)*(j-2)*(v-2)*(j+v-1+3*s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)
  unfold overlap
  linarith only [h]

/-- Coefficients of k in the endpoint exponent per free vertex.
    The two regimes spend q or 2q repeated vertices. -/
theorem linear_margins (C L : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    let q := 100*(C+L+20)
    1 + (L+4)/3 + (C-q)/3 - 1/2 + 1/2 ≤ -q/8 ∧
    1 + (L+4)/3 + (C-2*q)/3 - 1/2 + q/2 ≤ -q/8 := by
  dsimp
  constructor <;> linarith

theorem drc_exponent {k m β : ℝ} (hk : 8 ≤ k * β) (hm : 0 ≤ m)
    (hl : 32*k^2 ≤ m*β) (hk' : 0 ≤ k) :
    k^3/6 + m - k*β*m/4 ≤ -3*k^3 := by
  linarith only [mul_le_mul_of_nonneg_right hk hm, mul_le_mul_of_nonneg_right hl hk',
    show 0 ≤ k^3 by positivity]

#print axioms overlap_chord
#print axioms linear_margins
#print axioms drc_exponent
end Erdos564ColumnObstruction
