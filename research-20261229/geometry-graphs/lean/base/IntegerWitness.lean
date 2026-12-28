import RationalPolytopes
import FiniteBands

/-!
Failure of the exact upstream assertion is equivalent to a single rational hull
and a finite integer band test. Only the last combinatorial check is computed
here: the geometric labels, centroid and integrals are specified mathematically.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Computable part. A 'true' result excludes every word in the finite alphabet
having position sums in the prescribed bands and total cost at most b. -/
def rejectWords {d : ℕ} (n : ℕ) (L : Finset (ℤ × (Fin d → ℤ))) (lo hi : Fin d → ℤ)
    (b : ℤ) : Bool :=
  decide (∀ z : Fin n → L, (∀ j, lo j ≤ ∑ i, (z i).val.2 j ∧
    (∑ i, (z i).val.2 j) ≤ hi j) → b < ∑ i, (z i).val.1)

noncomputable def lowEnd {d : ℕ} (n l : ℕ) (s : V d) (j : Fin d) : ℤ :=
  ⌈(l : ℝ) * s j⌉ - n

noncomputable def highEnd {d : ℕ} (l : ℕ) (s : V d) (j : Fin d) : ℤ :=
  ⌊(l : ℝ) * s j⌋

private theorem band_integer {d n : ℕ} (l : ℕ) (s : V d) (z : Fin n → ℤ × (Fin d → ℤ)) :
    fitsBand l s z ↔ ∀ j, lowEnd n l s j ≤ ∑ i, (z i).2 j ∧
      (∑ i, (z i).2 j) ≤ highEnd l s j := by
  unfold fitsBand lowEnd highEnd
  apply forall_congr'
  intro j
  rw [sub_le_iff_le_add, Int.ceil_le, Int.le_floor]
  push_cast
  exact and_comm

theorem rejectWords_iff {d n : ℕ} (l : ℕ) (L : Finset (ℤ × (Fin d → ℤ)))
    (s : V d) (r : ℝ) :
    rejectWords n L (lowEnd n l s) (highEnd l s) ⌊r⌋ = true ↔
      ¬ ∃ z : Fin n → ℤ × (Fin d → ℤ), (∀ i, z i ∈ L) ∧ fitsBand l s z ∧
        (∑ i, ((z i).1 : ℝ)) ≤ r := by
  rw [rejectWords,decide_eq_true_eq]
  constructor
  · rintro h ⟨z,hz,hb,hr⟩
    have ht := h (fun i => ⟨z i,hz i⟩) ((band_integer l s z).mp hb)
    apply ht.not_ge
    change (∑ i, (z i).1) ≤ ⌊r⌋
    rw [Int.le_floor]
    push_cast
    exact hr
  · intro h z hz
    by_contra! he
    rw [Int.le_floor] at he
    push_cast at he
    exact h ⟨fun i => (z i).val, fun i => (z i).property,
      (band_integer l s _).mpr hz, he⟩

def HasBandWitness {d : ℕ} (n : ℕ) (K : Set (V d)) : Prop :=
  ∃ (k l : ℕ) (a : (Fin d → ℤ) → ℤ) (L : Finset (ℤ × (Fin d → ℤ))),
    0 < k ∧ 0 < l ∧ (Function.support a).Finite ∧
    (↑L : Set (ℤ × (Fin d → ℤ))) = cellLabel k l a '' K ∧
    rejectWords n L (lowEnd n l (n • ∫ y, y ∂uniformOn K))
      (highEnd l (n • ∫ y, y ∂uniformOn K)) ⌊(n : ℝ) * ∫ y, boxValue k a y ∂uniformOn K⌋ = true

theorem fail_iff_band_witness {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hK : IsConvexBody K) :
    ¬ CompletelyMixable n (uniformOn K) ↔ HasBandWitness n K := by
  classical
  have hp := uniformOn_probability hK
  rw [mix_iff_band hn hK.1 _ (uniformOn_ae hK.1)]
  constructor
  · intro h
    by_contra hh
    apply h
    intro k a hk ha l hl
    let L := (cellLabel_finite k l a hK.1).toFinset
    have he : (↑L : Set (ℤ × (Fin d → ℤ))) = cellLabel k l a '' K :=
      Set.Finite.coe_toFinset _
    by_contra hv
    apply hh
    refine ⟨k,l,a,L,hk,hl,ha,he,(rejectWords_iff _ _ _ _).mpr ?_⟩
    rintro ⟨z,hz,hb,hr⟩
    apply hv
    rw [← he]
    exact ⟨z,hz,hb,hr⟩
  · rintro ⟨k,l,a,L,hk,hl,ha,he,hr⟩ h
    obtain ⟨z,hz,hb,hv⟩ := h k a hk ha l hl
    apply (rejectWords_iff _ _ _ _).mp hr
    rw [← he] at hz
    exact ⟨z,hz,hb,hv⟩

/-- The left hand side is literally the negation of the upstream 'main' type.
No uniform finite bound on d, the number of vertices, or either mesh is used. -/
theorem counterexample_iff_integer_test :
    ¬ (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)) ↔
    ∃ (d : ℕ) (S : Finset (Fin d → ℚ)), 2 ≤ d ∧ IsConvexBody (ratHull (↑S : Set (Fin d → ℚ))) ∧
      HasBandWitness (d+1) (ratHull (↑S : Set (Fin d → ℚ))) := by
  classical
  rw [← rat_critical_iff_all]
  constructor
  · intro h
    by_contra hh
    apply h
    intro d S hd hS hK
    by_contra hf
    apply hh
    refine ⟨d,hS.toFinset,hd,?_⟩
    rw [Set.Finite.coe_toFinset]
    exact ⟨hK,(fail_iff_band_witness (Nat.succ_pos d) hK).mp hf⟩
  · rintro ⟨d,S,hd,hK,hb⟩ h
    exact (fail_iff_band_witness (Nat.succ_pos d) hK).mpr hb
      (h d _ hd S.finite_toSet hK)

#print axioms rejectWords_iff
#print axioms counterexample_iff_integer_test

end OMA.S_finance_convex_body_complete_mixability
