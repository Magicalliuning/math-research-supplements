import TensorLimit

/-! Failure of the original all-dimensional assertion iff a single finite alphabet,
a cost at each letter, and a zero-sum test strictly separate. -/

open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace LatticeMix

def reject {d : ℕ} (n : ℕ) (S : Finset (Site d)) (a : S → ℤ) (b : ℤ) : Bool :=
  decide (∀ z : Fin n → S, (∀ j, ∑ i, (z i).val j = 0) → b < ∑ i, a (z i))

def zeroExtend {d : ℕ} (S : Finset (Site d)) (a : S → ℤ) (z : Site d) : ℤ :=
  if h : z ∈ S then a ⟨z,h⟩ else 0

theorem reject_iff {d n : ℕ} (S : Finset (Site d)) (a : Site d → ℤ) (r : ℝ) :
    reject n S (fun z => a z.val) ⌊r⌋ = true ↔
      ¬∃ z : Fin n → Site d, (∀ i, z i ∈ S) ∧ (∀ j, ∑ i, z i j = 0) ∧
        (∑ i, (a (z i) : ℝ)) ≤ r := by
  rw [reject,decide_eq_true_eq]
  constructor
  · rintro h ⟨z,hz,hs,hc⟩
    have hl : ⌊r⌋ < ∑ i, a (z i) := h (fun i => ⟨z i,hz i⟩) hs
    apply hl.not_ge
    rw [Int.le_floor]
    push_cast
    exact hc
  · intro h z hs
    by_contra! ht
    rw [Int.le_floor] at ht
    push_cast at ht
    exact h ⟨fun i => (z i).val,fun i => (z i).property,hs,ht⟩

def Obstruction {d : ℕ} (n : ℕ) (K : Set (E d)) (k : ℕ) : Prop :=
  ∃ (S : Finset (Site d)) (a : S → ℤ),
    Active k (∫ y, y ∂uniformOn K) K ⊆ (S : Set (Site d)) ∧
    reject n S a ⌊(n : ℝ) * ∫ x, testCost k (∫ y, y ∂uniformOn K)
      S (zeroExtend S a) x ∂uniformOn K⌋ = true

theorem not_admits_iff {d n k : ℕ} {K : Set (E d)} :
    ¬Admits n K (uniformOn K) k ↔ Obstruction n K k := by
  constructor
  · intro h
    unfold Admits at h
    rw [not_forall] at h
    obtain ⟨S,hS⟩ := h
    obtain ⟨hs,hc⟩ := Classical.not_imp.mp hS
    obtain ⟨a,ha⟩ := not_forall.mp hc
    refine ⟨S,fun z => a z.val,hs,?_⟩
    have he : testCost k (∫ y, y ∂uniformOn K) S (zeroExtend S (fun z => a z.val)) =
        testCost k (∫ y, y ∂uniformOn K) S a := by
      ext x
      unfold testCost tensor
      refine Finset.sum_congr rfl fun z hz => ?_
      simp [zeroExtend,hz]
    rw [he]
    exact (reject_iff _ _ _).mpr ha
  · rintro ⟨S,a,hs,ht⟩ h
    have he : (fun z : S => zeroExtend S a z.val) = a := by
      funext z
      simp [zeroExtend,z.property]
    have h' := (reject_iff (n := n) S (zeroExtend S a) ((n : ℝ) *
      ∫ x, testCost k (∫ y, y ∂uniformOn K) S (zeroExtend S a) x ∂uniformOn K))
    rw [he] at h'
    exact (h'.mp ht) (h S hs (zeroExtend S a))

theorem fail_iff_obstruction {d n : ℕ} (hn : 0 < n) {K : Set (E d)} (hK : IsConvexBody K) :
    ¬CompletelyMixable n (uniformOn K) ↔ ∃ k : ℕ, 0 < k ∧ Obstruction n K k := by
  rw [mix_iff_every hn hK]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := not_forall.mp h
    obtain ⟨hk',hn'⟩ := Classical.not_imp.mp hk
    exact ⟨k,hk',not_admits_iff.mp hn'⟩
  · rintro ⟨k,hk,ho⟩ h
    exact (not_admits_iff.mpr ho) (h k hk)

theorem fail_iff_all_fine {d n : ℕ} (hn : 0 < n) {K : Set (E d)} (hK : IsConvexBody K) :
    ¬CompletelyMixable n (uniformOn K) ↔ ∃ b : ℕ, ∀ k > b, Obstruction n K k := by
  rw [mix_iff_unbounded hn hK]
  simp only [not_forall,not_exists,not_and,not_admits_iff]

theorem counterexample_iff_exact_grid :
    ¬ (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)) ↔
    ∃ (d : ℕ) (V : Finset (Fin d → ℚ)) (k : ℕ), 2 ≤ d ∧ 0 < k ∧
      IsConvexBody (ratHull (↑V : Set (Fin d → ℚ))) ∧
      Obstruction (d+1) (ratHull (↑V : Set (Fin d → ℚ))) k := by
  classical
  rw [← rat_critical_iff_all]
  constructor
  · intro h
    by_contra hh
    apply h
    intro d S hd hS hK
    by_contra hf
    obtain ⟨k,hk,ho⟩ := (fail_iff_obstruction (Nat.succ_pos d) hK).mp hf
    apply hh
    refine ⟨d,hS.toFinset,k,hd,hk,?_⟩
    rw [Set.Finite.coe_toFinset]
    exact ⟨hK,ho⟩
  · rintro ⟨d,S,k,hd,hk,hK,ho⟩ h
    exact (fail_iff_obstruction (Nat.succ_pos d) hK).mpr ⟨k,hk,ho⟩
      (h d _ hd S.finite_toSet hK)

#print axioms reject_iff
#print axioms fail_iff_obstruction
#print axioms fail_iff_all_fine
#print axioms counterexample_iff_exact_grid
end LatticeMix
