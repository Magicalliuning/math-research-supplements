import NestedBundle

namespace DelacorteRadialBound.Pack.Nested
open Finset
variable {n : ℕ} [NeZero n]

/-- The two accounts share an entire dynamic program when the arrays and
    the prefix biases agree. The coordinates of the labels need not agree. -/
def Bundle.oneAxis (b : Bundle n) (pins : Array (Option (Cell n))) (sc : ℤ) : Prop :=
  b.base.accurate pins sc ∧ (∀ j ∈ b.ids, (b.cut j).correct b.base pins sc) ∧
  (∀ i ∈ b.ids, ∀ j ∈ b.ids, b.key i = b.key j → i = j) ∧
  checked n b.base.count b.base.X b.dx (b.bill Cut.bX) = true ∧
  (∀ j ∈ b.ids, (b.cut j).bX = (b.cut j).bY)

instance (b : Bundle n) (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (b.oneAxis pins sc) := by unfold Bundle.oneAxis;infer_instance

theorem Bundle.bothAxes (b : Bundle n) {pins : Array (Option (Cell n))} {sc : ℤ}
    (e : b.base.X = b.base.Y) (r : b.dx = b.dy) (a : b.oneAxis pins sc) :
    b.check pins sc := by
  obtain ⟨size,verify,inj,xok,bias⟩ := a
  have same : b.bill Cut.bX = b.bill Cut.bY := by
    funext t z
    unfold Bundle.bill
    apply sum_congr rfl
    intro j hj
    rw [bias j hj]
  exact ⟨size,verify,inj,xok,by rw [← e,← r,← same];exact xok⟩

omit [NeZero n] in
theorem distinct_keys {m : ℕ} (b : Fin m → Bundle n) (assign : ℕ → ℕ)
    (ok : ∀ i, ∀ d ∈ (b i).keys, assign d = i.val) :
    ∀ i j, i ≠ j → Disjoint (b i).keys (b j).keys := by
  intro i j ne
  refine disjoint_left.mpr (fun d s t => ne ?_)
  exact Fin.ext ((ok _ d s).symm.trans (ok _ d t))

end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteRadialBound.Pack.Nested.Bundle.bothAxes
#print axioms DelacorteRadialBound.Pack.Nested.distinct_keys
