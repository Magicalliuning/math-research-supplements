import NestedBundle
import FilterCore

namespace DelacorteRadialBound.Pack.Nested
open Finset DelacorteFilter
variable {n : ℕ} [NeZero n]

/-- A choice of verified local charges. The row and cell prices are left
    free so that they can adapt to later exclusions. -/
structure Projection (n : ℕ) where
  size : ℕ
  sc : ℤ
  pins : Array (Option (Cell n))
  bank : Fin size → Bundle n
  menu : Label n → Finset (Fin size)

namespace Projection
variable (p : Projection n)

def valid : Prop :=
  0 < p.sc ∧ (∀ i j, i ≠ j → Disjoint (p.bank i).keys (p.bank j).keys) ∧
  ∀ i, (p.bank i).check p.pins p.sc

def test (T : ℕ) : Test (Label n) (Cell n) where
  gain := fun i s => p.sc * (weight n i * radius n s) -
    ∑ j ∈ p.menu i, (p.bank j).base.grant i s
  target := p.sc * (4*((T:ℤ)+1)) -
    ∑ j, ((p.bank j).base.X.margin + (p.bank j).base.Y.margin)

/-- Every board strictly above T passes the assignment test. An accepted
    assignment need not by itself give a board with such a score. -/
theorem necessary (v : p.valid) (q : Label n ≃ Cell n)
    (ob : obey p.pins q) (T : ℕ) (high : T < siteScore q) : (p.test T).accepts q := by
  by_contra bad
  have lt := lt_of_not_ge bad
  apply high.not_ge
  refine cap q p.sc v.1 p.pins ob p.bank p.menu v.2.1 v.2.2
    (fun i => (p.test T).gain i (q i)) (fun _ => 0) ?_ T ?_
  · intro i
    simp only [test,add_zero,sub_add_cancel,le_refl]
  simp only [sum_const_zero,add_zero]
  exact lt_sub_iff_add_lt.mp lt

end Projection

variable {I : Type} (family : I → Projection n)

/-- Intersection is enforced through one common set of possible edges.
    Every high board continues to have all its edges there. -/
theorem survive (T : ℕ) (A : Finset (Label n × Cell n))
    (good : ∀ k, (family k).valid) (q : Label n ≃ Cell n)
    (keep : fits A q) (ob : ∀ k, obey (family k).pins q)
    (high : T < siteScore q) :
    fits (core (fun k => (family k).test T) A) q :=
  kept _ q keep fun k => (family k).necessary (good k) q (ob k) T high

/-- Exact reduction on any set of allowed cells. The reverse implication
    uses the threshold test, even if many lower-scoring boards were lost. -/
theorem reduce (T : ℕ) (A : Finset (Label n × Cell n)) (good : ∀ k, (family k).valid) :
    (∀ q, fits A q → (∀ k, obey (family k).pins q) → siteScore q ≤ T) ↔
    ∀ q, fits (core (fun k => (family k).test T) A) q →
      (∀ k, obey (family k).pins q) → siteScore q ≤ T := by
  constructor
  · intro f q fit
    exact f q (fun i => (greatest _ A).1 (fit i))
  intro f q fit ob
  by_contra! bad
  exact bad.not_ge (f q (survive family T A good q fit ob bad) ob)

end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteRadialBound.Pack.Nested.Projection.necessary
#print axioms DelacorteRadialBound.Pack.Nested.survive
#print axioms DelacorteRadialBound.Pack.Nested.reduce
