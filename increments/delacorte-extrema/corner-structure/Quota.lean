import NestedTests

/- One common bonus for cells outside a proposed region. If the price
   inequality excludes k such misses it proves a lower bound on how
   many printed labels must be inside the region. -/
noncomputable section
namespace DelacorteFilter
open Finset
open scoped Classical
variable {P R : Type} [Fintype P]
variable (L : Finset P) (S : Finset R)

def misses (q : P ≃ R) := L.filter fun i => q i ∉ S

def mark (i : P) (s : R) : ℤ := if i ∈ L ∧ s ∉ S then 1 else 0

theorem count (q : P ≃ R) : ∑ i, mark L S i (q i) = ((misses L S q).card : ℤ) := by
  have e : (univ.filter fun i => i ∈ L ∧ q i ∉ S) = misses L S q := by
    ext i; simp [misses]
  unfold mark
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

def rewarded (g : Test P R) (k : ℕ) (r : ℤ) : Test P R :=
  ⟨fun i s => g.gain i s + r * mark L S i s, g.target + r * k⟩

theorem accepting {q : P ≃ R} {g : Test P R} {k : ℕ} {r : ℤ}
    (base : g.accepts q) (need : k ≤ (misses L S q).card) (pos : 0 ≤ r) :
    (rewarded L S g k r).accepts q := by
  simp only [Test.accepts,rewarded,sum_add_distrib,← mul_sum,count]
  exact add_le_add base (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr need) pos)

variable [Fintype R]

theorem quota {q : P ≃ R} {g : Test P R} {k : ℕ} {r : ℤ}
    {ok : P → R → Prop} (pos : 0 ≤ r)
    (price : (rewarded L S g k r).refutes ok)
    (fit : ∀ i, ok i (q i)) (high : g.accepts q) :
    (misses L S q).card < k := by
  by_contra! many
  exact ((Test.restricted _ _ q).mp price q fit) (accepting L S high many pos)

theorem all_inside {q : P ≃ R} {g : Test P R} {r : ℤ}
    {ok : P → R → Prop} (pos : 0 ≤ r)
    (price : (rewarded L S g 1 r).refutes ok)
    (fit : ∀ i, ok i (q i)) (high : g.accepts q) :
    ∀ i ∈ L, q i ∈ S := by
  have m := quota L S pos price fit high
  intro i hi
  by_contra out
  have p := card_pos.mpr (show (misses L S q).Nonempty from ⟨i,mem_filter.mpr ⟨hi,out⟩⟩)
  omega
end DelacorteFilter

namespace DelacorteRadialBound.Pack.Nested
open DelacorteFilter Finset
variable {n : ℕ} [NeZero n]

theorem placement_quota (p : Projection n) (L : Finset (Label n)) (S : Finset (Cell n))
    (T k : ℕ) (r : ℤ) (pos : 0 ≤ r) (v : p.valid) {ok : Label n → Cell n → Prop}
    (price : (rewarded L S (p.test T) k r).refutes ok) (q : Label n ≃ Cell n)
    (fit : ∀ i, ok i (q i)) (o : obey p.pins q) (high : T < siteScore q) :
    (misses L S q).card < k :=
  quota L S pos price fit (p.necessary v q o T high)

end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteFilter.count
#print axioms DelacorteFilter.accepting
#print axioms DelacorteFilter.quota
#print axioms DelacorteFilter.all_inside
#print axioms DelacorteRadialBound.Pack.Nested.placement_quota
