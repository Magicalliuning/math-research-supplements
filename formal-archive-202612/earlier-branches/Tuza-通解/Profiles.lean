import Mathlib.Tactic.LinearCombination

namespace TuzaExchange

/-- Edge restoration through a page. 'baseP' is the optimum before adding
the apex edge, 'drop' is the optimum after deleting the two spokes at x.
The formal interface assumes the one-edge bounds from the paper. -/
theorem critical_pair (k baseP baseC dropP dropC gC : ℤ)
    (proper : baseC ≤ 2*baseP) (mono : baseP ≤ k)
    (bad : 2*k < gC) (lift : gC ≤ baseC+1)
    (res : dropC ≤ 2*dropP) (add : dropP + 1 ≤ k)
    (cover : baseC ≤ dropC + 2) :
    baseP = k ∧ baseC = 2*k ∧ gC = 2*k+1 ∧ dropP = k-1 ∧ dropC = 2*k-2 := by
  omega

/-- The two profiles of a graph with a missing apex edge. A restored
packing either avoids that edge or uses a page over some x. A restored
cover either buys that edge or keeps disjoint spoke sets. -/
theorem obstruction {X : Type*} (p c pg cg d : ℤ) (px : X → ℤ)
    (tight : c = 2*p)
    (pack : p ≤ pg ∧ (∀ x, px x + 1 ≤ pg) ∧ (pg=p ∨ ∃ x, pg=px x+1))
    (cov : cg = min (c+1) d) :
    2*pg < cg ↔ (∀ x, px x < p) ∧ c < d := by
  rcases pack with ⟨hp, all, exactSize⟩
  constructor
  · intro h
    refine ⟨fun x => ?_, ?_⟩
    · have := all x
      omega
    · omega
  · rintro ⟨strict, inc⟩
    rcases exactSize with h|⟨x,h⟩
    · omega
    · have := strict x
      omega

/-- A maximum restricted score is achieved by a subset of the unrestricted
choices, precisely when some old optimum is in that subset. Scores are
maximized, not costs. No finiteness is needed once optima are given. -/
theorem restricted {A : Type*} (score : A → ℤ) (ok : A → Prop)
    (m n : ℤ) (best : ∀ x, score x ≤ m)
    (sub : ∀ x, ok x → score x ≤ n) (existsSub : ∃ x, ok x ∧ score x = n) :
    (n = m ↔ ∃ x, ok x ∧ score x = m) := by
  rcases existsSub with ⟨x,hx,sx⟩
  have := best x
  constructor
  · intro h
    exact ⟨x,hx,sx.trans h⟩
  · rintro ⟨y,hy,sy⟩
    have := sub y hy
    omega

/-- If the common neighbourhood loses both incidences at x, the
constant part of the cover objective drops by two. -/
theorem pair_profiles (p c b d pm cm bm : ℤ)
    (original : c=d-b) (deleted : cm=d-2-bm)
    (dropP : pm=p-1) (dropC : cm=c-2) : pm+1=p ∧ bm=b := by omega

/-- Regression against accidentally halving the odd component correction.
An isolated 5-cycle has s=5, c=2, l=2 and t=5 variable transfers. -/
theorem odd_coefficient :
    let s : ℕ := 5
    let c : ℕ := 2
    let l : ℕ := 2
    let t : ℕ := 5
    t+c = l+s ∧ s=2*c+1 ∧ 2*t > 2*l+2*c+1 ∧ 2*t = 2*l+2*c+2 := by decide

end TuzaExchange

namespace TuzaExchange

/-- Deleting any set of terminal incidences in a hypothetical minimum
counterexample. The inequalities are ordinary (integral) Tuza in the
smaller instances. -/
theorem joint_loss (p w d m r b r' b' : ℤ)
    (tight : d-w = 2*p)
    (smaller : d-m-w+b ≤ 2*(p-r))
    (restored : d-m-w+b' ≤ 2*(p-r')) :
    2*r+b ≤ m ∧ 2*r'+b' ≤ m := by omega

/-- For two optimal mask pairs with a strictly worse meet,
the induced-edge cover cost violates submodularity. -/
theorem crossing (a b meet join ca cb cm cj top : ℤ)
    (card : a+b = meet+join)
    (optA : a-ca = top) (optB : b-cb = top)
    (strict : meet-cm < top) (cap : join-cj ≤ top) :
    ca+cb+1 ≤ cm+cj := by omega

/-- Boolean losses on disjoint spoke pairs. The claimed conditions on m
are direct counts of removed incidences. No graph existence is asserted. -/
theorem mask_relaxation (m : ℕ) (pair hit : Bool)
    (double : pair = true → 2 ≤ m)
    (allHit : hit = true → 2 ≤ m)
    (both : pair = true → hit = true → 3 ≤ m) (pos : 1 ≤ m) :
    2*pair.toNat + hit.toNat ≤ m ∧ 2*(pair && hit).toNat + 1 ≤ m := by
  cases pair <;> cases hit <;> simp at * <;> omega

end TuzaExchange

namespace TuzaExchange

/-- Strengthened scalar example. q is the number of pairs, a,b the
remaining label counts, D,T the indicators of containing a whole pair
and meeting every pair. If T=0, u is bounded using one surviving pair. -/
theorem sized_masks (q a b D T u v : ℤ)
    (many : 5 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (di : 0 ≤ D ∧ D ≤ 1) (ti : 0 ≤ T ∧ T ≤ 1)
    (deleted : D=1 → a < q ∧ b < q)
    (hit : T=1 → a+b ≤ q) (miss : T=0 → 1 ≤ a ∧ 1 ≤ b)
    (nonempty : a+b < 2*q)
    (ru : u ≤ max D (q-2-a/2-b/2))
    (bv : v ≤ max T (4-a-b) + 1)
    (same : T=1 → v ≤ max T (4-a-b))
    (page : T=0 → u ≤ max 1 (q-2-(a-1)/2-(b-1)/2) - 1) :
    let r := max D (q-2-a/2-b/2)
    let l := max T (4-a-b)
    2*r+l ≤ 2*q-a-b ∧ 2*u+v ≤ 2*q-a-b ∧
      0 ≤ q-2-r ∧ q-2-r ≤ a/2+b/2 ∧ 0 ≤ 4-l ∧ 4-l ≤ a+b := by
  have e : T=0 ∨ T=1 := by omega
  rcases e with t|t
  · have := miss t
    have := page t
    omega
  · have := hit t
    have := same t
    omega

end TuzaExchange
