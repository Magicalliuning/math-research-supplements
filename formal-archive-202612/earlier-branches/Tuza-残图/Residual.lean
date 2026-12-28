import Mathlib.Tactic.LinearCombination

namespace TuzaResidual

/-- An edge-minimum strict failure. Each of the three residual targets
is attainable because the proper-subgraph bound is integral. -/
theorem minimality (k t p c r d s : ℤ)
    (bad : 2*k < t) (oneCover : t ≤ c+1) (oneBound : c ≤ 2*p) (onePack : p ≤ k)
    (triCover : t ≤ d+3) (triBound : d ≤ 2*r) (triPack : r+1 ≤ k)
    (twoCover : t ≤ 2*s+6) (twoPack : s+2 ≤ k) :
    t = 2*k+1 ∧ p=k ∧ c=2*k ∧ r=k-1 ∧ d=2*(k-1) ∧ s=k-2 := by omega

/-- Local loss estimates under deletion of one, two or three edges. -/
theorem tight_loss (p r d m : ℤ) (mono : r ≤ p)
    (cover : 2*p ≤ d+m) (tuza : d ≤ 2*r) :
    (m=1 → r=p) ∧ (m=2 → r<p → r+1=p ∧ d=2*r) ∧ (m=3 → p ≤ r+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro; omega
  · intro _ _; omega
  · intro; omega

/-- Once a pair of spokes is a blocker, the surviving tight cost
buys both. No endpoint count is lost when the third rim is restored. -/
theorem pay_blocker (p r c : ℤ) (blocked : r < p) (bound : c ≤ 2*r) :
    c+2 ≤ 2*p := by omega

/-- If even one rim can be covered for free in every component,
the two other rim purchases suffice. -/
theorem finish (k p c t : ℤ) (sum : p+1=k)
    (paid : c ≤ 2*p) (restore : t ≤ c+2) : t ≤ 2*k := by omega

/-- Reducibility when only one colour crosses a component. -/
theorem peel (k p q c t : ℤ)
    (extend : q+p ≤ k) (sub : c ≤ 2*q)
    (cover : t ≤ c+2*p) : t ≤ 2*k := by omega

theorem star_deficit (n k r : ℤ) (sum : k=n+1)
    (threeSpokes : n ≤ r+1) (noGain : r+3 ≤ k) : False := by omega

/-- A spoke in component v may block either of two different apexes.
The two other components w,s each need avoid only a single edge. -/
theorem two_arms (p w s rest k r : ℤ)
    (sum : p+w+s+rest+1=k) (noGain : r+w+s+rest+2 ≤ k) :
    r < p := by omega

/-- If a third-colour page can be appended after deleting two
central spokes, moving the other two components frees both outside
spokes, contradicting maximality. -/
theorem third_colour (k p q other : ℤ)
    (sum : p+other+1=k) (possible : p ≤ q+1)
    (noGain : q+other+3 ≤ k) : False := by omega

/-- Two disjoint feasible supports of one colour. At any outside vertex
the other colours cannot occur. Each colour has a page missing it.
This is the abstract application of the one-colour deletion lemma. -/
theorem disjoint_supports {V : Type*} (S T : V → Prop)
    (other : V → Prop)
    (meet : ∀ v, other v → S v ∨ T v ∨ ∃ x, S x ∧ T x)
    (sep : ∀ v, S v → ¬ T v)
    (peelRule : ∀ v, ¬S v → ¬T v → other v) :
    ∀ v, S v ∨ T v := by
  intro v
  by_cases a : S v
  · exact Or.inl a
  by_cases b : T v
  · exact Or.inr b
  rcases meet v (peelRule v a b) with h|h|⟨x,hx,hy⟩
  · contradiction
  · contradiction
  · exact False.elim (sep x hx hy)

/-- Pairwise intersecting singleton or two-element supports have
a common centre or use at most three components. -/
theorem intersecting {V : Type*} (E : V → V → Prop)
    {a b : V} (edge : E a b)
    (symm : ∀ v w, E v w → E w v)
    (meet : ∀ v w x y, E v w → E x y → v=x ∨ v=y ∨ w=x ∨ w=y)
    (noCenter : ∀ v, ∃ x y, E x y ∧ x ≠ v ∧ y ≠ v) :
    ∃ c, ∀ x y, E x y → x=a ∨ x=b ∨ x=c := by
  have step : ∀ v w, E v w → ∃ x, E w x ∧ w ≠ v ∧ x ≠ v := by
    intro v w h
    obtain ⟨x,y,he,hx,hy⟩ := noCenter v
    rcases meet v w x y h he with e|e|e|e
    · exact False.elim (hx e.symm)
    · exact False.elim (hy e.symm)
    · subst w; exact ⟨y,he,hx,hy⟩
    · subst w; exact ⟨x,symm x y he,hy,hx⟩
  obtain ⟨c,bc,ba,ca⟩ := step a b edge
  obtain ⟨d,ad,_,db⟩ := step b a (symm a b edge)
  have cd := meet b c a d bc ad
  have h : c=d := by grind
  subst d
  refine ⟨c, ?_⟩
  intro x y e
  have m1 := meet x y a b e edge
  have m2 := meet x y b c e bc
  have m3 := meet x y a c e ad
  grind

/-- Three leaves with no monochromatic pair and all three colours
in their union have a rainbow transversal. -/
theorem three_leaves (a b c d e f g h i : Prop)
    (l₁ : a ∨ b ∨ c) (l₂ : d ∨ e ∨ f) (l₃ : g ∨ h ∨ i)
    (c₁ : a ∨ d ∨ g) (c₂ : b ∨ e ∨ h) (c₃ : c ∨ f ∨ i)
    (p₁ : b ∨ c ∨ e ∨ f) (p₂ : a ∨ c ∨ d ∨ f) (p₃ : a ∨ b ∨ d ∨ e)
    (p₄ : b ∨ c ∨ h ∨ i) (p₅ : a ∨ c ∨ g ∨ i) (p₆ : a ∨ b ∨ g ∨ h)
    (p₇ : e ∨ f ∨ h ∨ i) (p₈ : d ∨ f ∨ g ∨ i) (p₉ : d ∨ e ∨ g ∨ h) :
    (a ∧ e ∧ i) ∨ (a ∧ f ∧ h) ∨ (b ∧ d ∧ i) ∨ (b ∧ f ∧ g) ∨ (c ∧ d ∧ h) ∨ (c ∧ e ∧ g) := by
  grind

/-- A bipartite graph on two pairs, without isolated vertices. -/
theorem grid (a b c d : Prop) (l₁ : a ∨ b) (l₂ : c ∨ d)
    (r₁ : a ∨ c) (r₂ : b ∨ d) : (a ∧ d) ∨ (b ∧ c) := by grind

/-- In a fully split four-component pattern, two adjacent triangles
with labels x,y share side 12. Side 13 can carry only x, and side 24
can carry only y. -/
theorem unique_labels {V : Type*} (ab ac ad bc bd : V → Prop)
    {x y : V} (ax : ab x) (ay : ab y) (cx : ac x) (dy : bd y)
    (dx : bc x) (cy : ad y)
    (opposite : ∀ v, ac v → ¬bd v)
    (noRainbowA : ∀ p q r, ab p → ac q → ad r → p=q ∨ p=r ∨ q=r)
    (noRainbowB : ∀ p q r, ab p → bc q → bd r → p=q ∨ p=r ∨ q=r) :
    x ≠ y ∧ (∀ v, ac v → v=x) ∧ (∀ v, bd v → v=y) := by
  have ne : x ≠ y := by intro h; subst y; exact opposite x cx dy
  refine ⟨ne, ?_, ?_⟩
  · intro v hv
    have eq := noRainbowA x v y ax hv cy
    have vn : v ≠ y := by intro h; subst v; exact opposite y hv dy
    grind
  · intro v hv
    have eq := noRainbowB y x v ay dx hv
    have vn : v ≠ x := by intro h; subst v; exact opposite x cx hv
    grind

end TuzaResidual

namespace TuzaResidual

/-- A whole packing in D plus any two colours extends using one
feasible page of the remaining colour outside D. -/
theorem outside_extension (k localP outsideP q : ℤ)
    (sum : localP+outsideP+1=k)
    (combine : q+outsideP+1 ≤ k) : q ≤ localP := by omega

end TuzaResidual

#print axioms TuzaResidual.minimality
#print axioms TuzaResidual.tight_loss
#print axioms TuzaResidual.outside_extension
#print axioms TuzaResidual.pay_blocker
#print axioms TuzaResidual.finish
#print axioms TuzaResidual.peel
#print axioms TuzaResidual.star_deficit
#print axioms TuzaResidual.two_arms
#print axioms TuzaResidual.third_colour
#print axioms TuzaResidual.disjoint_supports
#print axioms TuzaResidual.intersecting
#print axioms TuzaResidual.three_leaves
#print axioms TuzaResidual.grid
#print axioms TuzaResidual.unique_labels
