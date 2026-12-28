import Std
namespace Fans

/-- Distances to a first common colour give disjoint prefixes.
Only the shortest-distance inequalities on the two paths are needed. -/
theorem different_writes {α : Type} (left right : α → Prop)
    (dy dz : α → Nat) (t i j : α)
    (best : ∀ c, left c → right c → dy t + dz t ≤ dy c + dz c)
    (li : left i) (rj : right j)
    (yi : dy i < dy t) (zj : dz j < dz t) : i ≠ j := by
  rintro rfl
  have h := best i li rj
  omega

/-- On an edge, c is its current colour, t is common and the two
nonempty initial sets have witnesses p and q. Common reachability
implies that at least one end sees a free colour from the other end. -/
theorem charged (c t p q : Fin 3)
    (Y Z : Fin 3 → Prop)
    (yt : Y t) (zt : Z t) (yp : Y p) (zq : Z q)
    (moveY : Y q → Y c) (moveZ : Z p → Z c) :
    Y c ∨ Z c := by
  apply Classical.byContradiction
  intro h
  have ny : ¬Y c := fun a => h (Or.inl a)
  have nz : ¬Z c := fun a => h (Or.inr a)
  have ct : c ≠ t := by rintro rfl; exact ny yt
  have cp : c ≠ p := by rintro rfl; exact ny yp
  have cq : c ≠ q := by rintro rfl; exact nz zq
  have tq : t ≠ q := by rintro rfl; exact ny (moveY yt)
  have tp : t ≠ p := by rintro rfl; exact nz (moveZ zt)
  have pq : p ≠ q := by rintro rfl; exact ny (moveY yp)
  omega

/-- If distinct bases never have distinct free tips, a non-monochrome
family of free pages has one common tip. -/
theorem one_tip {α β : Type} (P : α → β → Prop)
    (bound : ∀ i j x y, P i x → P j y → i ≠ j → x = y)
    {i j : α} {x y : β} (hx : P i x) (hy : P j y) (diff : i ≠ j) :
    ∀ k z, P k z → z = x := by
  intro k z hz
  by_cases h : k = i
  · subst k
    exact (bound i j z y hz hy diff).trans (bound i j x y hx hy diff).symm
  · exact bound k i z x hz hx h

/-- The payment inequality and its zero-fan supplement. -/
theorem exterior (a m t b g d delta z n : Nat)
    (cost : 2*(a+m)+b + g + z ≤ 2*m+d+t+b)
    (count : g = d+delta)
    (cold : delta = 0 → 2*a+1 ≤ t)
    (induct : t ≤ 2*n) :
    2*a+max 1 (delta+z) ≤ t ∧ a+1 ≤ n := by
  by_cases h : delta = 0
  · have hc := cold h
    omega
  · omega

theorem quarter (n s delta z w g d m : Nat)
    (gain : s+max 1 (delta+z) ≤ n)
    (roots : w ≤ 2*delta)
    (degree : g ≤ 2*w)
    (count : g = d+delta) (split : m = n+d) :
    m+3*s+3*z ≤ 4*n ∧ 0 < n ∧
    (4*n=m+3*s+3*z → g=2*w ∧ w=2*delta ∧ d=3*delta) := by
  omega

#print axioms different_writes
#print axioms charged
#print axioms one_tip
#print axioms exterior
#print axioms quarter
end Fans
