import Obstruction
import Shapes

namespace Halin
open Tree

theorem fixed_lower {t : Tree} (ht : t ≠ leaf) (h : Inner t) : 7 ≤ t.size := by
  by_contra n
  have eq := (six_iff ht (by omega)).mp h.adaptive
  exact noInnerSix (eq ▸ h)

theorem fixed_shapes {t : Tree} (ht : t ≠ leaf) (n : t.size ≤ 7) :
    (One t ↔ t ∈ seven) ∧ (Inner t ↔ t ∈ seven) := by
  have h (a : Inner t) : t ∈ seven :=
    seven_shapes ht (Nat.le_antisymm n (fixed_lower ht a)) a.adaptive
  exact ⟨⟨fun a => h a.inner,seven_yes⟩,⟨h,fun a => (seven_yes a).inner⟩⟩

def Minimum (condition : Tree → Prop) (n : Nat) :=
  (∃ t, t ≠ leaf ∧ t.size = n ∧ condition t) ∧
    ∀ t, t ≠ leaf → condition t → n ≤ t.size

theorem minima : Minimum One 7 ∧ Minimum Inner 7 ∧ Minimum Adaptive 6 := by
  have y : One tSone := ⟨_,_,strict_fixed strictSone⟩
  exact ⟨⟨⟨tSone,by decide,rfl,y⟩,fun _ h a => fixed_lower h a.inner⟩,
    ⟨⟨tSone,by decide,rfl,y.inner⟩,fun _ => fixed_lower⟩,
    ⟨⟨Six,by decide,rfl,six_yes⟩,fun _ => at_least_six⟩⟩

theorem nonempty_menu {t m} (h : Covers t m) : 1 ≤ m.length := by
  obtain ⟨x,hx,_⟩ := h Ezero
  cases m with
  | nil => cases hx
  | cons => simp

theorem single_menu {t} : One t ↔ ∃ m, Covers t m ∧ m.length = 1 := by
  constructor
  · rintro ⟨f,u,h⟩
    exact ⟨[(f,u)],fun e => ⟨(f,u),by simp,h e⟩,rfl⟩
  · rintro ⟨m,h,n⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp n
    refine ⟨x.1,x.2,fun e => ?_⟩
    obtain ⟨y,m,w⟩ := h e
    rw [List.mem_singleton.mp m] at w
    exact w

theorem two_minimum : Covers Six menu ∧ menu.length = 2 ∧
    ∀ m, Covers Six m → 2 ≤ m.length := by
  refine ⟨two_cover,rfl,fun m h => ?_⟩
  have n := nonempty_menu h
  by_contra a
  exact noInnerSix (single_menu.mpr ⟨m,h,by omega⟩).inner

theorem mirror_classes : reps.Nodup ∧ reps.length = 3 ∧
    (∀ t ∈ reps, t.reflect ∉ reps) ∧
    (∀ t ∈ seven, t ∈ reps ∨ t.reflect ∈ reps) ∧
    (∀ t ∈ seven, t ≠ t.reflect) := by decide
end Halin
#print axioms Halin.minima
#print axioms Halin.fixed_shapes
#print axioms Halin.two_minimum
#print axioms Halin.single_menu
#print axioms Halin.mirror_classes
