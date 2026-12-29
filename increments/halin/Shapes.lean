import Depth
import Upper
namespace Halin
open Tree

theorem tiny {t : Tree} (h : t.size = 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | node l r =>
    simp only [size] at h
    have := l.positive
    have := r.positive
    omega

theorem cherry {t : Tree} (h : t.size = 2) : t = node leaf leaf := by
  cases t with
  | leaf => contradiction
  | node l r =>
    simp only [size] at h
    have := l.positive
    have := r.positive
    rw [tiny (t:=l) (by omega),tiny (t:=r) (by omega)]

theorem at_least_six {t} (ht : t ≠ leaf) (a : Adaptive t) : 6 ≤ t.size := by
  obtain ⟨u,v,w,x,y,z,rfl⟩ := depth ht a
  simp only [size]
  have := u.positive
  have := v.positive
  have := w.positive
  have := x.positive
  have := y.positive
  have := z.positive
  omega

theorem six_iff {t : Tree} (ht : t ≠ leaf) (n : t.size ≤ 6) :
    Adaptive t ↔ t = Six := by
  refine ⟨fun a => ?_,fun h => h.symm ▸ six_yes⟩
  obtain ⟨u,v,w,x,y,z,rfl⟩ := depth ht a
  simp only [size] at n
  have := u.positive
  have := v.positive
  have := w.positive
  have := x.positive
  have := y.positive
  have := z.positive
  rw [tiny (t:=u) (by omega),tiny (t:=v) (by omega),tiny (t:=w) (by omega),
      tiny (t:=x) (by omega),tiny (t:=y) (by omega),tiny (t:=z) (by omega)]
  rfl

theorem seven_shapes {t : Tree} (ht : t ≠ leaf) (n : t.size = 7) (a : Adaptive t) :
    t ∈ seven := by
  obtain ⟨u,v,w,x,y,z,rfl⟩ := depth ht a
  simp only [size] at n
  have := u.positive
  have := v.positive
  have := w.positive
  have := x.positive
  have := y.positive
  have := z.positive
  have h : u.size = 2 ∨ v.size = 2 ∨ w.size = 2 ∨ x.size = 2 ∨ y.size = 2 ∨ z.size = 2 := by
    omega
  rcases h with h|h|h|h|h|h <;>
    rw [cherry h] <;>
    repeat' first | rw [tiny (t:=u) (by omega)] | rw [tiny (t:=v) (by omega)] |
      rw [tiny (t:=w) (by omega)] | rw [tiny (t:=x) (by omega)] |
      rw [tiny (t:=y) (by omega)] | rw [tiny (t:=z) (by omega)]
  all_goals decide

theorem seven_iff {t : Tree} (n : t.size = 7) :
    Adaptive t ↔ t ∈ seven := by
  have ht : t ≠ leaf := by rintro rfl; contradiction
  exact ⟨seven_shapes ht n,fun h => (seven_yes h).inner.adaptive⟩

theorem counts : seven.Nodup ∧ seven.length = 6 ∧ reps.length = 3 ∧
    (∀ t ∈ seven, t.size = 7) ∧ Six.reflect = Six ∧ Six.size = 6 := by decide
end Halin
#print axioms Halin.at_least_six
#print axioms Halin.six_iff
#print axioms Halin.seven_iff
#print axioms Halin.counts
