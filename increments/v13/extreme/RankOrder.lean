import DiscreteCount
import Mathlib.Data.Fin.Tuple.Sort

/-!
Permuting the normalized list by a ranking preserves the actual convex
hull and its integral. Thus only successively attached labels with fixed
root zero need to occur in the discrete test.
-/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion
variable {n : ℕ}
abbrev Labels (n : ℕ) := Fin (n+1)
abbrev Tree (n : ℕ) := Labels n → Labels n

def forward (p : Tree n) := p 0 = 0 ∧ ∀ j, j ≠ 0 → p j < j

theorem forwardRooted {p : Tree n} (h : forward p) : rooted 0 p :=
  ⟨Fin.val,fun i hi => h.2 i hi⟩

theorem rearrange {r : Labels n} {p : Tree n} (t : rooted r p) :
    ∃ (e : Equiv.Perm (Labels n)) (q : Tree n), e 0=r ∧ forward q ∧
      ∀ i, i ≠ 0 → e (q i) = p (e i) := by
  obtain ⟨d,down⟩ := t
  let e := Tuple.sort d
  have sorted : Monotone (d ∘ e) := Tuple.monotone_sort d
  have rankLower (i : Labels n) (ne : e i ≠ r) : e.symm (p (e i)) < i := by
    by_contra! h
    have le := sorted h
    rw [Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply] at le
    exact (down _ ne).not_ge le
  have root : e 0 = r := by
    by_contra ne
    exact (rankLower _ ne).not_ge (Fin.zero_le _)
  let q := fun i => if i=0 then (0:Labels n) else e.symm (p (e i))
  refine ⟨e,q,root,⟨if_pos rfl,fun i hi => ?_⟩,fun i hi => ?_⟩
  · unfold q
    rw [if_neg hi]
    exact rankLower i (by rw [← root];exact e.injective.ne hi)
  unfold q
  rw [if_neg hi,Equiv.apply_symm_apply]

theorem reindexMetric {r : Labels n} {p : Tree n} {v : Labels n → E}
    (t : rooted r p) (bx : box v r) (pass : ¬excludes v r p) :
    ∃ (q : Tree n) (y : Labels n → E), forward q ∧ box y 0 ∧ ¬excludes y 0 q := by
  obtain ⟨e,q,root,ok,comm⟩ := rearrange t
  have same : range (v ∘ e) = range v := by rw [range_comp,e.surjective.range_eq,image_univ]
  have eq : hull (v ∘ e) = hull v := congrArg (convexHull ℝ) same
  obtain ⟨z,pos,valid⟩ := failMetric pass
  refine ⟨q,v ∘ e,ok,⟨by rw [Function.comp_apply,root,bx.1],by rw [same];exact bx.2.1,
    fun i k => bx.2.2 _ k⟩,allowedMetric pos (fun i hi => ?_)⟩
  unfold testRow spoke
  simp only [Function.comp_apply,eq,comm i hi]
  apply valid
  rw [← root]
  exact e.injective.ne hi

theorem forwardCount (n : ℕ) :
    n+1 < minimum ↔ ∀ p : Tree n, forward p → ∀ v, box v 0 → excludes v 0 p := by
  rw [through]
  refine ⟨fun h p f => h _ _ (forwardRooted f),fun h r p t v b => ?_⟩
  by_contra pass
  obtain ⟨q,y,ok,by',no⟩ := reindexMetric t b pass
  exact no (h q ok y by')

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.rearrange
#print axioms V13.Orbit.Motion.reindexMetric
#print axioms V13.Orbit.Motion.forwardCount
