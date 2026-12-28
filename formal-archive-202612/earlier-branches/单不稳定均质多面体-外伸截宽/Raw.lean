import Measured

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

def rimList (w : ℕ → P) (p : P) (m i : ℕ) :=
  if i≤m then w i else if i=m+1 then p else w 0

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V}
  {r : Rim v κ} {t : κ} {w : ℕ → P} {m k : ℕ} {f : Fan} {p A B : P}

/-- Raw physical coordinates. The actual base vertex list starts
at the first far contact. The old rim labels can have any names. -/
structure Raw (r : Rim v κ) (t : κ) (f : Fan) (w : ℕ → P) (m k : ℕ) : Prop where
  geometry : Tangents w f.tip.p (w 0) (w m) m k
  base : Base w (m+k) f
  tip : ∃ i, v i=f.tip
  vertices : ∀ i, i≤m+k → ∃ j, (v j).p=w i
  size : Fintype.card κ=m+2
  list : ∀ i, i≤m+2 → pointAt r t i=rimList w f.tip.p m i

omit [Fintype κ] [Nonempty κ] in
theorem liftRim (g : Tangents w p A B m k) :
    lift p A B (hull (chartCoord p A B ∘ w) m)=rimList w p m := by
  funext i
  by_cases e : i≤m
  · simp [lift,hull,rimList,e,recover g.orient]
  by_cases h : i=m+1
  · simp [lift,hull,rimList,h,embed,chart,O]
  simp [lift,hull,rimList,e,h,g.start,embed,chart,a]

omit [Nonempty κ] in
theorem Raw.picture (s : Raw r t f w m k) :
    Picture r t f (w 0) (w m) (chartCoord f.tip.p (w 0) (w m) ∘ w) m k := by
  have g := s.geometry
  refine ⟨g.record,g.orient,?_,s.tip,?_,s.size,?_⟩
  · rw [unroll g.orient];exact s.base
  · rw [unroll g.orient];exact s.vertices
  · rw [liftRim g];exact s.list

omit [Nonempty κ] in
theorem Raw.outer (s : Raw r t f w m k) (inj : Function.Injective (pt r)) :
    Polygon (rimList w f.tip.p m) (m+2) := by
  have d := s.picture.labels.sides inj
  have l : Lap r f.centroid.p t (m+2) := s.size ▸ d.lap t
  have e (i j : ℕ) (hi : i<m+2) (hj : j≤m+2) :
      D (rimList w f.tip.p m) i (rimList w f.tip.p m j)=
        Shadow.turn (pt r (r.next^[i] t)) (pt r (r.next (r.next^[i] t))) (pt r (r.next^[j] t)) := by
    rw [D,← s.list _ hj,← s.list _ hi.le,← s.list _ hi,← rotate]
    simp only [pointAt,Function.iterate_succ_apply']
  refine ⟨by simp [rimList],?_,?_⟩
  · intro i hi j hj;rw [e _ _ hi hj];exact r.right _ _
  · intro i hi j hj ne
    rw [e _ _ hi hj.le,e _ _ hi hj,Function.iterate_succ_apply']
    exact d.pair _ _ (fun eq => ne (l.unique i j hi hj eq))

def pairMean (w : ℕ → P) (n : ℕ) : P :=
  ⟨(∫ x : ℝ, x*xwidth w n x)/inputArea w n,
    (∫ y : ℝ, y*width w n y)/inputArea w n⟩

omit [Fintype κ] [Nonempty κ] in
theorem pairEq {n : ℕ} (u : ℕ → P) (g : Polygon u n) (pos : 0<area u n a) :
    pairMean u n=⟨mean u n P.x,mean u n P.y⟩ :=
  congrArg₂ P.mk (g.centre pos).1 (g.centre pos).2

/-- Both projected area means are actual integrated widths in
the tangent chart. The solid mean is an iterated integral in the
original Euclidean coordinates. -/
theorem Raw.means (s : Raw r t f w m k) (inj : Function.Injective (pt r)) :
    let u := chartCoord f.tip.p (w 0) (w m) ∘ w
    let H := hull u m
    measured w (m+k) f.tip=f.centroid ∧
    f.base=embed f.tip.p (w 0) (w m) (pairMean u (m+k)) ∧
    (s.picture.labels.sides inj).outline.base=embed f.tip.p (w 0) (w m) (pairMean H (m+2)) := by
  intro u H
  have g := s.geometry
  have base : Polygon u (m+k) := g.polygon.chart g.orient
  have out : Polygon H (m+2) := by
    have d := (s.outer inj).chart g.orient
    have e : chartCoord f.tip.p (w 0) (w m) ∘ rimList w f.tip.p m=H := by
      funext i
      simp only [Function.comp_apply,rimList,H,hull,u]
      by_cases a' : i≤m
      · simp [a']
      by_cases b' : i=m+1
      · rw [if_neg a',if_pos b',if_neg a',if_pos b']
        simp [chartCoord,O,Shadow.turn]
      rw [if_neg a',if_neg b',if_neg a',if_neg b']
      exact g.record.first
    rw [e] at d;exact d
  obtain ⟨pos,eq⟩ := g.record.baseMean g.orient s.picture.base
  have val := outlineMean g.record g.orient (s.picture.labels.sides inj)
    s.size s.picture.list
  rw [pairEq u base pos,pairEq H out g.record.hpos]
  exact ⟨s.base.measured g.polygon,eq,val⟩

theorem fromVolume {V : Lens.Potentials} (pass : Lens.test V = true)
    (s : Raw r t f w m k) (inj : Function.Injective (pt r))
    {adj : ι → ι → Prop} (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict (measured w (m+k) f.tip) v adj i →
      Strict (measured w (m+k) f.tip) v adj j → i=j) :
    15 ≤ Fintype.card κ := by
  rw [s.base.measured s.geometry.polygon] at one
  exact corners pass s.picture inj proper levels one

theorem fromVertices [Fintype ι] {V : Lens.Potentials} (pass : Lens.test V = true)
    (s : Raw r t f w m k) (inj : Function.Injective (pt r))
    {adj : ι → ι → Prop} (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict (measured w (m+k) f.tip) v adj i →
      Strict (measured w (m+k) f.tip) v adj j → i=j) :
    15 ≤ Fintype.card ι :=
  (fromVolume pass s inj proper levels one).trans (Fintype.card_le_of_injective _ r.different)

end
end Chord
