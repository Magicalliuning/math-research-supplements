import Missing

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

variable {ι κ : Type} {v : ι → V} {r : Rim v κ}
  {o : κ} {w : ℕ → P} {m k : ℕ} {f : Fan}

/-- In the outline the two neighbours of the tip are precisely
the two far contacts, including when a tangent runs along a base side. -/
theorem directions (r : Rim v κ) (o : κ) :
    0 < Shadow.turn (pt r o) (pt r (r.next o)) (pt r (r.prev o)) ∧
    ∀ j, 0 ≤ Shadow.turn (pt r o) (v j).p (pt r (r.prev o)) ∧
        0 ≤ Shadow.turn (pt r o) (pt r (r.next o)) (v j).p := by
  constructor
  · rw [rotate];exact r.ccw o
  intro j
  rw [rotate]
  exact ⟨r.left o j,r.right o j⟩

theorem endRay {p q u v : P} {t : ℝ}
    (f : 0<Shadow.turn u v p) (g : Shadow.turn u v q=0)
    (h : 0≤Shadow.turn u v (mixP p q t)) : t≤1 := by
  have eq : Shadow.turn u v (mixP p q t) =
      (1-t)*Shadow.turn u v p+t*Shadow.turn u v q := by
    simp only [mixP,Shadow.turn];ring
  rw [eq,g,mul_zero,add_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h f)

theorem farContacts [Fintype κ] {c : P} (s : Sides r c) (o : κ) (j : ι) (t : ℝ) :
    ((v j).p=mixP (pt r o) (pt r (r.next o)) t → t≤1) ∧
    ((v j).p=mixP (pt r o) (pt r (r.prev o)) t → t≤1) := by
  constructor
  · intro e
    have p := r.ccw (r.next o)
    rw [s.inverse o] at p
    apply endRay (u:=pt r (r.next o)) (v:=pt r (r.next (r.next o)))
      (p:=pt r o) (q:=pt r (r.next o))
    · rw [rotate];exact p
    · simp [Shadow.turn]
    rw [← e];exact r.right _ _
  · intro e
    have p := r.ccw (r.prev o)
    have g : Function.RightInverse r.prev r.next :=
      s.inverse.rightInverse_of_surjective (Finite.surjective_of_injective s.inverse.injective)
    rw [g o] at p
    apply endRay (u:=pt r (r.prev (r.prev o))) (v:=pt r (r.prev o))
      (p:=pt r o) (q:=pt r (r.prev o))
    · exact p
    · simp [Shadow.turn,mul_comm]
    rw [← e];exact r.left _ _

variable [Fintype κ]

/-- Terminal input in the physical frame. Only vertices, incidences
and determinant tests occur. The tip is a true corner in this branch.
The base listing starts at its successor and passes through its predecessor. -/
structure Exterior (r : Rim v κ) (o : κ) (f : Fan) (w : ℕ → P) (m k : ℕ) : Prop where
  tip : v (r.i o)=f.tip
  start : w 0=pt r (r.next o)
  split : w m=pt r (r.prev o)
  vertices : ∀ i, i≤m+k → ∃ j, (v j).p=w i
  polygon : Polygon w (m+k)
  triple : ∀ i j, 0 < i → i<j → j<m+k → 0 < Shadow.turn (w 0) (w i) (w j)
  rear : 0<m
  front : 0<k
  base : Base w (m+k) f
  size : Fintype.card κ=m+2
  list : ∀ i, i≤m+2 → pointAt r (r.next o) i=rimList w f.tip.p m i

theorem Exterior.raw (s : Exterior r o f w m k) : Raw r (r.next o) f w m k := by
  refine ⟨⟨s.polygon,rfl,rfl,?_,s.rear,s.front,?_,?_,s.triple⟩,s.base,
    ⟨_,s.tip⟩,s.vertices,s.size,s.list⟩
  · rw [← s.tip,s.start,s.split];exact (directions r o).1
  · intro i hi
    obtain ⟨j,hj⟩ := s.vertices i hi
    rw [← s.tip,s.split,← hj];exact ((directions r o).2 j).1
  · intro i hi
    obtain ⟨j,hj⟩ := s.vertices i hi
    rw [← s.tip,s.start,← hj];exact ((directions r o).2 j).2

theorem exterior [Nonempty κ] [Fintype ι] {V : Lens.Potentials} (pass : Lens.test V = true)
    (s : Exterior r o f w m k) (inj : Function.Injective (pt r))
    {adj : ι → ι → Prop} (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict (measured w (m+k) f.tip) v adj i →
      Strict (measured w (m+k) f.tip) v adj j → i=j) :
    15 ≤ Fintype.card κ ∧ 15 ≤ Fintype.card ι :=
  ⟨fromVolume pass s.raw inj proper levels one,fromVertices pass s.raw inj proper levels one⟩

end
end Chord
