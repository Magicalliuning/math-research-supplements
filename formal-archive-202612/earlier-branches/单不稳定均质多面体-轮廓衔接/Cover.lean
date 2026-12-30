import Star

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} {v : ι → V} {r : Rim v κ} {c : P} {t : κ} {n : ℕ} {f : Fan}

def Region (r : Rim v κ) (x : P) :=
  ∀ a, 0 ≤ Shadow.turn x (pt r a) (pt r (r.next a))
def pointAt (r : Rim v κ) (t : κ) (i : ℕ) := pt r (r.next^[i] t)

theorem Lap.region (l : Lap r c t n) (x : P) :
    Region r x ↔ InHull (q r c t) n (align c (pt r t) x) := by
  have d := radius l.toSides t
  constructor
  · intro g i _
    rw [D,q,q,Function.iterate_succ_apply',alignDet d]
    exact div_nonneg (g _) d.le
  intro h a
  obtain ⟨i,hi,e⟩ := l.reach a
  have g := h i hi
  rw [D,q,q,Function.iterate_succ_apply',alignDet d,e] at g
  simpa using (le_div_iff₀ d).mp g

/-- The exact closed coverage statement in the original coordinates.
The centre may be any point of the polygon, even a vertex. -/
theorem Lap.cover (l : Lap r c t n) {y : P} (hy : Region r y) (x : P) :
    Region r x ↔ ∃ i, i<n ∧ 0 < Shadow.turn y (pointAt r t i) (pointAt r t (i+1)) ∧
      Triangle y (pointAt r t i) (pointAt r t (i+1)) x := by
  have d := radius l.toSides t
  rw [l.region]
  have b := (l.region _).mp hy
  constructor
  · intro h
    obtain ⟨i,hi,pos,m⟩ := l.loop.cover b h
    unfold D q at pos
    unfold Triangle q at m
    simp only [alignDet d,lt_div_iff₀ d,le_div_iff₀ d,zero_mul] at pos m
    exact ⟨i,hi,pos,m⟩
  rintro ⟨i,hi,pos,m⟩
  apply l.loop.within b hi
  · unfold D q
    simp only [alignDet d,lt_div_iff₀ d,zero_mul];exact pos
  · unfold Triangle q
    simp only [alignDet d,le_div_iff₀ d,zero_mul];exact m

theorem Lap.disjoint (l : Lap r c t n) {y x : P} {i j : ℕ} (hi : i<n) (hj : j<n)
    (b : OpenTri y (pointAt r t i) (pointAt r t (i+1)) x)
    (e : OpenTri y (pointAt r t j) (pointAt r t (j+1)) x) : i=j := by
  have d := radius l.toSides t
  apply l.loop.disjoint (c:=align c (pt r t) y) (x:=align c (pt r t) x) hi hj
  · unfold OpenTri q
    simp only [alignDet d,lt_div_iff₀ d,zero_mul];exact b
  · unfold OpenTri q
    simp only [alignDet d,lt_div_iff₀ d,zero_mul];exact e

variable [Fintype κ]

theorem Star.cover (h : Star r f t) (inj : Function.Injective (pt r)) (x : P) :
    Region r x ↔ ∃ i, Triangle (f.a i) (f.b i) (f.d i) x := by
  have l := (h.labels.sides inj).lap t
  have y : Region r (pt r t) := by
    intro a
    rw [← rotate]; exact r.right _ _
  rw [l.cover y]
  constructor
  · rintro ⟨i,hi,pos,e⟩
    have a : i≠0 := by
      intro b
      rw [b] at pos
      simp [pointAt,Shadow.turn] at pos
    have b : i+1≠Fintype.card κ := by
      intro g
      simp [pointAt,g,l.back,Shadow.turn] at pos
    have sz := h.size
    let j : Fin f.n := ⟨i-1,by omega⟩
    refine ⟨j,?_⟩
    rw [h.first,h.second,h.third,show j.val+1=i by unfold j;dsimp;omega,
      show j.val+2=i+1 by unfold j;dsimp;omega]
    exact e
  rintro ⟨i,e⟩
  have a := f.oriented i
  rw [h.first,h.second,h.third] at a e
  exact ⟨i.val+1,by rw [h.size];omega,a,e⟩

theorem Star.disjoint (h : Star r f t) (inj : Function.Injective (pt r)) {x : P}
    {i j : Fin f.n} (a : OpenTri (f.a i) (f.b i) (f.d i) x)
    (b : OpenTri (f.a j) (f.b j) (f.d j) x) : i=j := by
  have l := (h.labels.sides inj).lap t
  rw [h.first,h.second,h.third] at a b
  have e := l.disjoint (i:=i.val+1) (j:=j.val+1) (by rw [h.size];omega)
    (by rw [h.size];omega) a b
  exact Fin.ext (by omega)

end
end Border
