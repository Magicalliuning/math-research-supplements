import Checks

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

open Border

variable (T : E ≃ᵃⁱ[ℝ] E) {w : ℕ → P} {n : ℕ} {f : Fan} {t : V}

theorem frameFormula (b : Base w n f) (r : Polygon w n) (F : Form) (d : ℝ) :
    let K := T '' pyramid w n f.tip
    0 < volume.real K ∧ volume.real K = vol w n f.tip ∧
    centre3 K = T (vec (measured w n f.tip)) ∧
    (∫ x in K, affine3 F d x) = vol w n f.tip * affine3 F d (T (vec f.centroid)) := by
  have p := positiveMass b r
  have c := pyramidCompact w n f.tip
  have pm : 0<volume.real (T '' pyramid w n f.tip) := by rw [rigidMass];exact p
  dsimp only
  rw [worldMoment _ (c.image T.continuous) pm,rigidCentre T _ c p,rigidMass,
    euclideanMass _ _ _ f.high,b.measured r,centreFan b r]
  exact ⟨(b.solid r F d).1,rfl,rfl,rfl⟩

theorem finiteVertices : (vertices3 w n t).Finite := (Set.finite_range _).insert _

theorem monoTests (b : Base w n f) (r : Polygon w n)
    (one : mono (T '' pyramid w n f.tip)) : single (pyramid w n f.tip) :=
  monoPull T finiteVertices (positiveMass b r) one

variable {ι κ : Type} [Fintype κ] [Nonempty κ] [Fintype ι] {v : ι → V}
  {r : Rim v κ} {o : κ} {m k : ℕ} {U : Lens.Potentials}

/-- Overhang, with the physical strict boundary definition. -/
theorem exteriorBound (pass : Lens.test U = true)
    (s : Exterior r o f w m k) (inj : Function.Injective (pt r))
    (l : enumerates v w (m+k) f.tip)
    (one : mono (T '' pyramid w (m+k) f.tip)) :
    15 ≤ Fintype.card κ ∧ 15 ≤ Fintype.card ι := by
  have p := monoTests T s.base s.polygon one
  exact ⟨(outward pass s inj l p).2,outwardVertices pass s inj l p⟩

/-- Apex projecting into the closed base, including its boundary.
The rim labels here are base lifts. -/
theorem closedBound (pass : Lens.test U = true)
    (star : Star r f o) (inj : Function.Injective (pt r))
    (base : ∀ j, (v (r.i j)).z=0)
    (l : enumerates v (pointAt r o) (Fintype.card κ) f.tip)
    (one : mono (T '' pyramid (pointAt r o) (Fintype.card κ) f.tip)) :
    16 ≤ Fintype.card ι := by
  obtain ⟨b,p⟩ := rimPolygon star inj
  exact (inward pass star inj base l (monoTests T b p one)).2

end
end Ambient
