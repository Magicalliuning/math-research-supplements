import ContactTest

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

open Border

variable {ι κ : Type} {v : ι → V} {r : Rim v κ}
  {o : κ} {f : Fan} {w : ℕ → P} {n m k : ℕ} {t : V}

def enumerates (v : ι → V) (w : ℕ → P) (n : ℕ) (t : V) : Prop :=
  Function.Injective v ∧ Set.range (vec ∘ v)=vertices3 w n t

theorem twoLevels (l : enumerates v w n t) (i : ι) : (v i).z=0 ∨ v i=t := by
  have h : vec (v i) ∈ vertices3 w n t := l.2 ▸
    (show vec (v i) ∈ Set.range (vec ∘ v) from ⟨i,rfl⟩)
  rcases h with e|⟨j,e⟩
  · exact Or.inr (vecInj e)
  exact Or.inl (congrArg V.z (vecInj e.symm))

theorem allTests (l : enumerates v w n t) (one : single (pyramid w n t)) :
    ∀ i j, Strict (unpack (centre3 (pyramid w n t))) v (pairs v) i →
      Strict (unpack (centre3 (pyramid w n t))) v (pairs v) j → i=j := by
  have e : spanned v = pyramid w n t := congrArg (convexHull ℝ) l.2
  rw [← e] at one ⊢
  exact (singleIff v l.1).mp one

variable [Fintype κ] [Nonempty κ]

omit [Nonempty κ] in
theorem rimPolygon (star : Star r f o) (inj : Function.Injective (pt r)) :
    Base (pointAt r o) (Fintype.card κ) f ∧ Polygon (pointAt r o) (Fintype.card κ) := by
  have L := (star.labels.sides inj).lap o
  refine ⟨⟨star.size,star.first,star.second,star.third⟩,by simp [pointAt,L.back],?_,?_⟩
  · intro i _ j _
    rw [D,← rotate,pointAt,pointAt,Function.iterate_succ_apply']
    exact r.right _ _
  intro i hi j hj ne
  rw [D,D,← rotate,← rotate (pointAt r o i) (pointAt r o (i+1)) (pointAt r o (j+1))]
  simp only [pointAt,Function.iterate_succ_apply']
  exact L.pair _ _ (fun e => ne (L.unique i j hi hj e))

theorem outward {U : Lens.Potentials} (pass : Lens.test U = true)
    (s : Exterior r o f w m k) (inj : Function.Injective (pt r))
    (l : enumerates v w (m+k) f.tip) (one : single (pyramid w (m+k) f.tip)) :
    0 < volume.real (pyramid w (m+k) f.tip) ∧ 15 ≤ Fintype.card κ := by
  have h := allTests l one
  rw [centreMeasured _ _ _ f.high] at h
  exact ⟨positiveMass s.base s.polygon,fromVolume pass s.raw inj
    (adj:=pairs v) (fun _ _ e => e) (twoLevels l) h⟩

theorem outwardVertices [Fintype ι] {U : Lens.Potentials} (pass : Lens.test U = true)
    (s : Exterior r o f w m k) (inj : Function.Injective (pt r))
    (l : enumerates v w (m+k) f.tip) (one : single (pyramid w (m+k) f.tip)) :
    15 ≤ Fintype.card ι :=
  (outward pass s inj l one).2.trans (Fintype.card_le_of_injective _ r.different)

theorem inward [Fintype ι] {U : Lens.Potentials} (pass : Lens.test U = true)
    (star : Star r f o) (inj : Function.Injective (pt r))
    (base : ∀ j, (v (r.i j)).z=0)
    (l : enumerates v (pointAt r o) (Fintype.card κ) f.tip)
    (one : single (pyramid (pointAt r o) (Fintype.card κ) f.tip)) :
    0 < volume.real (pyramid (pointAt r o) (Fintype.card κ) f.tip) ∧
    16 ≤ Fintype.card ι := by
  obtain ⟨b,p⟩ := rimPolygon star inj
  have h := allTests l one
  rw [centreFan b p,recoverV] at h
  exact ⟨positiveMass b p,closedBase pass star inj base
    (adj:=pairs v) (fun _ _ e => e) (twoLevels l) h⟩

end
end Ambient
