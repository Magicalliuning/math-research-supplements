import Mirrors

namespace V13.Relax.Counter
open V13.Tet
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def vertices : Fin 8 → P := ![
  ⟨0,0,0⟩,
  ⟨-136,188,0⟩,
  ⟨-314,248,-14⟩,
  ⟨-460,204,-12⟩,
  ⟨-536,106,-11⟩,
  ⟨-540,6,0⟩,
  ⟨-496,-62,-1⟩,
  ⟨-434,-86,5⟩]

def exposing : Fin 8 → P := ![
  ⟨6000,-9300,-133216⟩,
  ⟨-18,11852,206468⟩,
  ⟨3228,260,-119320⟩,
  ⟨-3810,8086,78268⟩,
  ⟨54,-8612,-193880⟩,
  ⟨-5352,6894,127588⟩,
  ⟨-96,-8640,-103068⟩,
  ⟨-6,-540,137160⟩]

def tris : Fin 7 → Face := ![
  ⟨vertices 1,vertices 2,vertices 3⟩,
  ⟨vertices 1,vertices 3,vertices 5⟩,
  ⟨vertices 1,vertices 5,vertices 7⟩,
  ⟨vertices 2,vertices 4,vertices 3⟩,
  ⟨vertices 3,vertices 4,vertices 5⟩,
  ⟨vertices 4,vertices 6,vertices 5⟩,
  ⟨vertices 5,vertices 6,vertices 7⟩]

def parent : Fin 8 → Fin 8 := ![0,0,1,2,3,4,5,6]

theorem positive : ∀ j, 0 < (tris j).detZ := by decide +kernel

theorem supporting : ∀ j i, (tris j).normal.dot (vertices i) ≤ (tris j).detZ := by
  decide +kernel

theorem different : ∀ i j, i ≠ j → distinct (tris i) (tris j) := by
  unfold distinct
  decide +kernel

theorem exposed : ∀ i j, j ≠ i → (exposing i).dot (vertices j) < (exposing i).dot (vertices i) := by
  decide +kernel

theorem corners : ∀ j, (tris j).a ∈ Set.range vertices ∧ (tris j).b ∈ Set.range vertices ∧
    (tris j).c ∈ Set.range vertices := by
  intro j
  fin_cases j
  · exact ⟨⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨5,rfl⟩,⟨7,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨4,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨4,rfl⟩,⟨6,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨5,rfl⟩,⟨6,rfl⟩,⟨7,rfl⟩⟩

theorem sideA : ∀ j, side vertices tris j ((tris j).b.cross (tris j).c) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨3,1,180912,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,243688,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,233860,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,120596,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,106816,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,69088,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)

theorem sideB : ∀ j, side vertices tris j ((tris j).c.cross (tris j).a) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨1,1,236416,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,350360,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨0,1,180912,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,243688,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,106816,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,233860,by decide,by decide,by decide +kernel⟩

theorem sideC : ∀ j, side vertices tris j ((tris j).a.cross (tris j).b) := by
  intro j
  fin_cases j
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨0,1,236416,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,350360,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨3,1,120596,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨5,1,69088,by decide,by decide,by decide +kernel⟩

theorem validFan : Checks vertices tris :=
  ⟨⟨0,rfl⟩,corners,positive,supporting,different,sideA,sideB,sideC⟩

def D : ℤ := 14611248
def M : P := ⟨-4543463000,1138762984,-49765936⟩

theorem weight : mass4 tris = D := by
  unfold mass4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

theorem total : moment tris = M := by
  unfold moment
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

def refPoint : P := ⟨-400,0,0⟩
noncomputable def pts := labels vertices

theorem inHull : ∀ i, mirror refPoint.vec (pts i) ∈ hull pts := by
  intro i
  fin_cases i
  · exact mirrored (v := vertices) refPoint 0 1 5 6 7 63 14394 1240 248 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 1 4 5 6 7 59 2294 41111 8352 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 2 0 2 6 7 204 49 400 12400 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 3 0 1 5 7 2885 49 1262 16784 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 4 0 1 6 7 17547 35711 5759 166616 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 5 0 5 6 7 19508 33523 4000 800 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 6 1 2 6 7 3672 3956 1677 12892 (by decide +kernel)
  · exact mirrored (v := vertices) refPoint 7 0 3 5 7 988 2000 800 2653 (by decide +kernel)

theorem shape : Shape pts := realShape validFan exposing exposed

theorem inside : refPoint.vec ∈ interior (hull pts) :=
  insideMirror shape inHull

theorem allDirections : limits pts refPoint.vec := mirrorLimits inHull

theorem strictAt {D : ℤ} {M : P} (g : E) (d : 0 < D)
    (eq : M.vec = (D:ℝ) • g) (insideG : g ∈ interior (hull pts)) (i : Fin 8)
    (scores : ∀ j, j ≠ i → score vertices D M i j < 0) :
    unstable (hull pts) g (pts i) := by
  apply (boundaryIff (Set.finite_range pts) insideG).mpr
  refine ⟨Set.mem_range_self i,?_⟩
  rintro _ ⟨j,rfl⟩ ne
  have q := scores j (fun e => ne (congrArg pts e))
  have neg : (score vertices D M i j : ℝ) < 0 := by exact_mod_cast q
  rw [scoreSound g eq] at neg
  exact neg_of_mul_neg_right neg (show 0 ≤ (D:ℝ) by exact_mod_cast d.le)

theorem referenceMaximum : ∃! x, unstable (hull pts) refPoint.vec x := by
  have eq : refPoint.vec = ((1:ℤ):ℝ) • refPoint.vec := by simp
  refine ⟨pts 0,strictAt refPoint.vec (by decide) eq inside 0 (by decide +kernel),?_⟩
  intro x hx
  have t := (boundaryIff (Set.finite_range pts) inside).mp hx
  obtain ⟨i,rfl⟩ := t.1
  by_cases e : i = 0
  · exact congrArg pts e
  have steps : ∀ j, j ≠ 0 → parent j ≠ j ∧ 0 < score vertices 1 refPoint j (parent j) := by
    decide +kernel
  obtain ⟨ne,pos⟩ := steps i e
  have pp : (0:ℝ) < score vertices 1 refPoint i (parent i) := by exact_mod_cast pos
  rw [scoreSound refPoint.vec eq,Int.cast_one,one_mul] at pp
  exact ((t.2 _ (Set.mem_range_self (parent i)) (shape.inj.ne ne)).not_ge pp.le).elim

theorem centroidEq : M.vec = (D:ℝ) • centroid (hull pts) := by
  let g := (D:ℝ)⁻¹ • M.vec
  have d : 0 < D := by decide
  have pos : (0:ℝ) < D := by exact_mod_cast d
  have eq : M.vec = (D:ℝ) • g := by unfold g; rw [smul_inv_smul₀ pos.ne']
  have cen : centroid (hull pts) = g := by
    apply (checked validFan).center
    have dm : (4:ℝ) * ∑ j, (tris j).tri.weight = D := by
      simp only [Face.weight,← weight,mass4,Int.cast_mul,Int.cast_ofNat,Int.cast_sum]
    rw [dm,← momentVec,total,eq]
  rwa [cen]

theorem notActual : ¬∃! x, unstable (hull pts) (centroid (hull pts)) x := by
  rintro ⟨_,_,unique⟩
  have root := strictAt _ (by decide) centroidEq shape.body.inside 0 (by decide +kernel)
  have other := strictAt _ (by decide) centroidEq shape.body.inside 2 (by decide +kernel)
  exact (by decide : (0:Fin 8) ≠ 2) (shape.inj ((unique _ root).trans (unique _ other).symm))

theorem sharp : IsLeast {n | relaxed n} 8 :=
  ⟨⟨pts,refPoint.vec,shape,inside,allDirections,referenceMaximum⟩,fun _ h => lowerRelaxed h⟩

theorem gap : ∃ (v : Fin 8 → E) (g : E), Shape v ∧ g ∈ interior (hull v) ∧
    limits v g ∧ (∃! x, unstable (hull v) g x) ∧
    ¬∃! x, unstable (hull v) (centroid (hull v)) x :=
  ⟨pts,refPoint.vec,shape,inside,allDirections,referenceMaximum,notActual⟩

end V13.Relax.Counter
