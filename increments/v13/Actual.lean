import Exact

namespace V13.Tube.Actual
open V13.Tet
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def vertices : Fin 13 → P := ![
  ⟨0,0,0⟩,
  ⟨-37453,48775,0⟩,
  ⟨-67140,64241,6858⟩,
  ⟨-95881,66243,1416⟩,
  ⟨-120484,57718,29329⟩,
  ⟨-138191,41770,-32139⟩,
  ⟨-147465,22950,50000⟩,
  ⟨-147465,-22950,-50000⟩,
  ⟨-138191,-41770,32139⟩,
  ⟨-120484,-57718,-29329⟩,
  ⟨-95881,-66243,-1416⟩,
  ⟨-67140,-64241,-6858⟩,
  ⟨-37453,-48775,0⟩]

def exposing : Fin 13 → P := ![
  ⟨9755000000,0,0⟩,
  ⟨8878283904,8117767506,-5793083537⟩,
  ⟨1051140656,3616525416,-1241115620⟩,
  ⟨-759323272,3676842989,-735227351⟩,
  ⟨-1829620335,6193450736,4384979246⟩,
  ⟨-6483831421,8838791464,-9490602527⟩,
  ⟨-5734149532,1448273225,24153466619⟩,
  ⟨-5734149532,-1448273225,-24153466619⟩,
  ⟨-6483831421,-8838791464,9490602527⟩,
  ⟨-1829620335,-6193450736,-4384979246⟩,
  ⟨-759323272,-3676842989,735227351⟩,
  ⟨1051140656,-3616525416,1241115620⟩,
  ⟨8878283904,-8117767506,5793083537⟩]

def tris : Fin 18 → Face := ![
  ⟨vertices 1,vertices 2,vertices 4⟩,
  ⟨vertices 1,vertices 5,vertices 2⟩,
  ⟨vertices 1,vertices 4,vertices 6⟩,
  ⟨vertices 1,vertices 7,vertices 5⟩,
  ⟨vertices 2,vertices 3,vertices 4⟩,
  ⟨vertices 2,vertices 5,vertices 3⟩,
  ⟨vertices 3,vertices 5,vertices 4⟩,
  ⟨vertices 4,vertices 5,vertices 6⟩,
  ⟨vertices 5,vertices 7,vertices 6⟩,
  ⟨vertices 6,vertices 7,vertices 8⟩,
  ⟨vertices 6,vertices 8,vertices 12⟩,
  ⟨vertices 7,vertices 9,vertices 8⟩,
  ⟨vertices 7,vertices 12,vertices 9⟩,
  ⟨vertices 8,vertices 9,vertices 10⟩,
  ⟨vertices 8,vertices 10,vertices 11⟩,
  ⟨vertices 8,vertices 11,vertices 12⟩,
  ⟨vertices 9,vertices 11,vertices 10⟩,
  ⟨vertices 9,vertices 12,vertices 11⟩]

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
  · exact ⟨⟨1,rfl⟩,⟨2,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨5,rfl⟩,⟨2,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨4,rfl⟩,⟨6,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨7,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨5,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨5,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨4,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩⟩
  · exact ⟨⟨5,rfl⟩,⟨7,rfl⟩,⟨6,rfl⟩⟩
  · exact ⟨⟨6,rfl⟩,⟨7,rfl⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨6,rfl⟩,⟨8,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨7,rfl⟩,⟨9,rfl⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨7,rfl⟩,⟨12,rfl⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨9,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨10,rfl⟩,⟨11,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨11,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨9,rfl⟩,⟨11,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨9,rfl⟩,⟨12,rfl⟩,⟨11,rfl⟩⟩

theorem sideA : ∀ j, side vertices tris j ((tris j).b.cross (tris j).c) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨4,1,16214721421580,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,1677085644,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,228360217819759,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,576573702161200,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,48604935135715,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,111458467079500,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,104836636494800,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,111458467079500,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,79084779315133,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,48604935135715,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨17,1,1339155265,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨17,1,74365894470580,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,74365894470580,by decide,by decide,by decide +kernel⟩

theorem sideB : ∀ j, side vertices tris j ((tris j).c.cross (tris j).a) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨2,1,1339155265,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,74365894470580,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨1,1,79084779315133,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,16214721421580,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,228360217819759,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,111458467079500,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,576573702161200,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨9,1,111458467079500,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,228360217819759,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,1677085644,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,79084779315133,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,16214721421580,by decide,by decide,by decide +kernel⟩

theorem sideC : ∀ j, side vertices tris j ((tris j).a.cross (tris j).b) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨1,1,74365894470580,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,79084779315133,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,1339155265,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨5,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,1677085644,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,48604935135715,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,576573702161200,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,104836636494800,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,576573702161200,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,228360217819759,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨11,1,48604935135715,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,33185857068672,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,1677085644,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨17,1,16214721421580,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,1339155265,by decide,by decide,by decide +kernel⟩

theorem validFan : Checks vertices tris :=
  ⟨⟨0,rfl⟩,corners,positive,supporting,different,sideA,sideB,sideC⟩

def D : ℤ := 13053969672161688
def M : P := ⟨-1305397311189913492078,0,0⟩

theorem weight : mass4 tris = D := by
  unfold mass4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

theorem total : moment tris = M := by
  unfold moment
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

noncomputable def pts := labels vertices
theorem shape : Shape pts := realShape validFan exposing exposed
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



theorem volumeScale : 4 * mass (hull pts) = mass ref * (D:ℝ) := by
  rw [pts,(checked validFan).massFormula]
  simp only [Face.weight,← weight,mass4,Int.cast_mul,Int.cast_ofNat,Int.cast_sum]
  ring

end V13.Tube.Actual
