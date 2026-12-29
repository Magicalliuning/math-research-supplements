import Exact

namespace V13.Parity.CloudB
open V13.Tet
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def vertices : Fin 13 → P := ![
  ⟨-1,-2,-3⟩,
  ⟨-1,-14,3⟩,
  ⟨-7,-2,3⟩,
  ⟨-7,-14,-3⟩,
  ⟨0,0,0⟩,
  ⟨-3,-18,1⟩,
  ⟨-5,-4,5⟩,
  ⟨1,-10,-2⟩,
  ⟨-5,-10,-5⟩,
  ⟨-9,-6,-1⟩,
  ⟨-2,-10,-5⟩,
  ⟨-5,2,2⟩,
  ⟨-5,-10,5⟩]

def exposing : Fin 13 → P := ![
  ⟨0,87,-168⟩,
  ⟨156,-15,138⟩,
  ⟨-78,12,48⟩,
  ⟨-120,-78,-24⟩,
  ⟨162,48,96⟩,
  ⟨12,-99,-12⟩,
  ⟨70,31,144⟩,
  ⟨160,-26,-36⟩,
  ⟨-48,24,-108⟩,
  ⟨-192,42,-72⟩,
  ⟨56,-46,-120⟩,
  ⟨-34,80,-18⟩,
  ⟨-144,-60,132⟩]

def tris : Fin 17 → Face := ![
  ⟨vertices 0,vertices 7,vertices 10⟩,
  ⟨vertices 0,vertices 8,vertices 9⟩,
  ⟨vertices 0,vertices 10,vertices 8⟩,
  ⟨vertices 0,vertices 9,vertices 11⟩,
  ⟨vertices 1,vertices 5,vertices 7⟩,
  ⟨vertices 1,vertices 12,vertices 5⟩,
  ⟨vertices 1,vertices 6,vertices 12⟩,
  ⟨vertices 2,vertices 6,vertices 11⟩,
  ⟨vertices 2,vertices 12,vertices 6⟩,
  ⟨vertices 2,vertices 11,vertices 9⟩,
  ⟨vertices 2,vertices 9,vertices 12⟩,
  ⟨vertices 3,vertices 10,vertices 5⟩,
  ⟨vertices 3,vertices 5,vertices 12⟩,
  ⟨vertices 3,vertices 9,vertices 8⟩,
  ⟨vertices 3,vertices 8,vertices 10⟩,
  ⟨vertices 3,vertices 12,vertices 9⟩,
  ⟨vertices 5,vertices 10,vertices 7⟩]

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
  · exact ⟨⟨0,rfl⟩,⟨7,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨8,rfl⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨10,rfl⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨9,rfl⟩,⟨11,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨5,rfl⟩,⟨7,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨12,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨6,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨6,rfl⟩,⟨11,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨12,rfl⟩,⟨6,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨11,rfl⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨9,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨10,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨5,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨9,rfl⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨8,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨12,rfl⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨5,rfl⟩,⟨10,rfl⟩,⟨7,rfl⟩⟩

theorem sideA : ∀ j, side vertices tris j ((tris j).b.cross (tris j).c) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨16,1,192,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,144,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,120,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,84,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,144,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨6,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,120,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,96,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,84,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,144,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,144,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,96,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,192,by decide,by decide,by decide +kernel⟩

theorem sideB : ∀ j, side vertices tris j ((tris j).c.cross (tris j).a) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨2,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,48,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨4,1,168,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,60,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,36,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,120,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,24,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,384,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,48,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,24,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,240,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,84,by decide,by decide,by decide +kernel⟩

theorem sideC : ∀ j, side vertices tris j ((tris j).a.cross (tris j).b) := by
  intro j
  fin_cases j
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨2,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,48,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,168,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨8,1,36,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,24,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,60,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,120,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,24,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,384,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,240,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,72,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,48,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,84,by decide,by decide,by decide +kernel⟩

theorem validFan : Checks vertices tris :=
  ⟨⟨4,rfl⟩,corners,positive,supporting,different,sideA,sideB,sideC⟩

def D : ℤ := 15000
def M : P := ⟨-55326,-117096,-120⟩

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

end V13.Parity.CloudB
