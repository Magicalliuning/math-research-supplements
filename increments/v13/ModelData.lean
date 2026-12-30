import ThreeLowest
namespace V13.NineModel
open V13.Tet
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def vertices : Fin 9 → P := ![
  ⟨115,6,-1⟩,
  ⟨66,49,-1⟩,
  ⟨39,55,-1⟩,
  ⟨17,49,-1⟩,
  ⟨2,35,-1⟩,
  ⟨-4,17,-1⟩,
  ⟨0,0,0⟩,
  ⟨0,0,-2⟩,
  ⟨54,-33,-1⟩]

def exposing : Fin 9 → P := ![
  ⟨164,-24,0⟩,
  ⟨98,152,0⟩,
  ⟨0,98,0⟩,
  ⟨-40,74,0⟩,
  ⟨-64,42,0⟩,
  ⟨-70,4,0⟩,
  ⟨-50,-58,12724⟩,
  ⟨-50,-58,-12724⟩,
  ⟨12,-230,0⟩]

def tris : Fin 6 → Face := ![
  ⟨vertices 0,vertices 7,vertices 1⟩,
  ⟨vertices 0,vertices 8,vertices 7⟩,
  ⟨vertices 1,vertices 7,vertices 2⟩,
  ⟨vertices 2,vertices 7,vertices 3⟩,
  ⟨vertices 3,vertices 7,vertices 4⟩,
  ⟨vertices 4,vertices 7,vertices 5⟩]

def parent : Fin 9 → Fin 9 := ![0,0,1,2,3,4,5,5,0]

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
  · exact ⟨⟨0,rfl⟩,⟨7,rfl⟩,⟨1,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨8,rfl⟩,⟨7,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨7,rfl⟩,⟨2,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨7,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨7,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨4,rfl⟩,⟨7,rfl⟩,⟨5,rfl⟩⟩

theorem sideA : ∀ j, side vertices tris j ((tris j).b.cross (tris j).c) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨2,1,867,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨3,1,294,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,218,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,186,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)

theorem sideB : ∀ j, side vertices tris j ((tris j).c.cross (tris j).a) := by
  intro j
  fin_cases j
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨0,1,4534,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

theorem sideC : ∀ j, side vertices tris j ((tris j).a.cross (tris j).b) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨1,1,4534,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨0,1,867,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,294,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,218,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,186,by decide,by decide,by decide +kernel⟩

theorem validFan : Checks vertices tris :=
  ⟨⟨6,rfl⟩,corners,positive,supporting,different,sideA,sideB,sideC⟩

def D : ℤ := 101792
def M : P := ⟨3777232,1016016,-101792⟩

theorem weight : mass4 tris = D := by
  unfold mass4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

theorem total : moment tris = M := by
  unfold moment
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel


def g : P := ⟨28,6,-1⟩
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


end V13.NineModel
