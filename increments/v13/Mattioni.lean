import Exact

/-!
Coordinates after translation by (242,454,-13), from Claudio Mattioni,
A homogeneous mono-unstable polyhedron with fourteen vertices,
V14_integer.json, https://doi.org/10.5281/zenodo.24286668 .
Data licensed CC BY 4.0, https://creativecommons.org/licenses/by/4.0/ .
The cone decomposition and Lean proof are computed separately.
-/
namespace V13.Tet.Example14

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def vertices : Fin 14 → P := ![
  ⟨238,1454,-14⟩,
  ⟨-235,1092,-16⟩,
  ⟨-391,798,-15⟩,
  ⟨-415,516,-17⟩,
  ⟨-335,272,-8⟩,
  ⟨-190,99,-24⟩,
  ⟨0,0,0⟩,
  ⟨423,-36,-25⟩,
  ⟨601,28,-1⟩,
  ⟨760,159,-19⟩,
  ⟨872,351,-8⟩,
  ⟨912,582,-10⟩,
  ⟨868,828,-11⟩,
  ⟨716,1090,-11⟩]

def exposing : Fin 14 → P := ![
  ⟨4343,33709,-958351⟩,
  ⟨-19287,17421,274431⟩,
  ⟨-5428,1540,90000⟩,
  ⟨-12972,-708,-234720⟩,
  ⟨-20139,-4421,425811⟩,
  ⟨-19066,-12090,-1617096⟩,
  ⟨-19183,-12145,2337130⟩,
  ⟨8483,-25149,-1441299⟩,
  ⟨15962,-17003,1013353⟩,
  ⟨29351,-1216,-1168673⟩,
  ⟨8793,-4167,47345⟩,
  ⟨8193,549,76367⟩,
  ⟨9013,3687,106448⟩,
  ⟨11937,19993,1049254⟩]

def tris : Fin 17 → Face := ![
  ⟨vertices 0,vertices 5,vertices 1⟩,
  ⟨vertices 0,vertices 7,vertices 5⟩,
  ⟨vertices 0,vertices 9,vertices 7⟩,
  ⟨vertices 0,vertices 13,vertices 9⟩,
  ⟨vertices 1,vertices 3,vertices 2⟩,
  ⟨vertices 1,vertices 2,vertices 4⟩,
  ⟨vertices 1,vertices 5,vertices 3⟩,
  ⟨vertices 2,vertices 3,vertices 4⟩,
  ⟨vertices 3,vertices 5,vertices 4⟩,
  ⟨vertices 7,vertices 9,vertices 8⟩,
  ⟨vertices 8,vertices 9,vertices 10⟩,
  ⟨vertices 8,vertices 10,vertices 11⟩,
  ⟨vertices 8,vertices 11,vertices 12⟩,
  ⟨vertices 8,vertices 12,vertices 13⟩,
  ⟨vertices 9,vertices 11,vertices 10⟩,
  ⟨vertices 9,vertices 12,vertices 11⟩,
  ⟨vertices 9,vertices 13,vertices 12⟩]

def parent : Fin 14 → Fin 14 := ![0,0,1,2,3,4,5,8,9,10,11,12,13,0]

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
  · exact ⟨⟨0,rfl⟩,⟨5,rfl⟩,⟨1,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨7,rfl⟩,⟨5,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨9,rfl⟩,⟨7,rfl⟩⟩
  · exact ⟨⟨0,rfl⟩,⟨13,rfl⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨3,rfl⟩,⟨2,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨2,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨1,rfl⟩,⟨5,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨3,rfl⟩,⟨5,rfl⟩,⟨4,rfl⟩⟩
  · exact ⟨⟨7,rfl⟩,⟨9,rfl⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨9,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨10,rfl⟩,⟨11,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨11,rfl⟩,⟨12,rfl⟩⟩
  · exact ⟨⟨8,rfl⟩,⟨12,rfl⟩,⟨13,rfl⟩⟩
  · exact ⟨⟨9,rfl⟩,⟨11,rfl⟩,⟨10,rfl⟩⟩
  · exact ⟨⟨9,rfl⟩,⟨12,rfl⟩,⟨11,rfl⟩⟩
  · exact ⟨⟨9,rfl⟩,⟨13,rfl⟩,⟨12,rfl⟩⟩

theorem sideA : ∀ j, side vertices tris j ((tris j).b.cross (tris j).c) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨6,1,1581645,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨9,1,11399122,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,169312,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,2493480,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨8,1,903114,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨10,1,1011250,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,1459319,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,2832272,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,1459319,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,2832272,by decide,by decide,by decide +kernel⟩

theorem sideB : ∀ j, side vertices tris j ((tris j).c.cross (tris j).a) := by
  intro j
  fin_cases j
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨0,1,594841,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨1,1,4053245,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,119993,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨4,1,77310,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨5,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,1,903114,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨11,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,27953,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨13,1,67086,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨10,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨14,1,273852,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,336896,by decide,by decide,by decide +kernel⟩

theorem sideC : ∀ j, side vertices tris j ((tris j).a.cross (tris j).b) := by
  intro j
  fin_cases j
  · exact Or.inr ⟨1,1,594841,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,4053245,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,119993,by decide,by decide,by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inr ⟨6,1,77310,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,1581645,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨4,1,484008,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨6,1,2493480,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,1,11399122,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨9,1,1011250,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨10,1,705547,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨11,1,27953,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨12,1,67086,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨15,1,273852,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨16,1,336896,by decide,by decide,by decide +kernel⟩
  · exact Or.inr ⟨3,1,169312,by decide,by decide,by decide +kernel⟩

theorem validFan : Checks vertices tris :=
  ⟨⟨6,rfl⟩,corners,positive,supporting,different,sideA,sideB,sideC⟩

def D : ℤ := 361755324
def M : P := ⟨86596222643,164588266532,-4678775626⟩

theorem weight : mass4 tris = D := by
  unfold mass4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

theorem total : moment tris = M := by
  unfold moment
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

theorem arrows : ∀ i, i ≠ 0 → parent i ≠ i ∧ 0 ≤ score vertices D M i (parent i) := by
  decide +kernel

theorem upper : attainable 14 :=
  witness validFan exposed weight total (by decide) 0 parent arrows

end V13.Tet.Example14
