import DiscreteCount

/-! A small exact check of the discrete implementation at a one-unit change
in three integer weights, with an additional duplicate anchor test. -/
namespace V13.Orbit.Motion.Probe
open V13.Tet V13.Partition

def tet : Lattice (Fin 4) 2048 :=
  ![![2048,2048,2048],![4096,2048,2048],![2048,4096,2048],![2048,2048,4096]]

def star (q : Fin 2049) :=
  testI (residualI tet 0 (fun _ => 0) 1 {1,2,3} (fun _ => q))

def repeated : Fin 5 → P :=
  ![⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩]

set_option maxHeartbeats 950000
set_option maxRecDepth 5000

theorem anchorCheck : anchors tet 0 = true := by decide +kernel


open V13.Orbit.Extreme Set MeasureTheory

theorem refCenter : centroid ref = (1/4:ℝ) • (X+Y+Z) := by
  have p := refPos
  rw [centroid,refMoment,smul_smul,show (mass ref)⁻¹*(mass ref/4)=1/4 by field_simp]

theorem repeatedHull : hull (labels repeated) = ref := by
  have o : labels repeated 0 = 0 := P.vec_origin
  have a : labels repeated 1 = X := by simp [labels,repeated,P.vec,X]
  have b : labels repeated 2 = Y := by
    change P.vec ⟨0,1,0⟩ = _
    simp [P.vec,Y]
  have c : labels repeated 3 = Z := by
    change P.vec ⟨0,0,1⟩ = _
    simp [P.vec,Z]
  have o' : labels repeated 4 = 0 := P.vec_origin
  have e : range (labels repeated) = {0,X,Y,Z} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      fin_cases i
      · exact Or.inl o
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr c))
      exact Or.inl o'
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨0,o⟩,⟨1,a⟩,⟨2,b⟩,⟨3,c⟩⟩
  rw [hull,e];rfl

theorem repeatedCheck : weightI repeated 0 = 1 ∧ firstI repeated 0 = ⟨1,1,1⟩ := by
  have h : Body (hull (labels repeated)) := fullBody (by rw [repeatedHull];exact refFull)
  have o : labels repeated 0 = 0 := P.vec_origin
  have massEq := totalWeight h o
  rw [← weightICast,repeatedHull] at massEq
  have one : weightI repeated 0 = 1 := by
    have he : (weightI repeated 0:ℝ) = 1 :=
      mul_right_cancel₀ refPos.ne' (massEq.symm.trans (one_mul _).symm)
    exact_mod_cast he
  have eq := (integerCenter h o).2
  rw [one,repeatedHull,refCenter,smul_smul,show ((4*1:ℤ):ℝ)*(1/4:ℝ)=1 by norm_num,
    one_smul] at eq
  refine ⟨one,?_⟩
  cases hx : firstI repeated 0 with
  | mk x y z =>
    rw [hx] at eq
    have a := congrArg (fun v : E => v 0) eq
    have b := congrArg (fun v : E => v 1) eq
    have c := congrArg (fun v : E => v 2) eq
    simp [P.vec,pt,X,Y,Z] at a b c
    have dx : x=1 := by exact_mod_cast a
    have dy : y=1 := by exact_mod_cast b
    have dz : z=1 := by exact_mod_cast c
    rw [dx,dy,dz]

theorem tetBox : box (decode tet) 0 := (anchors_iff (by decide) _ _).mp anchorCheck

theorem basisLabels :
    decode tet 0 = 0 ∧ decode tet 1 = X ∧ decode tet 2 = Y ∧ decode tet 3 = Z := by
  refine ⟨tetBox.1,?_,?_,?_⟩
  · ext j
    fin_cases j
    · exact (gridOne (by decide) (tet 1 0)).mpr (by decide)
    · exact (gridZero (by decide) (tet 1 1)).mpr (by decide)
    · exact (gridZero (by decide) (tet 1 2)).mpr (by decide)
  · ext j
    fin_cases j
    · exact (gridZero (by decide) (tet 2 0)).mpr (by decide)
    · exact (gridOne (by decide) (tet 2 1)).mpr (by decide)
    · exact (gridZero (by decide) (tet 2 2)).mpr (by decide)
  · ext j
    fin_cases j
    · exact (gridZero (by decide) (tet 3 0)).mpr (by decide)
    · exact (gridZero (by decide) (tet 3 1)).mpr (by decide)
    · exact (gridOne (by decide) (tet 3 2)).mpr (by decide)

theorem tetHull : hull (decode tet) = ref := by
  obtain ⟨o,a,b,c⟩ := basisLabels
  have e : range (decode tet) = {0,X,Y,Z} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      fin_cases i
      · exact Or.inl o
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl b))
      exact Or.inr (Or.inr (Or.inr c))
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨0,o⟩,⟨1,a⟩,⟨2,b⟩,⟨3,c⟩⟩
  rw [hull,e];rfl

theorem starFormula (q : ℝ) (u : E) :
    (∑ i ∈ ({1,2,3} : Finset (Fin 4)), q * rowK (decode tet) (fun _ => 0) 1 i (projCoord u)) =
      q * ((5/2)*‖u‖^2+((u 0-u 1)^2+(u 1-u 2)^2+(u 2-u 0)^2)/4) := by
  obtain ⟨o,a,b,c⟩ := basisLabels
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [rowK_eval,loss,spoke,tetHull,refCenter,o,a,b,c]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ,
    EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,X,Y,Z,pt]
  ring

theorem starIff (q : Fin 2049) : star q = true ↔
    ∀ u : E, 2701*‖u‖^2 ≤ (q.val:ℝ) * ((5/2)*‖u‖^2+
      ((u 0-u 1)^2+(u 1-u 2)^2+(u 2-u 0)^2)/4) := by
  rw [star,integerEquivalent (by decide) tetBox,residual_iff,show target 1=2701 by
    norm_num [target,cost]]
  exact forall_congr' fun u => by rw [starFormula]

theorem threshold : star 1080 = false ∧ star 1081 = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    have b := (starIff _).mp h (pt 1 1 1)
    rw [show pt 1 1 1 0 = 1 by rfl,show pt 1 1 1 1 = 1 by rfl,show pt 1 1 1 2 = 1 by rfl] at b
    norm_num [pt,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] at b
  apply (starIff _).mpr
  intro u
  norm_num
  linarith only [sq_nonneg ‖u‖,sq_nonneg (u 0-u 1),sq_nonneg (u 1-u 2),sq_nonneg (u 2-u 0)]

end V13.Orbit.Motion.Probe
#print axioms V13.Orbit.Motion.Probe.anchorCheck
#print axioms V13.Orbit.Motion.Probe.repeatedCheck
#print axioms V13.Orbit.Motion.Probe.threshold
