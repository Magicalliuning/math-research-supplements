import Exact

/-!
Two full-dimensional five-vertex bodies with identical horizontal positions,
the same volume and the same integrals against all continuous functions of
height. Even the unstable status of a common vertex can differ.
-/

open Set MeasureTheory
noncomputable section
namespace V13.ShadowProbe
open V13.Tet

def vertices (b : Bool) : Fin 5 → P := ![
  ⟨0,0,0⟩, ⟨6,0,0⟩, ⟨-6,12,0⟩,
  ⟨1,4,if b then 2 else -1⟩, ⟨-1,4,if b then -1 else 2⟩]

def faces (b : Bool) : Fin 2 → Face := ![
  ⟨vertices b 1,vertices b 2,vertices b (if b then 3 else 4)⟩,
  ⟨vertices b 2,vertices b 1,vertices b (if b then 4 else 3)⟩]

def directions (b : Bool) : Fin 5 → P := ![
  ⟨-1,-1,0⟩, ⟨1,0,0⟩, ⟨0,1,0⟩,
  ⟨0,0,if b then 1 else -1⟩, ⟨0,0,if b then -1 else 1⟩]

def points (b : Bool) := labels (vertices b)
def solid (b : Bool) := hull (points b)
def target (b : Bool) := pt (if b then 1/12 else -1/12) 4 (1/4)

theorem cert (b : Bool) : Checks (vertices b) (faces b) := by
  refine ⟨⟨0,rfl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact ⟨⟨1,rfl⟩,⟨2,rfl⟩,⟨if b then 3 else 4,rfl⟩⟩
    · exact ⟨⟨2,rfl⟩,⟨1,rfl⟩,⟨if b then 4 else 3,rfl⟩⟩
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · unfold distinct
    cases b <;> decide +kernel
  · intro j
    left
    cases b <;> fin_cases j <;> decide +kernel
  · intro j
    left
    cases b <;> fin_cases j <;> decide +kernel
  · intro j
    right
    cases b <;> fin_cases j
    · exact ⟨1,1,60,by decide,by decide,by decide +kernel⟩
    · exact ⟨0,1,60,by decide,by decide,by decide +kernel⟩
    · exact ⟨1,1,84,by decide,by decide,by decide +kernel⟩
    · exact ⟨0,1,84,by decide,by decide,by decide +kernel⟩

theorem shape (b : Bool) : Shape (points b) :=
  realShape (cert b) (directions b) (by cases b <;> decide +kernel)

theorem center (b : Bool) : centroid (solid b) = target b := by
  have d : mass4 (faces b) = 864 := by
    simp only [mass4,Fin.sum_univ_two]
    cases b <;> decide +kernel
  have q : moment (faces b) = ⟨if b then 72 else -72,3456,216⟩ := by
    simp only [moment,Fin.sum_univ_two]
    cases b <;> decide +kernel
  have deq : (4:ℝ) * ∑ j, (faces b j).tri.weight = 864 := by
    simpa only [mass4,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,Face.weight] using
      congrArg (fun t : ℤ => (t:ℝ)) d
  apply (checked (cert b)).center
  rw [deq,← momentVec,q]
  ext i
  cases b <;> fin_cases i <;> norm_num [target,P.vec,pt]

theorem horizontal (i : Fin 5) (u : E) (hu : u 2 = 0) :
    inner ℝ u (points true i) = inner ℝ u (points false i) := by
  fin_cases i <;> simp [points,labels,vertices,P.vec,pt,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_succ,hu]

theorem heightCell (f : Face) (pos : 0 < f.detZ) (h : ℝ → ℝ) :
    (∫ x in f.tri.region, h (x 2)) = (f.detZ:ℝ) •
      ∫ x in ref, h (x 0 * (f.a.z:ℝ) + x 1 * (f.b.z:ℝ) + x 2 * (f.c.z:ℝ)) := by
  have hp : 0 < (mat f.a.vec f.b.vec f.c.vec).det := by
    change 0 < f.tri.weight
    rw [Face.weight]
    exact_mod_cast pos
  have t := integralChange 0 f.a.vec f.b.vec f.c.vec hp.ne' (fun x => h (x 2))
  rw [imageZero,abs_of_pos hp] at t
  have d : (mat f.a.vec f.b.vec f.c.vec).det = (f.detZ:ℝ) := f.weight
  simp only [d,zero_add,Tet.eval,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at t
  exact t

theorem sameHeight (h : ℝ → ℝ) (c : Continuous h) :
    (∫ x in solid true, h (x 2)) = ∫ x in solid false, h (x 2) := by
  have each (b : Bool) : (∫ x in solid b, h (x 2)) =
      ∑ j, (∫ x in (faces b j).tri.region, h (x 2)) :=
    (checked (cert b)).int (fun x => h (x 2)) (by fun_prop)
  rw [each,each]
  apply Finset.sum_congr rfl
  intro j _
  rw [heightCell _ ((cert true).pos j),heightCell _ ((cert false).pos j)]
  have d : (faces true j).detZ = (faces false j).detZ := by fin_cases j <;> decide +kernel
  rw [d]
  fin_cases j <;> rfl

theorem sameVolume : mass (solid true) = mass (solid false) := by
  simpa [mass,setIntegral_const] using sameHeight (fun _ => 1) continuous_const

theorem changeAtOrigin (b : Bool) :
    unstable (solid b) (centroid (solid b)) 0 ↔ b = true := by
  have h : unstable (solid b) (centroid (solid b)) 0 ↔
      touch (range (points b)) (centroid (solid b)) 0 :=
    boundaryIff (finite_range (points b)) (shape b).body.inside
  rw [h,center]
  cases b
  · constructor
    · intro h
      have t := h.2 _ (mem_range_self 1) (show points false 1 ≠ 0 by
        intro e
        have eq := congrArg (fun z : E => z 0) e
        norm_num [points,labels,vertices,P.vec,pt] at eq)
      norm_num [points,labels,vertices,P.vec,pt,target,EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct,Fin.sum_univ_succ] at t
    · intro e;contradiction
  constructor
  · intro _;rfl
  intro _
  refine ⟨⟨0,by change P.origin.vec = _;exact P.vec_origin⟩,?_⟩
  rintro _ ⟨j,rfl⟩ ne
  fin_cases j
  · exact (ne P.vec_origin).elim
  all_goals norm_num [points,labels,vertices,P.vec,pt,target,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_succ]

theorem contrast :
    ∃ v w : Fin 5 → E, Shape v ∧ Shape w ∧ v 0 = 0 ∧ w 0 = 0 ∧
      (∀ i (u : E), u 2 = 0 → inner ℝ u (v i) = inner ℝ u (w i)) ∧
      mass (hull v) = mass (hull w) ∧
      (∀ h : ℝ → ℝ, Continuous h →
        (∫ x in hull v, h (x 2)) = ∫ x in hull w, h (x 2)) ∧
      centroid (hull v) 0 = 1/12 ∧ centroid (hull w) 0 = -1/12 ∧
      unstable (hull v) (centroid (hull v)) 0 ∧ ¬unstable (hull w) (centroid (hull w)) 0 := by
  refine ⟨points true,points false,shape true,shape false,P.vec_origin,P.vec_origin,
    horizontal,sameVolume,sameHeight,?_,?_,(changeAtOrigin true).mpr rfl,?_⟩
  · exact congrArg (fun x : E => x 0) (center true)
  · exact congrArg (fun x : E => x 0) (center false)
  exact fun h => Bool.false_ne_true ((changeAtOrigin false).mp h)

end V13.ShadowProbe

#check V13.ShadowProbe.contrast
#print axioms V13.ShadowProbe.shape
#print axioms V13.ShadowProbe.center
#print axioms V13.ShadowProbe.sameHeight
#print axioms V13.ShadowProbe.changeAtOrigin
#print axioms V13.ShadowProbe.contrast
