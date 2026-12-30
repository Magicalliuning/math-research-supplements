import Mixed
import ModelNine

noncomputable section
namespace V13.NineModel
open Tet Weight
def U : P := ⟨3,-1,0⟩
def W : P := ⟨2,3,0⟩
def testOne : Test := ⟨0,U.vec,0,W.vec,pts 0,pts 4,pts 5⟩
def testTwo : Test := ⟨-9,W.vec,339,-U.vec,pts 1,pts 6,pts 7⟩

theorem validOne : testOne.Valid (Set.range pts) := by
  have cuts : ∀ i, i ≠ 4 → i ≠ 5 → 0 ≤ U.dot (vertices i) := by decide +kernel
  have pos : ∀ i, 0 ≤ W.dot (vertices i) := by decide +kernel
  refine ⟨Set.mem_range_self 0,Set.mem_range_self 4,Set.mem_range_self 5,?_,?_,?_,?_⟩
  · change 0+inner ℝ U.vec (vertices 4).vec ≤ 0
    rw [zero_add,← P.dot_cast]; exact_mod_cast (by decide : U.dot (vertices 4) ≤ 0)
  · change 0+inner ℝ U.vec (vertices 5).vec ≤ 0
    rw [zero_add,← P.dot_cast]; exact_mod_cast (by decide : U.dot (vertices 5) ≤ 0)
  · rintro _ ⟨i,rfl⟩ a b
    have d := cuts i (fun eq => a (congrArg pts eq)) (fun eq => b (congrArg pts eq))
    change 0 ≤ 0+inner ℝ U.vec (vertices i).vec
    rw [zero_add,← P.dot_cast];exact_mod_cast d
  · rintro _ ⟨i,rfl⟩
    change 0 ≤ 0+inner ℝ W.vec (vertices i).vec
    rw [zero_add,← P.dot_cast];exact_mod_cast pos i

theorem validTwo : testTwo.Valid (Set.range pts) := by
  have cuts : ∀ i, i ≠ 6 → i ≠ 7 → 9 ≤ W.dot (vertices i) := by decide +kernel
  have pos : ∀ i, U.dot (vertices i) ≤ 339 := by decide +kernel
  refine ⟨Set.mem_range_self 1,Set.mem_range_self 6,Set.mem_range_self 7,?_,?_,?_,?_⟩
  · change -9+inner ℝ W.vec (vertices 6).vec ≤ 0
    rw [← P.dot_cast]; exact_mod_cast (by decide : -9+W.dot (vertices 6) ≤ 0)
  · change -9+inner ℝ W.vec (vertices 7).vec ≤ 0
    rw [← P.dot_cast]; exact_mod_cast (by decide : -9+W.dot (vertices 7) ≤ 0)
  · rintro _ ⟨i,rfl⟩ a b
    have d := cuts i (fun eq => a (congrArg pts eq)) (fun eq => b (congrArg pts eq))
    change 0 ≤ -9+inner ℝ W.vec (vertices i).vec
    rw [← P.dot_cast]
    linarith only [show (9:ℝ) ≤ W.dot (vertices i) by exact_mod_cast d]
  · rintro _ ⟨i,rfl⟩
    change 0 ≤ 339+inner ℝ (-U.vec) (vertices i).vec
    rw [inner_neg_left,← P.dot_cast]
    linarith only [show (U.dot (vertices i):ℝ) ≤ 339 by exact_mod_cast pos i]

def axis := (9:ℝ) • U.vec + (339:ℝ) • W.vec

theorem cancel (x : E) :
    testOne.F x * testOne.G x + testTwo.F x * testTwo.G x = aff (-3051) axis x := by
  simp only [testOne,testTwo,Test.F,Test.G,aff,inner_neg_left,axis,inner_add_left,
    real_inner_smul_left];ring

theorem excess :
    testOne.cost g.vec + testTwo.cost g.vec - 20 * aff (-3051) axis g.vec = 16386 := by
  simp only [Test.cost,Test.payment,Test.F,Test.G,aff,testOne,testTwo,axis,pts,labels,
    inner_add_left,real_inner_smul_left,inner_neg_left,← P.dot_cast]
  rw [show U.dot (vertices 0) = 339 by decide +kernel,
    show U.dot (vertices 1) = 149 by decide +kernel,
    show U.dot (vertices 4) = -29 by decide +kernel,
    show U.dot (vertices 5) = -29 by decide +kernel,
    show U.dot (vertices 6) = 0 by decide +kernel,
    show U.dot (vertices 7) = 0 by decide +kernel,
    show W.dot (vertices 0) = 248 by decide +kernel,
    show W.dot (vertices 1) = 279 by decide +kernel,
    show W.dot (vertices 4) = 109 by decide +kernel,
    show W.dot (vertices 5) = 43 by decide +kernel,
    show W.dot (vertices 6) = 0 by decide +kernel,
    show W.dot (vertices 7) = 0 by decide +kernel,
    show U.dot g = 78 by decide,
    show W.dot g = 74 by decide]
  norm_num

theorem mixedGap : ¬compatible (Set.range pts) g.vec := by
  intro h
  linarith only [h testOne testTwo _ _ validOne validTwo cancel,excess]

theorem stronger : ∃ (v : Fin 9 → E) (o : E), Shape v ∧ o ∈ interior (hull v) ∧
    triLimits v o ∧ (∃! x, unstable (hull v) o x) ∧ ¬compatible (Set.range v) o :=
  ⟨pts,g.vec,shape,inside,allDirs,single,mixedGap⟩

end V13.NineModel
