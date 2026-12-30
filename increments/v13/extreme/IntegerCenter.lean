import LexCenter
import IntegerExchange

/-! Integer volume and first moment with no supplied triangulation. -/
open V13.Tet
namespace V13.Partition
variable {ι : Type} [LinearOrder ι] [Fintype ι] {w : ι → P} {r : ι}

abbrev ChosenI (w : ι → P) (r : ι) := {t : BaseFour r // keepI w t = true}

def weightI (w : ι → P) (r : ι) : ℤ :=
  ∑ t : ChosenI w r, |signedI w t.val|

def weightedI (w : ι → P) (t : BaseFour r) : P :=
  (((w (leg t 0)).plus (w (leg t 1))).plus (w (leg t 2))).times |signedI w t|

def firstI (w : ι → P) (r : ι) : P :=
  ⟨∑ t : ChosenI w r, (weightedI w t.val).x,∑ t : ChosenI w r, (weightedI w t.val).y,
    ∑ t : ChosenI w r, (weightedI w t.val).z⟩

open scoped Classical
noncomputable section

def sameCells (w : ι → P) (r : ι) : ChosenI w r ≃ Sel (labels w) r where
  toFun s := ⟨s.val,(keepI_iff w _).mp s.property⟩
  invFun s := ⟨s.val,(keepI_iff w _).mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weightICast (w : ι → P) (r : ι) :
    (weightI w r:ℝ) = sumWeights (labels w) r := by
  unfold sumWeights weightI
  rw [← (sameCells w r).sum_comp (fun s => |signedWeight (labels w) s.val|),Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_abs,signedICast]
  rfl

theorem firstICast (w : ι → P) (r : ι) :
    (firstI w r).vec = sumWeightedCorners (labels w) r := by
  have eq : (firstI w r).vec = ∑ t : ChosenI w r, (weightedI w t.val).vec := by
    ext j
    change (firstI w r).vec j = (EuclideanSpace.proj (𝕜:=ℝ) j) (∑ t : ChosenI w r,
      (weightedI w t.val).vec)
    rw [map_sum]
    fin_cases j <;> simp [firstI,P.vec,pt]
  unfold sumWeightedCorners
  rw [eq,← (sameCells w r).sum_comp
    (fun s => |signedWeight (labels w) s.val| • cornerSum (labels w) s.val)]
  apply Finset.sum_congr rfl
  intro i _
  rw [weightedI,P.times_vec,P.plus_vec,P.plus_vec,Int.cast_abs,signedICast]
  rfl

theorem integerCenter (h : Body (hull (labels w))) (o : labels w r=0) :
    0 < weightI w r ∧
      (firstI w r).vec = ((4*weightI w r:ℤ):ℝ) • centroid (hull (labels w)) := by
  have p := sumWeightPositive h o
  rw [← weightICast] at p
  refine ⟨by exact_mod_cast p,?_⟩
  rw [← detCenter_eq h o,detCenter,firstICast,← weightICast,Int.cast_mul,Int.cast_ofNat,
    smul_inv_smul₀ (by positivity)]

end
end V13.Partition

#print V13.Partition.weightI
#print V13.Partition.firstI
#print axioms V13.Partition.weightICast
#print axioms V13.Partition.firstICast
#print axioms V13.Partition.integerCenter
