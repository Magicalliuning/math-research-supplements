import LexTest
import DetBound

/-! Determinant formulas for all exchanges at a tetrahedron based at the origin. -/
open V13.Orbit V13.Tet
noncomputable section
namespace V13.Partition

def delta (a b c : E) := (mat a b c).det

theorem detCross (a b c : E) : delta a b c = inner ℝ (wedge b c) a := by
  simp [delta,mat,Matrix.det_fin_three,wedge,pt,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_succ]
  ring

theorem rotate (a b c : E) : delta b c a = delta a b c := by
  simp [delta,mat,Matrix.det_fin_three]
  ring

theorem crossZero (a b : E) : inner ℝ (wedge a b) a = 0 ∧ inner ℝ (wedge a b) b = 0 := by
  simp [wedge,pt,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  constructor <;> ring

def cofactor (d : ℝ) (b c : E) : E →ₗ[ℝ] ℝ where
  toFun y := d⁻¹ * inner ℝ (wedge b c) y
  map_add' _ _ := by rw [inner_add_right,mul_add]
  map_smul' t y := by rw [inner_smul_right,RingHom.id_apply,smul_eq_mul,mul_left_comm]

theorem expandDet (a b c x : E) :
    inner ℝ (wedge b c) x • a + inner ℝ (wedge c a) x • b +
      inner ℝ (wedge a b) x • c = delta a b c • x := by
  rw [detCross]
  ext j
  fin_cases j <;> simp [wedge,pt,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Fin.sum_univ_succ] <;> ring

theorem expandCoordinates (a b c x : E) (h : delta a b c ≠ 0) :
    cofactor (delta a b c) b c x • a + cofactor (delta a b c) c a x • b +
    cofactor (delta a b c) a b x • c = x := by
  simp only [cofactor,LinearMap.coe_mk,AddHom.coe_mk,mul_smul,← smul_add]
  rw [expandDet,inv_smul_smul₀ h]

variable {ι : Type} [DecidableEq ι]

def bary (v : ι → E) (r a b c i : ι) : ι → ℝ :=
  let d := delta (v a) (v b) (v c)
  spike r + cofactor d (v b) (v c) (v i) • (spike a-spike r) +
    cofactor d (v c) (v a) (v i) • (spike b-spike r) +
    cofactor d (v a) (v b) (v i) • (spike c-spike r)

theorem chartHits {v : ι → E} {r a b c : ι} (o : v r=0) (nz : delta (v a) (v b) (v c) ≠ 0)
    (i : ι) (hi : i ∈ ({r,a,b,c} : Finset ι)) : bary v r a b c i = spike i := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  have e1 := crossZero (v a) (v b)
  have e2 := crossZero (v b) (v c)
  have e3 := crossZero (v c) (v a)
  have d1 : inner ℝ (wedge (v b) (v c)) (v a) = delta (v a) (v b) (v c) :=
    (detCross _ _ _).symm
  have d2 : inner ℝ (wedge (v c) (v a)) (v b) = delta (v a) (v b) (v c) :=
    (detCross _ _ _).symm.trans (rotate _ _ _)
  have d3 : inner ℝ (wedge (v a) (v b)) (v c) = delta (v a) (v b) (v c) :=
    (detCross _ _ _).symm.trans (rotate _ _ _).symm
  rcases hi with rfl|rfl|rfl|rfl
  · simp [bary,o]
  all_goals
    simp only [bary,cofactor,LinearMap.coe_mk,AddHom.coe_mk,e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,
      d1,d2,d3,mul_zero,inv_mul_cancel₀ nz,one_smul,zero_smul,add_zero]; abel

variable [Fintype ι]

theorem spikeUnit (i : ι) : (∑ j, spike i j) = 1 := by simp [spike,Pi.single_apply]

theorem pointSpike (v : ι → E) (i : ι) : point v (spike i) = v i := by
  simp [point,spike,Pi.single_apply,ite_smul]

omit [DecidableEq ι] in
theorem pointSlope (v : ι → E) (i j : ι → ℝ) (t : ℝ) :
    point v (i + t • j) = point v i + t • point v j := by
  simp only [point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem stepPoint (v : ι → E) (i j : ι) :
    point v (spike i-spike j) = v i-v j := by
  rw [show point v (spike i-spike j) = point v (spike i) - point v (spike j) by
    simp only [point,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib],pointSpike,pointSpike]

theorem baryChart {v : ι → E} {r a b c : ι} (o : v r=0) (nz : delta (v a) (v b) (v c) ≠ 0) :
    Chart v {r,a,b,c} (bary v r a b c) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i j h => ?_,chartHits o nz,fun d s0 p0 => ?_⟩
  · simp only [bary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_sub_distrib,spikeUnit,sub_self,mul_zero,add_zero]
  · simp only [bary,pointSlope,pointSpike,stepPoint,o,sub_zero,zero_add]
    exact expandCoordinates _ _ _ _ nz
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [bary,spike,h.1,h.2.1,h.2.2.1,h.2.2.2]
  have vanish (f : E →ₗ[ℝ] ℝ) : (∑ i, d i * f (v i)) = 0 := by
    have z := congrArg f p0
    simpa only [point,map_sum,map_smul,smul_eq_mul,map_zero] using z
  simp only [bary,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,vanish,
    s0,zero_smul,add_zero]

theorem exchangeTest {v : ι → E} {r a b c : ι} (l : List ι) (o : v r=0)
    (nz : delta (v a) (v b) (v c) ≠ 0) :
    active v l {r,a,b,c} ↔ ∀ i, noGain l (spike i-bary v r a b c i) :=
  active_iff_exchanges (Finset.insert_nonempty _ _) (baryChart o nz)

end V13.Partition
#print axioms V13.Partition.expandCoordinates
#print axioms V13.Partition.baryChart
#print axioms V13.Partition.exchangeTest
