import Optimality
import Mathlib.Analysis.LocallyConvex.Separation
open Matrix Set Filter Topology
noncomputable section
namespace V13.Orbit

abbrev Six := Fin 6 → ℝ

def full : Six →ₗ[ℝ] Sq where
  toFun z := !![z 0,z 3,z 4; z 3,z 1,z 5; z 4,z 5,z 2]
  map_add' := by intro a b;ext i j;fin_cases i <;> fin_cases j <;> rfl
  map_smul' := by intro a b;ext i j;fin_cases i <;> fin_cases j <;> rfl

theorem fullSym (z : Six) : (full z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j;fin_cases i <;> fin_cases j <;> simp [full]

def eye : Six := ![1,1,1,0,0,0]
def readSq (A : Sq) : Six := ![A 0 0,A 1 1,A 2 2,A 0 1,A 0 2,A 1 2]

theorem readFull {A : Sq} (h : A.IsHermitian) : full (readSq A) = A := by
  have e (i j) : A j i = A i j := by simpa using h.apply i j
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact e _ _

def evaluate (x y : E) : Six →ₗ[ℝ] ℝ where
  toFun z := pair (full z) x y
  map_add' := by
    intros; rw [map_add,pair_eq,pair_eq,pair_eq,Matrix.add_mulVec,dotProduct_add]
  map_smul' := by
    intros;rw [map_smul,pair_eq,pair_eq,Matrix.smul_mulVec,dotProduct_smul];rfl

theorem eyePair (x y : E) : evaluate x y eye = inner ℝ x y := by
  have e : full eye = 1 := by ext i j;fin_cases i <;> fin_cases j <;> simp [one_apply,full,eye]
  change pair (full eye) x y = _
  rw [e,pair_eq,Matrix.one_mulVec,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    dotProduct_comm]

def operator : Six →ₗ[ℝ] End3 where
  toFun z := action (full z)
  map_add' := by
    intro a b
    rw [map_add]
    unfold action
    rw [map_add]
    rfl
  map_smul' := by
    intro a b
    rw [map_smul]
    unfold action
    rw [map_smul]
    rfl

def positiveMetrics : Set Six :=
  {z | ∃ c : ℝ, 0 < c ∧ ∀ x : E, c*‖x‖^2 ≤ evaluate x x z}

theorem positiveEye : eye ∈ positiveMetrics :=
  ⟨1,zero_lt_one,fun x => by rw [eyePair,real_inner_self_eq_norm_sq,one_mul]⟩

theorem positiveConvex : Convex ℝ positiveMetrics := by
  rintro f ⟨a,ha,m⟩ g ⟨b,hb,n⟩ t u ht hu h
  refine ⟨t*a+u*b,?_,fun x => ?_⟩
  · rcases ht.eq_or_lt with e|e
    · have pos : 0 < u := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht ha.le) (mul_pos pos hb)
    exact add_pos_of_pos_of_nonneg (mul_pos e ha) (mul_nonneg hu hb.le)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (m x) ht) (mul_le_mul_of_nonneg_left (n x) hu)

theorem positiveOpen : IsOpen positiveMetrics := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨c,pos,h⟩
  have ce : Continuous fun y : Six => ‖operator (z-y)‖ :=
    (operator.continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id)).norm
  have ev : ∀ᶠ y in 𝓝 z, ‖operator (z-y)‖ < c :=
    ce.continuousAt.eventually_lt continuousAt_const (by simp [pos])
  filter_upwards [ev] with y hy
  refine ⟨c-‖operator (z-y)‖,sub_pos.mpr hy,fun x => ?_⟩
  have ub : evaluate x x (z-y) ≤ ‖operator (z-y)‖ * ‖x‖^2 := by
    change inner ℝ x (operator (z-y) x) ≤ _
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left ((operator (z-y)).le_opNorm x) (norm_nonneg x)).trans
    exact le_of_eq (by ring)
  rw [map_sub] at ub
  linarith only [ub,h x]

theorem fullFactor {z : Six} (hz : z ∈ positiveMetrics) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x y, inner ℝ (L x) (L y) = evaluate x y z := by
  obtain ⟨c,hc,lo⟩ := hz
  have psd : (full z).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fullSym z)
    intro y
    let x : E := WithLp.toLp 2 y
    rw [star_trivial]
    change 0 ≤ x.ofLp ⬝ᵥ ((full z) *ᵥ x.ofLp)
    rw [← pair_eq]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (lo x)
  obtain ⟨L,_,eq⟩ := realize psd
  have inj : Function.Injective L.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra nz
    have q := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr nz))).trans_le (lo x)
    change 0 < pair (full z) x x at q
    change L x = 0 at hx
    rw [← eq,hx,inner_zero_left] at q
    exact lt_irrefl _ q
  exact ⟨LinearEquiv.ofInjectiveEndo L.toLinearMap inj,eq⟩

end V13.Orbit
