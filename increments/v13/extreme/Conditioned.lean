import StrictPSD
import TwoBranches

/-! Every positive definite metric ray has a representative of the form
I + k Z for some natural k and some positive semidefinite Z of trace one.
The integer is unbounded. No positive lower eigenvalue is assumed globally. -/
noncomputable section
namespace V13.Orbit.Extreme
variable {ι : Type} {v : ι → E} {r : ι} {p : ι → ι} {z : Six}

def augment (k : ℕ) : Six →ₗ[ℝ] Six where
  toFun z := (k:ℝ) • z + tr z • eye
  map_add' x y := by rw [map_add,add_smul,smul_add];abel
  map_smul' t x := by
    rw [map_smul,smul_eq_mul,mul_smul,smul_comm (k:ℝ) t,smul_add];rfl

def conditioned (v : ι → E) (r : ι) (p : ι → ι) (k : ℕ) :=
  ∃ z ∈ unitPSD, valid v r p (augment k z)

def rowK (v : ι → E) (p : ι → ι) (k : ℕ) (i : ι) :=
  (testRow v p i).comp (augment k)

theorem rowK_eval (v : ι → E) (p : ι → ι) (k : ℕ) (i : ι) (u : E) :
    rowK v p k i (projCoord u) =
      k * loss v p u i + ‖u‖^2*inner ℝ (spoke v i) (v i-v (p i)) := by
  change evaluate _ _ ((k:ℝ) • projCoord u + tr (projCoord u) • eye) = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,traceProj,evalProj,eyePair]
  rfl

theorem augmentPD (k : ℕ) (h : z ∈ unitPSD) : augment k z ∈ positiveMetrics := by
  refine ⟨1,zero_lt_one,fun x => ?_⟩
  change 1*‖x‖^2 ≤ evaluate x x ((k:ℝ) • z + tr z • eye)
  rw [h.1,one_smul,map_add,map_smul,smul_eq_mul,eyePair,real_inner_self_eq_norm_sq,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (h.2 x))

theorem representMetric (pos : z ∈ positiveMetrics) :
    ∃ (N : ℕ), ∀ k : ℕ, N ≤ k →
      ∃ y ∈ unitPSD, ∃ t : ℝ, 0 < t ∧ augment k y = t • z := by
  have tp := trPositive pos
  obtain ⟨c,cp,lo⟩ := pos
  obtain ⟨N,larger⟩ := exists_nat_gt (tr z / c)
  refine ⟨N,fun k hk => ?_⟩
  have big : tr z / c < (k:ℝ) := lt_of_lt_of_le larger (by exact_mod_cast hk)
  have kp : (0:ℝ) < k := (div_pos tp cp).trans big
  let t := ((k:ℝ)+3)/tr z
  have pt : 0 < t := by unfold t;positivity
  have ct : 1 ≤ t*c := by
    unfold t
    rw [div_mul_eq_mul_div,le_div_iff₀ tp]
    linarith only [(div_lt_iff₀ cp).mp big,cp]
  let y := (k:ℝ)⁻¹ • (t • z-eye)
  have ty : tr y = 1 := by
    unfold y
    rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
      show tr eye = 3 by change (1:ℝ)+1+1=3; norm_num,
      show t*tr z = (k:ℝ)+3 from div_mul_cancel₀ _ tp.ne',
      add_sub_cancel_right,inv_mul_cancel₀ kp.ne']
  refine ⟨y,⟨ty,fun x => ?_⟩,t,pt,?_⟩
  · unfold y
    rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,eyePair,real_inner_self_eq_norm_sq]
    apply mul_nonneg (inv_nonneg.mpr kp.le)
    apply sub_nonneg.mpr
    exact (le_mul_of_one_le_left (sq_nonneg _) ct).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (lo x) pt.le)
  change (k:ℝ) • y + tr y • eye = _
  rw [ty,one_smul,show (k:ℝ) • y = t • z-eye from smul_inv_smul₀ kp.ne' _,sub_add_cancel]

theorem conditionedAllowed {k : ℕ} (h : conditioned v r p k) : ¬excludes v r p := by
  obtain ⟨y,hy,w⟩ := h
  exact allowedMetric (augmentPD k hy) w

variable [Fintype ι]

theorem allLarge : ¬excludes v r p ↔ ∃ N : ℕ, ∀ k ≥ N, conditioned v r p k := by
  constructor
  · intro pass
    obtain ⟨z,pz,ok⟩ := failMetric pass
    obtain ⟨N,h⟩ := representMetric pz
    refine ⟨N,fun k hk => ?_⟩
    obtain ⟨y,hy,t,pt,e⟩ := h k hk
    refine ⟨y,hy,fun i n => ?_⟩
    rw [e,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos pt.le (ok i n)
  rintro ⟨N,h⟩
  exact conditionedAllowed (h N le_rfl)

open scoped Classical in
theorem noConditioned (k : ℕ) :
    ¬conditioned v r p k ↔ uniform (Finset.univ.erase r) (rowK v p k) := by
  rw [← uniform_iff]
  apply not_congr
  unfold conditioned valid Halfspace.accepts
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  rfl

end V13.Orbit.Extreme
#print axioms V13.Orbit.Extreme.rowK_eval
#print axioms V13.Orbit.Extreme.representMetric
#print axioms V13.Orbit.Extreme.allLarge
#print axioms V13.Orbit.Extreme.noConditioned
