import MetricStep
open Matrix Filter Set Topology
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def minorSum (H : Sq) :=
  H 0 0 * H 1 1 + H 0 0 * H 2 2 + H 1 1 * H 2 2
  - H 0 1 * H 1 0 - H 0 2 * H 2 0 - H 1 2 * H 2 1

theorem expandDet (H : Sq) (t : ℝ) :
    (1+t • H).det = 1 + t*(H.trace+t*minorSum H+t^2*H.det) := by
  simp [Matrix.det_fin_three,Matrix.trace,Fin.sum_univ_succ,minorSum]
  ring

theorem ascent {H : Sq} (tr : 0 < H.trace) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < (1+t • H).det := by
  have q := soon (f:=fun _ => (0:ℝ)) (g:=fun t => H.trace+t*minorSum H+t^2*H.det)
    continuous_const (by fun_prop) (by simpa using tr)
  filter_upwards [self_mem_nhdsWithin,q] with t ht c
  change 0 < t at ht
  rw [expandDet]
  exact lt_add_of_pos_right _ (mul_pos ht c)

def arrowPair (v : ι → E) (p : ι → ι) (i : ι) (H : Sq) :=
  pair H (spoke v i) (v i-v (p i))

theorem tangent (h : Shape v) (w : works v r p) (m : maximal v r p)
    {H : Sq} (sym : H.IsHermitian) (root : pair H (spoke v r) (spoke v r) ≤ 0)
    (steps : ∀ i ∈ tight v r p, arrowPair v p i H ≤ 0) : H.trace ≤ 0 := by
  by_contra! tr
  have balls : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      ‖spoke v i‖^2+t*pair H (spoke v i) (spoke v i) ≤ ‖spoke v r‖^2 := by
    rw [eventually_all];intro i
    by_cases n : i = r
    · subst i
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le root)
    have q := soon (f:=fun t => ‖spoke v i‖^2+t*pair H (spoke v i) (spoke v i))
      (g:=fun _ => ‖spoke v r‖^2) (by fun_prop) continuous_const
      (by simp;exact pow_lt_pow_left₀ (strictRoot h w n) (norm_nonneg _) (by decide))
    exact q.mono fun _ z => z.le
  have arrows : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ≠ r → t*arrowPair v p i H ≤ slack v p i := by
    rw [eventually_all];intro i
    by_cases n : i = r
    · exact Eventually.of_forall fun _ ne => False.elim (ne n)
    have nn : 0 ≤ slack v p i := (arrow_iff h _ _).mp (w i n).2
    rcases nn.eq_or_lt with eq|pos
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      change 0 < t at ht
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (steps i ⟨n,eq.symm⟩)).trans nn
    · have q := soon (f:=fun t => t*arrowPair v p i H) (g:=fun _ => slack v p i)
        (by fun_prop) continuous_const (by simpa using pos)
      exact q.mono fun _ z _ => z.le
  obtain ⟨t,psd,inc,ball,arr⟩ :=
    ((soonPSD sym).and ((ascent tr).and (balls.and arrows))).exists
  obtain ⟨L,det,realizeL⟩ := realize psd
  have ok : L ∈ allowed v r p := by
    constructor
    · intro i
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq,realizeL,changePair,real_inner_self_eq_norm_sq]
      exact ball i
    intro i n
    rw [score,realizeL,changePair]
    have q := arr i n
    rw [arrowPair,slack,pair,show v i-v (p i) = -(v (p i)-v i) by abel,
      map_neg,inner_neg_right] at q
    unfold pair;linarith only [q]
  have bad := pow_le_pow_left₀ (abs_nonneg _) (m L ok) 2
  rw [sq_abs,det,one_pow] at bad
  exact inc.not_ge bad

theorem subtractRatio (H : Sq) (b : ℝ) (x y : E) :
    pair (H-b • (1:Sq)) x y = pair H x y - b*inner ℝ x y := by
  rw [pair_eq,pair_eq,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct_comm y.ofLp x.ofLp]

theorem stationarity (h : Shape v) (w : works v r p) (m : maximal v r p)
    {H : Sq} (sym : H.IsHermitian) (steps : ∀ i ∈ tight v r p, arrowPair v p i H ≤ 0) :
    H.trace * ‖spoke v r‖^2 - 3*pair H (spoke v r) (spoke v r) ≤ 0 := by
  let b := pair H (spoke v r) (spoke v r) / ‖spoke v r‖^2
  have pos : 0 < ‖spoke v r‖^2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (rootNe h.body (mono_of_works h w)))
  have eq : b*‖spoke v r‖^2 = pair H (spoke v r) (spoke v r) := div_mul_cancel₀ _ pos.ne'
  have q : (H-b • (1:Sq)).trace ≤ 0 := by
    apply tangent h w m (sym.sub (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])))
    · rw [subtractRatio,real_inner_self_eq_norm_sq,eq,sub_self]
    intro i hi
    have zero : inner ℝ (spoke v i) (v i-v (p i)) = 0 := by
      rw [show v i - v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
      exact neg_eq_zero.mpr hi.2
    rw [arrowPair,subtractRatio,zero,mul_zero,sub_zero];exact steps i hi
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at q
  norm_num at q
  linarith only [mul_le_mul_of_nonneg_right q pos.le,eq]

end V13.Orbit
