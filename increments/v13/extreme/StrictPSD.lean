import TwoAxes

/-!
A homogeneous alternative for the closed cone, including singular metrics.
Infeasibility at trace one is equivalent to a strict uniform margin on all
rank-one directions with a common nonnegative combination of at most six rows.
-/
open Set
noncomputable section
namespace V13.Orbit.Extreme

def unitPSD : Set Six := {z | tr z = 1 ∧ psd z}

theorem unitCompact : IsCompact unitPSD := by
  have cl : IsClosed unitPSD := by
    unfold unitPSD psd
    simp only [ofPred_and,ofPred_forall]
    refine IsClosed.inter (isClosed_eq tr.continuous_of_finiteDimensional continuous_const)
      (isClosed_iInter fun x => ?_)
    exact isClosed_le continuous_const (evaluate x x).continuous_of_finiteDimensional
  exact isCompact_Icc.of_isClosed_subset cl fun _ w => metricBox w.2 w.1

theorem unitConvex : Convex ℝ unitPSD := by
  rintro x ⟨tx,px⟩ y ⟨ty,py⟩ a b ha hb e
  constructor
  · rw [map_add,map_smul,map_smul,tx,ty,smul_eq_mul,smul_eq_mul,mul_one,mul_one,e]
  intro u
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (px _)) (mul_nonneg hb (py _))

theorem traceProj (u : E) : tr (projCoord u) = ‖u‖^2 := by
  simp [tr,projCoord,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,add_assoc]

theorem sumRankOne {z : Six} (h : psd z) :
    ∃ (e : Fin 3 → E) (l : Fin 3 → ℝ),
      (∀ i, 0 ≤ l i) ∧ z = ∑ i, l i • projCoord (e i) := by
  obtain ⟨e,l,_,eq⟩ := orderedFrame z
  refine ⟨e,l,fun i => ?_,eqOfEval fun x y => ?_⟩
  · have p : 0 ≤ inner ℝ (e i) (action (full z) (e i)) := h _
    rw [eq,inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at p
    exact p
  rw [spectralPair eq,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,evalProj,smul_eq_mul,mul_assoc]

theorem extendRows {F : Six →ₗ[ℝ] ℝ} {m : ℝ}
    (le : ∀ u : E, m*‖u‖^2 ≤ F (projCoord u)) {z : Six} (h : psd z) :
    m * tr z ≤ F z := by
  obtain ⟨e,l,nn,eq⟩ := sumRankOne h
  rw [eq,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,traceProj,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le _) (nn i)

variable {ι : Type} {s : Finset ι} {f : ι → Six →ₗ[ℝ] ℝ}

def uniform (s : Finset ι) (f : ι → Six →ₗ[ℝ] ℝ) :=
  ∃ t ⊆ s, t.card ≤ 6 ∧ ∃ (q : ι → ℝ) (m : ℝ), 0 < m ∧
    (∀ i ∈ t, 0 ≤ q i) ∧ ∀ u : E, m*‖u‖^2 ≤ ∑ i ∈ t, q i * f i (projCoord u)

theorem uniform_iff :
    (¬∃ z ∈ unitPSD, Halfspace.accepts s f z) ↔ uniform s f := by
  constructor
  · intro no
    let K := {z | Halfspace.accepts s f z}
    have cl : IsClosed K := by
      unfold K Halfspace.accepts
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (f i).continuous_of_finiteDimensional continuous_const
    have cv : Convex ℝ K := by
      intro x hx y hy a b ha hb _ i hi
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i hi))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy i hi))
    have dis : Disjoint K unitPSD := disjoint_left.mpr fun z hz h => no ⟨z,h,hz⟩
    obtain ⟨g,a,b,lt,ab,high⟩ :=
      geometric_hahn_banach_closed_compact cv cl unitConvex unitCompact dis
    have zK : (0:Six) ∈ K := fun i _ => by rw [map_zero]
    have ap : 0 < a := by simpa using lt _ zK
    have le (x) (hx : Halfspace.accepts s f x) : g.toLinearMap x ≤ 0 := by
      change g x ≤ 0
      by_contra! pos
      have mem : (a/g x) • x ∈ K := by
        intro i hi
        rw [map_smul,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (div_pos ap pos).le (hx i hi)
      have q := lt _ mem
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at q
      exact lt_irrefl _ q
    obtain ⟨t,sub,sz,q,nn,eq⟩ := Halfspace.sparse s f _ le
    refine ⟨t,sub,by simpa [Six] using sz,q,b,ap.trans ab,nn,fun u => ?_⟩
    rw [← eq]
    change b*‖u‖^2 ≤ g (projCoord u)
    by_cases zero : u = 0
    · rw [zero,show projCoord 0 = 0 by ext j;fin_cases j <;> simp [projCoord],map_zero,
        norm_zero];norm_num
    have up := sq_pos_of_pos (norm_pos_iff.mpr zero)
    have mem : (‖u‖^2)⁻¹ • projCoord u ∈ unitPSD := by
      constructor
      · rw [map_smul,smul_eq_mul,traceProj,inv_mul_cancel₀ up.ne']
      intro x
      rw [map_smul,smul_eq_mul,evalProj]
      exact mul_nonneg (inv_nonneg.mpr up.le) (mul_self_nonneg _)
    have lt' := high _ mem
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,lt_div_iff₀ up] at lt'
    exact lt'.le
  rintro ⟨t,sub,_,q,m,mp,nn,all⟩ ⟨z,hz,w⟩
  let F : Six →ₗ[ℝ] ℝ := ∑ i ∈ t, q i • f i
  have val (x : Six) : F x = ∑ i ∈ t, q i * f i x := by
    simp only [F,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have lb := extendRows (F:=F) (m:=m) (fun u => by rw [val];exact all u) hz.2
  rw [hz.1,mul_one,val] at lb
  exact mp.not_ge (lb.trans (Finset.sum_nonpos fun i h =>
    mul_nonpos_of_nonneg_of_nonpos (nn i h) (w i (sub h))))

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.sumRankOne
#print axioms V13.Orbit.Extreme.extendRows
#print axioms V13.Orbit.Extreme.uniform_iff
