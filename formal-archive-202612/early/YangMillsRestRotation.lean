import YangMillsDampedGradient

namespace YangMillsRestRotation
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsDampedGradient YangMillsLightfrontWindow
open YangMillsAxialLorentz Set
noncomputable section

def rest (M : ℝ) : Spacetime := WithLp.toLp 2 ![0,0,0,M]
private def mat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c,s,0,0; s,-c,0,0; 0,0,-1,0; 0,0,0,1]
private def turn (c s : ℝ) := Matrix.toEuclideanCLM (n:=Fin 4) (𝕜:=ℝ) (mat c s)

private theorem coeffs (x y : ℝ) : ∃ c s : ℝ, c^2+s^2=1 ∧
    c*x+s*y= -x ∧ s*x-c*y= -y := by
  by_cases hz : x^2+y^2=0
  · have hx : x=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    exact ⟨1,0,by norm_num,by simp [hx,hy],by simp [hx,hy]⟩
  · refine ⟨(y^2-x^2)/(x^2+y^2),(-2*x*y)/(x^2+y^2),?_,?_,?_⟩ <;> field_simp <;> ring

private theorem compFour (c s : ℝ) (x : Spacetime) :
    (turn c s x).ofLp = ![c*x 0+s*x 1,s*x 0-c*x 1,-x 2,x 3] := by
  funext i
  fin_cases i <;> simp [turn,mat,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

private def unit {c s : ℝ} (h : c^2+s^2=1) : (Spacetime →L[ℝ] Spacetime)ˣ := by
  have hs : mat c s * mat c s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mat,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> nlinarith
  have inv : turn c s * turn c s = 1 := by rw [turn,←map_mul,hs,map_one]
  exact ⟨turn c s,turn c s,inv,inv⟩

private def rotation {c s : ℝ} (h : c^2+s^2=1) : ProperLorentz := by
  have spatialNorm (p : Spacetime) : ‖spatial (turn c s p)‖ = ‖spatial p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [spatial_sq,spatial_sq]
    change ((turn c s p).ofLp 0)^2+((turn c s p).ofLp 1)^2+((turn c s p).ofLp 2)^2 = _
    rw [compFour]
    change (c*p 0+s*p 1)^2+(s*p 0-c*p 1)^2+(-p 2)^2 = _
    linear_combination ((p 0)^2+(p 1)^2)*h
  have tm (p : Spacetime) : time (turn c s p)=time p := congrFun (compFour c s p) 3
  refine ⟨unit h,?_,?_,?_⟩
  · change LinearMap.det ((Matrix.toEuclideanCLM (n:=Fin 4) (𝕜:=ℝ) (mat c s)).toLinearMap) = 1
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    rw [Matrix.det_succ_row (i:=(3 : Fin 4)),Fin.sum_univ_four]
    have minor : (mat c s).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove =
        !![c,s,0; s,-c,0; 0,0,-1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [minor]
    simp [mat,Matrix.det_fin_three]
    nlinarith
  · intro p
    change (time (turn c s p))^2-‖spatial (turn c s p)‖^2 = _
    rw [tm,spatialNorm]; rfl
  · intro p
    change (‖spatial (turn c s p)‖ ≤ time (turn c s p)) ↔ _
    rw [tm,spatialNorm]; rfl

/-- A proper rotation, allowed even in theories without parity, pairs
any visible momentum with another whose spatial components cancel. -/
theorem opposite {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (w : T.W0)
    {p : Spacetime} (hp : p ∈ visible T.energyMomentum) :
    ∃ q ∈ visible T.energyMomentum, p+q=rest (2*time p) := by
  obtain ⟨c,s,h,h0,h1⟩ := coeffs (p 0) (p 1)
  let R := rotation h
  let g := T.poincare.coordinates.symm (R,0)
  have spec := push_visible T w g hp
  have hg : T.poincare.coordinates g=(R,0) := T.poincare.coordinates.apply_symm_apply _
  rw [hg] at spec
  have ht : R.val.inv.adjoint = turn c s := by
    change star (Matrix.toEuclideanCLM (n:=Fin 4) (𝕜:=ℝ) (mat c s)) = _
    rw [←map_star]
    have sm : star (mat c s)=mat c s := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat,Matrix.star_apply]
    rw [sm]; rfl
  refine ⟨turn c s p, by rwa [ht] at spec,?_⟩
  apply WithLp.ofLp_injective
  change p.ofLp + (turn c s p).ofLp = _
  rw [compFour,h0,h1]
  funext i
  fin_cases i <;> simp [rest,time,timeAxis]
  ring

/-- A single absent rest momentum forces an open positive-energy
gap of half that mass as soon as the physical joint support is additive. -/
theorem gap_of_rest_hole {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (w : T.W0) {M : ℝ} (hM : 0 < M)
    (add : ∀ p ∈ visible T.energyMomentum, ∀ q ∈ visible T.energyMomentum,
      p+q ∈ closure (visible T.energyMomentum))
    (hole : rest M ∉ closure (visible T.energyMomentum)) :
    T.energyMomentum.projection (band (M/2))=0 := by
  apply (open_zero _ (band_open _)).mpr
  intro p hp lo
  have lp : 0 < time p := lo.1
  have hi : time p < M/2 := lo.2
  have bound : transverseSq p ≤ (M/2)^2 := by
    unfold transverseSq
    have := (sq_le_sq₀ lp.le (half_pos hM).le).mpr hi.le
    linarith [sq_nonneg (p 0)]
  obtain ⟨y,hy,he,_⟩ := at_energy T w hp lp (half_pos hM) bound
  obtain ⟨z,hz,hr⟩ := opposite T w hy
  apply hole
  have hh := add y hy z hz
  rwa [hr,he,show 2*(M/2)=M by ring] at hh
end
end YangMillsRestRotation
