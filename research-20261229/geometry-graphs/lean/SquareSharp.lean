import SquareUniform

noncomputable section
open Set MeasureTheory
namespace SquareFan

lemma mass_weight :
    tri (fun u _ _ => 2*u) = 2/3 ∧ tri (fun _ v _ => 2*v) = 2/3 := by
  have hu : Reg3 (fun u _ _ => 2*u) := continuous_const.mul continuous_fst
  have hv : Reg3 (fun _ v _ => 2*v) := continuous_const.mul (continuous_fst.comp continuous_snd)
  have hw : Reg3 (fun _ _ w => 2*w) := continuous_const.mul (continuous_snd.comp continuous_snd)
  have h := tri_swap (fun u _ _ => 2*u)
  have k := tri_inv hu
  have hsum : tri (fun u _ _ => 2*u) + tri (fun _ v _ => 2*v) + tri (fun _ _ w => 2*w) = 2 := by
    rw [← tri_add hu hv,← tri_add (f := fun u v _ => 2*u+2*v) (hu.add hv) hw]
    refine Eq.trans ?_ (tri_const 2)
    apply tri_congr
    intro u v w _ _ _ hs
    linarith only [hs]
  constructor <;> linarith only [h,k,hsum]

def diag (x : Plane) := min |x.1+x.2| 2

lemma diag_bound (x : Plane) : ‖diag x‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ diag x from le_min (abs_nonneg _) (by norm_num))]
  exact min_le_right _ _

lemma diag_cont : Continuous diag := by unfold diag; fun_prop
lemma diag_in {x : Plane} (hx : x ∈ Q) : diag x = |x.1+x.2| := by
  apply min_eq_left
  rw [abs_le]
  exact ⟨by linarith only [hx.1.1,hx.2.1],by linarith only [hx.1.2,hx.2.2]⟩

theorem uniform_abs :
    (∫ x, diag x ∂uniformQ) = 2/3 := by
  have hi : Integrable diag uniformQ :=
    (integrable_const (2:ℝ)).mono' diag_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall diag_bound)
  have he := east_in
  have hn := north_in
  have h₁ : T diag 0 east north = 2/3 := by
    refine Eq.trans ?_ mass_weight.1
    apply tri_congr
    intro u v w hu hv hw hs
    unfold face
    rw [diag_in (blend_in zero_in he hn hu hv hw hs)]
    rw [show (blend 0 east north u v w).1+(blend 0 east north u v w).2=2*u by
        simp [blend,east,north]; ring,abs_of_nonneg (by positivity)]
  have h₂ : T diag 0 north (-east) = 2/3 := by
    refine Eq.trans ?_ mass_weight.2
    apply tri_congr
    intro u v w hu hv hw hs
    unfold face
    rw [diag_in (blend_in zero_in hn (Q_neg he) hu hv hw hs)]
    rw [show (blend 0 north (-east) u v w).1+(blend 0 north (-east) u v w).2=2*v by
        simp [blend,east,north]; ring,abs_of_nonneg (by positivity)]
  have h₃ : T diag 0 (-east) (-north) = 2/3 := by
    refine Eq.trans ?_ mass_weight.1
    apply tri_congr
    intro u v w hu hv hw hs
    unfold face
    rw [diag_in (blend_in zero_in (Q_neg he) (Q_neg hn) hu hv hw hs)]
    rw [show (blend 0 (-east) (-north) u v w).1+(blend 0 (-east) (-north) u v w).2= -(2*u) by
        simp [blend,east,north]; ring,abs_neg,abs_of_nonneg (by positivity)]
  have h₄ : T diag 0 (-north) east = 2/3 := by
    refine Eq.trans ?_ mass_weight.2
    apply tri_congr
    intro u v w hu hv hw hs
    unfold face
    rw [diag_in (blend_in zero_in (Q_neg hn) he hu hv hw hs)]
    rw [show (blend 0 (-north) east u v w).1+(blend 0 (-north) east u v w).2= -(2*v) by
        simp [blend,east,north]; ring,abs_neg,abs_of_nonneg (by positivity)]
  rw [uniform_avg diag_cont hi,avg,h₁,h₂,h₃,h₄]
  ring

theorem partners_bound {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (π : Measure Ω) [IsProbabilityMeasure π] (Y : ι → Ω → Plane)
    (hm : ∀ i, Measurable (Y i)) (hu : ∀ i, π.map (Y i) = uniformQ)
    (hq : ∀ᵐ w ∂π, ∀ i, Y i w ∈ Q) (b : ℝ)
    (h : ∀ᵐ w ∂π, b ≤ |(∑ i, Y i w).1 + (∑ i, Y i w).2|) :
    b ≤ (Fintype.card ι:ℝ) * (2/3) := by
  have hi (i : ι) : Integrable (fun w => diag (Y i w)) π :=
    (integrable_const (2:ℝ)).mono'
      (diag_cont.measurable.comp (hm i)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun w => diag_bound _))
  have he (i : ι) : (∫ w, diag (Y i w) ∂π) = 2/3 := by
    rw [← integral_map (hm i).aemeasurable diag_cont.aestronglyMeasurable,hu,uniform_abs]
  have hb : (∫ _ : Ω, b ∂π) ≤ ∫ w, ∑ i, diag (Y i w) ∂π := by
    apply integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
    filter_upwards [h,hq] with w hw hq'
    refine hw.trans ?_
    rw [Prod.fst_sum,Prod.snd_sum,← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => le_of_eq (diag_in (hq' i)).symm
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at hb
  simpa [he] using hb

#print axioms uniform_abs
#print axioms partners_bound
end SquareFan
