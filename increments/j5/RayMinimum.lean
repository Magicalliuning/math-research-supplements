import WeakSplit

/-! One-direction minimax for a compact convex family of Hermitian
forms never negative on both vectors of an orthonormal pair. This is the selection step in
Li–Wang's note 571f2938, proved without eigenvalue differentiation. -/
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.Ray
open U117

variable {I : Type} [Fintype I]

def unitSet (I : Type) [Fintype I] : Set (I → ℂ) := {z | sqLen z = 1}

theorem compact_unit : IsCompact (unitSet I) := by
  have he : unitSet I = (fun x : EuclideanSpace ℂ I => x.ofLp) '' Metric.sphere 0 1 := by
    ext z
    constructor
    · intro h
      refine ⟨WithLp.toLp 2 z,?_,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right]
      change ‖WithLp.toLp 2 z‖^2 = 1 at h
      nlinarith [norm_nonneg (WithLp.toLp 2 z)]
    · rintro ⟨x,hx,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right] at hx
      change ‖x‖^2 = 1
      rw [hx,one_pow]
  rw [he]
  exact (isCompact_sphere _ _).image (by fun_prop)

theorem unit_ne {z : I → ℂ} (hz : z ∈ unitSet I) : z ≠ 0 := by
  rintro rfl
  change sqLen (0 : I → ℂ) = 1 at hz
  simp [sqLen] at hz

theorem energy_scaled (A : SqM I) (z : I → ℂ) (c : ℂ) :
    energy A (c • z) = ‖c‖^2 * energy A z := by
  rw [energy,energy,star_smul,smul_dotProduct,mulVec_smul,dotProduct_smul,
    smul_smul,Complex.star_def,mul_comm (conj c),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,smul_eq_mul,Complex.re_ofReal_mul]

theorem normalize_ne {z : I → ℂ} (hz : z ≠ 0) :
    ∃ u ∈ unitSet I, ∃ c : ℂ, c ≠ 0 ∧ z = c • u := by
  let y := WithLp.toLp 2 z
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr fun h =>
    hz (congrArg (fun t : EuclideanSpace ℂ I => t.ofLp) h)
  let r := (‖y‖ : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨r⁻¹ • z,?_,r,hr,(smul_inv_smul₀ hr z).symm⟩
  change sqLen _ = 1
  rw [sqLen_sum]
  simp only [Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum,← sqLen_sum]
  change ‖r⁻¹‖^2 * ‖y‖^2 = _
  rw [norm_inv,show ‖r‖ = ‖y‖ by simp [r],inv_pow,inv_mul_cancel₀ (sq_pos_of_pos hp).ne']

theorem joint_cont : Continuous (fun p : SqM I × (I → ℂ) => energy p.1 p.2) := by
  simp only [energy,dotProduct,mulVec]
  fun_prop

theorem energy_cont (A : SqM I) : Continuous (energy A) :=
  joint_cont.comp (continuous_const.prodMk continuous_id)

def Floor (A : SqM I) (r : ℝ) : Prop := ∀ z ∈ unitSet I, r ≤ energy A z

theorem maximum {K : Set (SqM I)} (hk : IsCompact K) (hne : K.Nonempty)
    (u : I → ℂ) (hu : u ∈ unitSet I) :
    ∃ A ∈ K, ∃ r : ℝ, Floor A r ∧ ∀ B ∈ K, ∀ s : ℝ, Floor B s → s ≤ r := by
  obtain ⟨M,hm⟩ := hne
  obtain ⟨z,hz,hmin⟩ := compact_unit.exists_isMinOn ⟨u,hu⟩ (energy_cont M).continuousOn
  have hcont : Continuous (fun A : SqM I => energy A u) :=
    joint_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hb,hmax⟩ := hk.exists_isMaxOn ⟨M,hm⟩ hcont.continuousOn
  let S := (K ×ˢ Icc (energy M z) (energy B u)) ∩ {p | Floor p.1 p.2}
  have hs : IsCompact S := by
    apply (hk.prod isCompact_Icc).inter_right
    simp only [Floor,ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_snd (joint_cont.comp (continuous_fst.prodMk continuous_const))
  have he : (M,energy M z) ∈ S :=
    ⟨⟨hm,le_rfl,(hmin hu).trans (hmax hm)⟩,fun _ h => hmin h⟩
  obtain ⟨⟨A,r⟩,⟨⟨ha,hl,_⟩,hf⟩,hr⟩ := hs.exists_isMaxOn ⟨_,he⟩ continuous_snd.continuousOn
  refine ⟨A,ha,r,hf,fun T ht s hts => ?_⟩
  rcases le_total s (energy M z) with h|h
  · exact h.trans hl
  exact hr (show (T,s) ∈ S from ⟨⟨ht,h,(hts u hu).trans (hmax ht)⟩,hts⟩)

#print axioms compact_unit
#print axioms normalize_ne
#print axioms maximum
end Qutrit.Ray
