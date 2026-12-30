import PartnerTile

noncomputable section
open MeasureTheory Set
namespace CentralInterval

variable {R : ℝ} {f j : ℝ → ℝ}

theorem partner_line (hR : 0 < R) (hf : Continuous f) (hj : Continuous j) (h : Partners R f j) :
    ∃ a : ℝ, ∀ x ∈ Icc (-R) R, a*x ≤ f x + (mass f R+4*mass j R)/(2*R) := by
  let g := fun x => f x + (mass f R+4*mass j R)/(2*R)
  let A := (fun s => -(g (-s))/s) '' Ioc 0 R
  let B := (fun t => g t/t) '' Ioc 0 R
  have hA : A.Nonempty := ⟨_,R,⟨hR,le_rfl⟩,rfl⟩
  have hB : B.Nonempty := ⟨_,R,⟨hR,le_rfl⟩,rfl⟩
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩ _ ⟨t,⟨ht,ht'⟩,rfl⟩
    rw [div_le_div_iff₀ hs ht]
    unfold g
    linarith only [partner_two_atom hf hj h s t hs ht hs' ht']
  obtain ⟨a,ha,hb⟩ := exists_between_of_forall_le hA hB hab
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨hx,hx'⟩ := hx
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have hm : -g (-(-x))/(-x) ≤ a := ha ⟨-x,⟨by linarith,by linarith⟩,rfl⟩
    rw [neg_neg,div_le_iff₀ (show 0 < -x by linarith)] at hm
    unfold g at hm
    linarith
  · have h0 : 0 ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
    have hm := pstrip hj h (-R) R 0 le_rfl le_rfl (by linarith) h0 (by linarith) (by linarith)
    rw [neg_zero,zero_sub,zero_sub,neg_neg] at hm
    change 0 ≤ mass j R + mass j R + _ at hm
    have hd := ordinary_partners hf hj h hR.le
    rw [mul_zero]
    field_simp
    linarith only [hd,hm]
  · have hm : a ≤ g x/x := hb ⟨x,⟨hp,hx'⟩,rfl⟩
    exact (le_div_iff₀ hp).mp hm

/-- Joint test, with no assumptions on the density of the centred measure. -/
theorem partners_dual (hR : 0 < R) (hf : Continuous f) (hj : Continuous j) (h : Partners R f j)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) :
    0 ≤ (∫ x, f x ∂μ) + μ.real univ * ((mass f R+4*mass j R)/(2*R)) := by
  obtain ⟨a,ha⟩ := partner_line hR hf hj h
  have int (g : ℝ → ℝ) (hg : Continuous g) : Integrable g μ := by
    have hi := hg.continuousOn.integrableOn_compact (isCompact_Icc (a := -R) (b := R)) (μ := μ)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hi : Integrable (fun x => a*x) μ := int _ (by fun_prop)
  have hj : Integrable f μ := int _ hf
  have hcmp := integral_mono_ae hi (hj.add (integrable_const ((mass f R+4*mass j R)/(2*R))))
    (hs.mono fun x hx => ha x hx)
  rw [integral_const_mul a (fun x : ℝ => x),hm,mul_zero] at hcmp
  simp only [Pi.add_apply,integral_add hj (integrable_const _),integral_const,smul_eq_mul] at hcmp
  exact hcmp

theorem improved_reserve (hR : 0 < R) (hf : Continuous f) (h : Triple R f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) (c : ℝ) (hc : 5*μ.real univ ≤ 2*c*R) :
    0 ≤ c*mass f R + ∫ x, f x ∂μ := by
  have hd := partners_dual hR hf hf h μ hs hm
  have hn := (mass_bounds hf h 0 le_rfl hR.le).1
  have hb : μ.real univ * ((mass f R+4*mass f R)/(2*R)) ≤ c * mass f R := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc hn]
  linarith

#print axioms partner_line
#print axioms partners_dual
#print axioms improved_reserve
end CentralInterval
