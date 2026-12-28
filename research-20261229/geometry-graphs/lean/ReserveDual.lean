import CentralInterval

noncomputable section
open MeasureTheory Set
namespace CentralInterval

variable {R : ℝ} {f : ℝ → ℝ}

private lemma fit (hR : 0 < R) {L : ℝ} (hl : 0 < L) (hr : L ≤ 2*R) :
    ∃ k : ℕ, 0 < (k:ℝ) ∧ R ≤ k * L ∧ k * L ≤ 2*R := by
  let k := ⌊2*R/L⌋₊
  have hlo : (k:ℝ)*L ≤ 2*R := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hhi : 2*R < ((k:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  have hk : 0 < (k:ℝ) := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hl.le]
  have hp : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk)
  have hp' : (1 : ℝ) ≤ k := by exact_mod_cast hp
  exact ⟨k,hk,by nlinarith [mul_le_mul_of_nonneg_right hp' hl.le],hlo⟩

theorem two_atom (hf : Continuous f) (h : Triple R f)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ R) (ht' : t ≤ R) :
    0 ≤ s*(f t+4*mass f R/R)+t*(f (-s)+4*mass f R/R) := by
  have hR : 0 < R := hs.trans_le hs'
  obtain ⟨k,hk,hl,hr⟩ := fit hR (L := s+t) (by linarith) (by linarith)
  let T := k*(s+t)/2
  have pl : 0 ≤ T := by unfold T; linarith
  have pr : T ≤ R := by unfold T; linarith
  have e : -T+k*(s+t) = T := by unfold T; ring
  have htt := tiles hf h s t (-T) hs.le ht.le hs' ht' (by linarith) k (by linarith)
  rw [e,neg_neg] at htt
  obtain ⟨ha,hb⟩ := mass_bounds hf h T pl pr
  change 0 ≤ mass f T + mass f T + _ at htt
  have hc : 0 ≤ k*(s*f t+t*f (-s))+4*mass f R := by linarith
  apply nonneg_of_mul_nonneg_right _ hk
  field_simp
  linarith only [mul_nonneg hc hR.le, mul_le_mul_of_nonneg_right hl ha]

/-- A single affine lower support after adding a uniform budget. -/
theorem support_line (hR : 0 < R) (hf : Continuous f) (h : Triple R f) :
    ∃ a : ℝ, ∀ x ∈ Icc (-R) R, a*x ≤ f x + 4*mass f R/R := by
  let g := fun x => f x + 4*mass f R/R
  let A := (fun s => -(g (-s))/s) '' Ioc 0 R
  let B := (fun t => g t/t) '' Ioc 0 R
  have hA : A.Nonempty := ⟨_,R,⟨hR,le_rfl⟩,rfl⟩
  have hB : B.Nonempty := ⟨_,R,⟨hR,le_rfl⟩,rfl⟩
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩ _ ⟨t,⟨ht,ht'⟩,rfl⟩
    rw [div_le_div_iff₀ hs ht]
    unfold g
    linarith only [two_atom hf h s t hs ht hs' ht']
  obtain ⟨a,ha,hb⟩ := exists_between_of_forall_le hA hB hab
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨hx,hx'⟩ := hx
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have hm : -g (-(-x))/(-x) ≤ a := ha ⟨-x,⟨by linarith,by linarith⟩,rfl⟩
    rw [neg_neg,div_le_iff₀ (show 0 < -x by linarith)] at hm
    unfold g at hm
    linarith
  · have h0 : 0 ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
    have hm := (mass_bounds hf h 0 le_rfl hR.le).1
    have hp : 0 ≤ 4*mass f R/R := by positivity
    linarith [h _ h0 _ h0 _ h0 (by ring)]
  · have hm : a ≤ g x/x := hb ⟨x,⟨hp,hx'⟩,rfl⟩
    exact (le_div_iff₀ hp).mp hm

/-- Integral dual inequality. The remainder may be an arbitrary finite measure. -/
theorem reserve (hR : 0 < R) (hf : Continuous f) (h : Triple R f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) (c : ℝ) (hc : 4 * μ.real univ ≤ c * R) :
    0 ≤ c*mass f R + ∫ x, f x ∂μ := by
  obtain ⟨a,ha⟩ := support_line hR hf h
  have int (g : ℝ → ℝ) (hg : Continuous g) : Integrable g μ := by
    have hi := hg.continuousOn.integrableOn_compact (isCompact_Icc (a := -R) (b := R)) (μ := μ)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hi : Integrable (fun x => a*x) μ := int _ (by fun_prop)
  have hj : Integrable f μ := int _ hf
  have hcmp := integral_mono_ae hi (hj.add (integrable_const (4*mass f R/R)))
    (hs.mono fun x hx => ha x hx)
  rw [integral_const_mul a (fun x : ℝ => x),hm,mul_zero] at hcmp
  simp only [Pi.add_apply,integral_add hj (integrable_const _),integral_const,smul_eq_mul] at hcmp
  have hn := (mass_bounds hf h 0 le_rfl hR.le).1
  have hb : μ.real univ * (4*mass f R/R) ≤ c * mass f R := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc hn]
  linarith

#print axioms two_atom
#print axioms support_line
#print axioms reserve
end CentralInterval
