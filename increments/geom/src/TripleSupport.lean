import ShiftedFace

/-! A support test for the extra requirement that the three points
fit inside homothetic copies with total scale at most two. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Radial

variable {d : ℕ} {K : Set (Vec d)} {b : Vec d}

/-- The origin is the common homothety centre. -/
def Fits (K : Set (Vec d)) (x : Fin 3 → Vec d) : Prop :=
  ∃ r : Vec 3, (∀ i, r i ∈ Icc (0:ℝ) 1 ∧ ∃ u ∈ K, x i = r i • u) ∧
    ∑ i, r i ≤ 2

def RadialTriple (K : Set (Vec d)) (b : Vec d) : Prop :=
  ∃ π : Measure (Fin 3 → Vec d), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = uniform volume K) ∧
    ∀ᵐ x ∂π, (∑ i, x i) = b ∧ Fits K x

def Partners (K : Set (Vec d)) (b x : Vec d) : Prop :=
  ∃ r ∈ Icc (0:ℝ) 1, ∃ u ∈ K, ∃ v ∈ K, x = r • u ∧ b-x = (2-r) • v

lemma partners_closed (hk : IsCompact K) (b : Vec d) : IsClosed {x | Partners K b x} := by
  let A : Set (ℝ × Vec d × Vec d) := (Icc (0:ℝ) 1 ×ˢ K ×ˢ K) ∩
    {z | b-z.1 • z.2.1 = (2-z.1) • z.2.2}
  have hc : IsCompact A := (isCompact_Icc.prod (hk.prod hk)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  have he : {x | Partners K b x} = (fun z : ℝ × Vec d × Vec d => z.1 • z.2.1) '' A := by
    ext x
    constructor
    · rintro ⟨r,hr,u,hu,v,hv,rfl,h⟩
      exact ⟨(r,u,v),⟨⟨hr,hu,hv⟩,h⟩,rfl⟩
    · rintro ⟨⟨r,u,v⟩,⟨⟨hr,hu,hv⟩,h⟩,rfl⟩
      exact ⟨r,hr,u,hu,v,hv,rfl,h⟩
  rw [he]
  exact (hc.image (by fun_prop)).isClosed

lemma Fits.partners (hv : Convex ℝ K) (h0 : (0:Vec d) ∈ K)
    {x : Fin 3 → Vec d} (hx : Fits K x) (hb : ∑ i, x i = b) :
    Partners K b (x 0) := by
  obtain ⟨r,hr,hs⟩ := hx
  obtain ⟨u,hu,hx0⟩ := (hr 0).2
  obtain ⟨v,hv',hx1⟩ := (hr 1).2
  obtain ⟨z,hz,hx2⟩ := (hr 2).2
  rw [Fin.sum_univ_three] at hs hb
  have hpos : 0 < 2-r 0 := by linarith [(hr 0).1.2]
  let t := 2-r 0
  let a : Vec 3 := ![(t-r 1-r 2)/t,r 1/t,r 2/t]
  let y : Fin 3 → Vec d := ![0,v,z]
  have hy (i : Fin 3) : y i ∈ K := by fin_cases i; exact h0; exact hv'; exact hz
  have hn (i : Fin 3) : 0 ≤ a i := by
    have ht : 0 < t := hpos
    fin_cases i
    · exact div_nonneg (show 0 ≤ t-r 1-r 2 by unfold t; linarith) ht.le
    · exact div_nonneg (hr 1).1.1 ht.le
    · exact div_nonneg (hr 2).1.1 ht.le
  have he : ∑ i, a i = 1 := by
    rw [Fin.sum_univ_three]
    change (t-r 1-r 2)/t + r 1/t + r 2/t = 1
    rw [← add_div,← add_div,show t - r 1 - r 2 + r 1 + r 2 = t by ring,
      div_self (show t ≠ 0 from hpos.ne')]
  refine ⟨r 0,(hr 0).1,u,hu,_,hv.sum_mem (fun i _ => hn i) he (fun i _ => hy i),hx0,?_⟩
  rw [Fin.sum_univ_three]
  change b - x 0 = t • (((t-r 1-r 2)/t) • (0:Vec d) + (r 1/t) • v + (r 2/t) • z)
  have ht : t ≠ 0 := hpos.ne'
  rw [smul_zero,zero_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht,
    mul_div_cancel₀ _ ht,← hx1,← hx2,← hb]
  abel

lemma full_support (h : Body K) {C : Set (Vec d)} (hc : IsClosed C)
    (ha : ∀ᵐ x ∂uniform volume K, x ∈ C) : K ⊆ C := by
  rw [ae_iff,uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' h.1.measurableSet]
    at ha
  have hz := (mul_eq_zero.mp ha).resolve_left (ENNReal.inv_ne_zero.mpr h.1.measure_lt_top.ne)
  apply closed_support h hc
  rwa [sdiff_eq,inter_comm]

lemma RadialTriple.partners (h : RadialTriple K b) (hk : Body K) (h0 : (0:Vec d) ∈ K) :
    ∀ x ∈ K, Partners K b x := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  have hc := partners_closed hk.1 b
  have ha : ∀ᵐ x ∂uniform volume K, x ∈ {x | Partners K b x} := by
    rw [← hm 0]
    apply (ae_map_iff (measurable_pi_apply (0:Fin 3)).aemeasurable hc.measurableSet).mpr
    exact hs.mono fun _ hx => hx.2.partners hk.2.1 h0 hx.1
  exact fun _ hx => full_support hk hc ha hx

lemma body_int (hk : Body K) : Integrable (fun x => x) (uniform volume K) := by
  have := hk.prob volume
  have hi := continuous_id.continuousOn.integrableOn_compact hk.1
    (μ := uniform volume K)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (hk.support volume)] at hi

lemma RadialTriple.mean_eq (h : RadialTriple K b) (hk : Body K) :
    (3:ℝ) • (∫ x, x ∂uniform volume K) = b := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  have hi (i : Fin 3) : Integrable (fun x => x i) π := by
    have hi := body_int hk
    rw [← hm i] at hi
    exact hi.comp_measurable (measurable_pi_apply i)
  have ht (i : Fin 3) : (∫ x, x i ∂π) = ∫ y, y ∂uniform volume K := by
    rw [← hm i]
    exact (integral_map (μ := π) (φ := fun x => x i) (f := fun y : Vec d => y)
      (measurable_pi_apply i).aemeasurable
      (show Continuous (fun y : Vec d => y) from continuous_id).aestronglyMeasurable).symm
  have he : (∫ x, ∑ i, x i ∂π) = ∫ _x, b ∂π :=
    integral_congr_ae (hs.mono fun _ hx => hx.1)
  rw [integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul] at he
  simpa only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_ofNat] using he

lemma fits_closed (hk : IsCompact K) : IsClosed {x : Fin 3 → Vec d | Fits K x} := by
  let C := (Icc (0:Vec 3) 1) ∩ {r | ∑ i, r i ≤ 2}
  have hc : IsCompact C := isCompact_Icc.inter_right
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let D := {y : Fin 3 → Vec d | ∀ i, y i ∈ K}
  have hd : IsCompact D := isCompact_pi_infinite (fun _ => hk)
  let G (p : Vec 3 × (Fin 3 → Vec d)) := fun i => p.1 i • p.2 i
  have hG : Continuous G := by unfold G; fun_prop
  have he : {x : Fin 3 → Vec d | Fits K x} = G '' (C ×ˢ D) := by
    ext x
    constructor
    · rintro ⟨r,hr,hs⟩
      choose u hu hxu using fun i => (hr i).2
      exact ⟨(r,u),⟨⟨⟨fun i => (hr i).1.1,fun i => (hr i).1.2⟩,hs⟩,hu⟩,(funext hxu).symm⟩
    · rintro ⟨⟨r,u⟩,⟨⟨⟨hr,hr'⟩,h⟩,hu⟩,rfl⟩
      exact ⟨r,fun i => ⟨⟨hr i,hr' i⟩,u i,hu i,rfl⟩,h⟩
  rw [he]
  exact ((hc.prod hd).image hG).isClosed

lemma RadialTriple.image (h : RadialTriple K b) (hk : Body K) (e : Vec d ≃L[ℝ] Vec d) :
    RadialTriple (e '' K) (e b) := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  let F (x : Fin 3 → Vec d) := fun i => e (x i)
  have hf : Measurable F := measurable_pi_lambda _ fun i =>
    e.continuous.measurable.comp (measurable_pi_apply i)
  have hfit : ∀ᵐ x ∂π, (∑ i, F x i) = e b ∧ Fits (e '' K) (F x) := by
    filter_upwards [hs] with x hx
    obtain ⟨hs',r,hr,he⟩ := hx
    refine ⟨by rw [← hs',map_sum],r,fun i => ?_,he⟩
    obtain ⟨hu,y,hy,hy'⟩ := hr i
    exact ⟨hu,_,mem_image_of_mem e hy,by simp [F,hy']⟩
  refine ⟨π.map F,Measure.isProbabilityMeasure_map hf.aemeasurable,fun i => ?_,?_⟩
  · rw [← uniform_image hk volume volume e,← hm i,Measure.map_map (measurable_pi_apply _) hf,
      Measure.map_map e.continuous.measurable (measurable_pi_apply i)]
    rfl
  · have hc := (isClosed_eq (continuous_finsetSum Finset.univ
      (fun (i : Fin 3) _ => continuous_apply (A := fun _ => Vec d) i))
      (continuous_const (y := e b))).inter (fits_closed (hk.1.image e.continuous))
    exact (ae_map_iff hf.aemeasurable hc.measurableSet).mpr hfit

end Wang.Radial
