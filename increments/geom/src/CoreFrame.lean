import RadialCore

/-! If the prescribed triple sum falls outside the planar body,
the reflected intersection is strictly separated from the origin.
Its two extreme directions give a linear normalization. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {K : Set (Vec 2)} {b : Vec 2}

lemma ratio_extremes (h : RadialTriple K b) (hk : Body K) (h0 : (0:Vec 2) ∈ K)
    (L : Vec 2 →L[ℝ] ℝ) (hl : ∀ x ∈ core K b, 0 < L x) :
    ∃ (j : Fin 2) (p q : Vec 2), p ∈ core K b ∧ q ∈ core K b ∧
      p j / L p < q j / L q ∧
      ∀ x ∈ core K b, p j / L p ≤ x j / L x ∧ x j / L x ≤ q j / L q := by
  have hker : L.toLinearMap.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Vec])
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv0 : L v = 0 := hv
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hv' (funext he)
  have hh : ContinuousOn (fun x => x j / L x) (core K b) :=
    (continuous_apply j).continuousOn.div L.continuous.continuousOn
      (fun x hx => (hl x hx).ne')
  have hne := h.core_ne hk h0 (by decide)
  obtain ⟨p,hp,hmin⟩ := (core_compact hk.1 b).exists_isMinOn hne hh
  obtain ⟨q,hq,hmax⟩ := (core_compact hk.1 b).exists_isMaxOn hne hh
  refine ⟨j,p,q,hp,hq,?_,fun _ hx => ⟨hmin hx,hmax hx⟩⟩
  by_contra! he
  let a := p j / L p
  have hxy (y : Vec 2) (hy : y ∈ core K b) : y j = a * L y :=
    (div_eq_iff (hl y hy).ne').mp ((le_trans (hmax hy) he).antisymm (hmin hy))
  have heq : (LinearMap.proj j : Vec 2 →ₗ[ℝ] ℝ) = a • L.toLinearMap := by
    apply LinearMap.ext_on (body_span hk)
    intro x hx
    change x j = a * L x
    by_cases hx' : x = 0
    · simp [hx']
    obtain ⟨r,_,y,hy,rfl⟩ := h.ray hk h0 hx hx'
    rw [Pi.smul_apply,smul_eq_mul,map_smul,smul_eq_mul,hxy y hy]
    ring
  have he' : v j = a * L v := LinearMap.congr_fun heq v
  exact hj (by rw [he',hv0,mul_zero])

lemma pair_frame (L : Vec 2 →L[ℝ] ℝ) (j : Fin 2) (p q : Vec 2)
    (hp : 0 < L p) (hq : 0 < L q) (hlt : p j / L p < q j / L q) :
    ∃ e : Vec 2 ≃L[ℝ] Vec 2, e p = Pi.single 0 1 ∧ e q = Pi.single 1 1 ∧
      ∀ x : Vec 2, 0 < L x → p j / L p ≤ x j / L x → x j / L x ≤ q j / L q →
        0 ≤ e x := by
  let a := p j / L p
  let c := q j / L q
  have hd : 0 < c-a := sub_pos.mpr hlt
  let A : Vec 2 →ₗ[ℝ] ℝ :=
    ((c-a)*L p)⁻¹ • (c • L.toLinearMap - LinearMap.proj j)
  let B : Vec 2 →ₗ[ℝ] ℝ :=
    ((c-a)*L q)⁻¹ • (LinearMap.proj j - a • L.toLinearMap)
  let e : Vec 2 →ₗ[ℝ] Vec 2 := LinearMap.pi ![A,B]
  have e0 (x : Vec 2) : e x 0 = ((c-a)*L p)⁻¹ * (c*L x - x j) := rfl
  have e1 (x : Vec 2) : e x 1 = ((c-a)*L q)⁻¹ * (x j - a*L x) := rfl
  have hpa : p j = a*L p := (div_eq_iff hp.ne').mp rfl
  have hqc : q j = c*L q := (div_eq_iff hq.ne').mp rfl
  have ep : e p = Pi.single 0 1 := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [e0,Pi.single_eq_same,show c*L p - p j = (c-a)*L p by linarith,
        inv_mul_cancel₀ (mul_pos hd hp).ne']
    · rw [e1,Pi.single_eq_of_ne (by decide),hpa,sub_self,mul_zero]
  have eq : e q = Pi.single 1 1 := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [e0,Pi.single_eq_of_ne (by decide),hqc,sub_self,mul_zero]
    · rw [e1,Pi.single_eq_same,show q j - a*L q = (c-a)*L q by linarith,
        inv_mul_cancel₀ (mul_pos hd hq).ne']
  have hs : Function.Surjective e := by
    intro z
    refine ⟨z 0 • p + z 1 • q,?_⟩
    rw [map_add,map_smul,map_smul,ep,eq]
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  let E := (LinearEquiv.ofBijective e ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
    ).toContinuousLinearEquiv
  refine ⟨E,ep,eq,fun x hx h₁ h₂ => ?_⟩
  change 0 ≤ e x
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [Pi.zero_apply,e0]
    exact mul_nonneg (inv_nonneg.mpr (mul_pos hd hp).le) (sub_nonneg.mpr
      ((div_le_iff₀ hx).mp h₂))
  · rw [Pi.zero_apply,e1]
    exact mul_nonneg (inv_nonneg.mpr (mul_pos hd hq).le) (sub_nonneg.mpr
      ((le_div_iff₀ hx).mp h₁))

theorem RadialTriple.frame (h : RadialTriple K b) (hk : Body K)
    (h0 : (0:Vec 2) ∈ K) (hb : b ∉ K) :
    ∃ e : Vec 2 ≃L[ℝ] Vec 2, Orthant (e '' K) ∧
      ∀ i, e b - Pi.single i 1 ∈ e '' K := by
  obtain ⟨F,a,hb',ha⟩ := geometric_hahn_banach_point_closed hk.2.1 hk.1.isClosed hb
  let L := -F
  have hl (x) (hx : x ∈ core K b) : 0 < L x := by
    have hh := ha (b-x) hx.2
    rw [map_sub] at hh
    change 0 < -F x
    linarith
  obtain ⟨j,p,q,hp,hq,hlt,he⟩ := ratio_extremes h hk h0 L hl
  obtain ⟨e,ep,eq,hpos⟩ := pair_frame L j p q (hl p hp) (hl q hq) hlt
  have hn (x) (hx : x ∈ core K b) : 0 ≤ e x :=
    hpos x (hl x hx) (he x hx).1 (he x hx).2
  have hk' := hk.image e
  have hu : ∀ i : Fin 2, (Pi.single i 1 : Vec 2) ∈ e '' K := by
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨p,hp.1,ep⟩
    · exact ⟨q,hq.1,eq⟩
  refine ⟨e,⟨hk'.1,hk'.2.1,?_,base_subset hk'.2.1 ⟨0,h0,map_zero e⟩ hu⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_cases hx' : x = 0
    · simp [hx']
    obtain ⟨r,hr,y,hy,rfl⟩ := h.ray hk h0 hx hx'
    rw [map_smul]
    exact smul_nonneg hr.1 (hn y hy)
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨b-p,hp.2,by rw [map_sub,ep]⟩
    · exact ⟨b-q,hq.2,by rw [map_sub,eq]⟩

end Wang.Radial
