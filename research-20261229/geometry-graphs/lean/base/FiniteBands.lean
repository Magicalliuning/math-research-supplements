import GridWitness

/-!
A finite relaxation complete over all resolutions. The labels remember the
test value and a separately rounded position. The band test imposes no
constraint quantifying over balanced tuples of points of the body.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set Filter Topology

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def cellLabel {d : ℕ} (k l : ℕ) (a : (Fin d → ℤ) → ℤ) (x : V d) :
    ℤ × (Fin d → ℤ) := (a (boxIndex k x),boxIndex l x)

theorem cellLabel_finite {d : ℕ} (k l : ℕ) (a : (Fin d → ℤ) → ℤ)
    {K : Set (V d)} (hc : IsCompact K) : (cellLabel k l a '' K).Finite := by
  apply (((boxIndex_finite k hc).image a).prod (boxIndex_finite l hc)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,⟨x,hx,rfl⟩⟩

def fitsBand {d n : ℕ} (l : ℕ) (s : V d) (z : Fin n → ℤ × (Fin d → ℤ)) : Prop :=
  ∀ j : Fin d, (∑ i, ((z i).2 j : ℝ)) ≤ (l : ℝ) * s j ∧
    (l : ℝ) * s j ≤ (∑ i, ((z i).2 j : ℝ)) + n

private theorem natural_band {d n : ℕ} (k l : ℕ) (a : (Fin d → ℤ) → ℤ) (x : Fin n → V d) :
    fitsBand l (∑ i, x i) (fun i => cellLabel k l a (x i)) := by
  intro j
  have he : (∑ i, x i).ofLp j = ∑ i, x i j :=
    map_sum (EuclideanSpace.proj j) x Finset.univ
  rw [he, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Int.floor_le _
  · have h (i : Fin n) : (l : ℝ) * x i j ≤ ((cellLabel k l a (x i)).2 j : ℝ) + 1 :=
      (Int.lt_floor_add_one _).le
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def BandCriterion {d : ℕ} (n : ℕ) (K : Set (V d)) (ν : Measure (V d)) : Prop :=
  ∀ (k : ℕ) (a : (Fin d → ℤ) → ℤ), 0 < k → (Function.support a).Finite →
    ∀ l : ℕ, 0 < l → ∃ z : Fin n → ℤ × (Fin d → ℤ),
      (∀ i, z i ∈ cellLabel k l a '' K) ∧ fitsBand l (n • ∫ y, y ∂ν) z ∧
        (∑ i, ((z i).1 : ℝ)) ≤ (n : ℝ) * ∫ y, boxValue k a y ∂ν

theorem grid_to_band {d n : ℕ} {K : Set (V d)} {ν : Measure (V d)}
    (h : GridCriterion n K ν) : BandCriterion n K ν := by
  intro k a hk ha l _
  obtain ⟨x,hx,hh⟩ := h k a hk ha
  refine ⟨fun i => cellLabel k l a (x i),fun i => ⟨_,hx.1 i,rfl⟩,?_,hh⟩
  rw [← hx.2]
  exact natural_band _ _ _ _

private theorem compact_band {d n : ℕ} {K : Set (V d)} (hc : IsCompact K)
    {ν : Measure (V d)} (h : BandCriterion n K ν) (k : ℕ) (a : (Fin d → ℤ) → ℤ)
    (hk : 0 < k) (ha : (Function.support a).Finite)
    (F : (Fin n → V d) → ℝ) (hf : Continuous F) {b : ℝ}
    (hb : ∀ x : Fin n → V d, (∀ i, x i ∈ K) →
      (∑ i, boxValue k a (x i)) ≤ (n : ℝ) * (∫ y, boxValue k a y ∂ν) → F x ≤ b) :
    ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν), F x ≤ b := by
  classical
  let s := n • ∫ y, y ∂ν
  let H := {x : Fin n → V d | (∀ i, x i ∈ K) ∧ F x ≤ b}
  have hh : IsCompact H := (isCompact_pi_infinite (fun _ : Fin n => hc)).inter_right
    (isClosed_le hf continuous_const)
  let G (x : Fin n → V d) := ∑ j : Fin d, |(∑ i, x i).ofLp j - s j|
  have hg : Continuous G := by
    unfold G
    apply continuous_finsetSum
    intro j _
    exact (((EuclideanSpace.proj j).continuous.comp
      (by fun_prop : Continuous (fun x : Fin n → V d => ∑ i, x i))).sub continuous_const).abs
  have hw (l : ℕ) (hl : 0 < l) : ∃ x ∈ H, (l : ℝ) * G x ≤ (d : ℝ)*n := by
    obtain ⟨z,hz,hfit,hcst⟩ := h k a hk ha l hl
    choose x hx hx' using hz
    have he : (fun i => cellLabel k l a (x i)) = z := funext hx'
    rw [← he] at hcst hfit
    refine ⟨x,⟨hx,hb x hx hcst⟩,?_⟩
    have hfit' := natural_band k l a x
    have ht (j : Fin d) : (l : ℝ)*|(∑ i, x i).ofLp j - s j| ≤ n := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l), ← abs_mul, mul_sub, abs_le]
      specialize hfit j
      change _ ≤ (l : ℝ)*s j ∧ (l : ℝ)*s j ≤ _ at hfit
      constructor <;> linarith [(hfit' j).1,(hfit' j).2,hfit.1,hfit.2]
    unfold G
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
  obtain ⟨x,hx,_⟩ := hw 1 one_pos
  obtain ⟨y,hy,hm⟩ := hh.exists_isMinOn ⟨x,hx⟩ hg.continuousOn
  have h0 : G y ≤ 0 := by
    by_contra! hp
    obtain ⟨l,hl⟩ := exists_nat_gt ((d : ℝ)*n / G y)
    have hl' : 0 < (l : ℝ) := lt_of_le_of_lt (by positivity) hl
    obtain ⟨w,hw',ht⟩ := hw l (by exact_mod_cast hl')
    exact (not_le.mpr ((div_lt_iff₀ hp).mp hl))
      ((mul_le_mul_of_nonneg_left (hm hw') hl'.le).trans ht)
  refine ⟨y,⟨hy.1,?_⟩,hy.2⟩
  change (∑ i, y i) = s
  ext j
  have ht : |(∑ i, y i).ofLp j - s j| ≤ G y :=
    Finset.single_le_sum (f := fun t => |(∑ i, y i).ofLp t - s t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ht.trans h0))

private theorem approx_scalar_band {d n : ℕ} {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    (h : BandCriterion n K ν) (f : BoundedContinuousFunction (V d) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν), ∑ i, f (x i) ≤
      (n : ℝ) * (∫ y, f y ∂ν) + 2*n*ε := by
  obtain ⟨k,a,hk,ha,hclose⟩ := approx_by_boxes hc f f.continuous hε
  apply compact_band hc h k a hk ha (fun x => ∑ i, f (x i))
    (continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i))
  intro x hx hv
  let t (x : V d) := boxValue k a x / k
  have hi : Integrable t ν := (boxValue_integrable k hc ν hsupp a).div_const _
  have h₁ : (∑ i, f (x i)) ≤ (∑ i, t (x i)) + (n : ℝ)*ε := by
    have he (i : Fin n) : f (x i) ≤ t (x i)+ε := by
      have h₂ : |t (x i)-f (x i)| < ε := hclose _ (hx i)
      linarith [(abs_lt.mp h₂).1]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum
        (s := Finset.univ) (fun i _ => he i)
  have h₂ : (∑ i, t (x i)) ≤ (n : ℝ) * ∫ y, t y ∂ν := by
    simp only [t, integral_div, ← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv (by positivity)
  have h₃ : (∫ y, t y ∂ν) ≤ (∫ y, f y ∂ν)+ε := by
    have hb : ∀ᵐ y ∂ν, t y ≤ f y+ε := by
      filter_upwards [hsupp] with y hy
      have h₂ : |t y-f y| < ε := hclose y hy
      linarith [(abs_lt.mp h₂).2]
    have h' := integral_mono_ae hi ((f.integrable ν).add (integrable_const ε)) hb
    change (∫ y, t y ∂ν) ≤ (∫ y, f y + ε ∂ν) at h'
    simpa only [integral_add (f.integrable ν) (integrable_const ε), integral_const, probReal_univ,
      one_smul] using h'
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n)]

theorem mix_iff_band {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K) :
    CompletelyMixable n ν ↔ BandCriterion n K ν := by
  constructor
  · exact fun h => grid_to_band ((mix_iff_grid hn hc ν hsupp).mp h)
  · intro h
    apply mix_of_scalar hn hc ν (n • ∫ y, y ∂ν)
    intro f
    let H := fixedSum n K (n • ∫ y, y ∂ν)
    let F (x : Fin n → V d) := ∑ i, f (x i)
    let b := (n : ℝ) * ∫ y, f y ∂ν
    have hF : Continuous F := continuous_finsetSum _ fun i _ =>
      f.continuous.comp (continuous_apply i)
    have hC : IsCompact H := fixedSum_compact hc _
    have hN : H.Nonempty := by
      obtain ⟨x,hx,_⟩ := approx_scalar_band hc ν hsupp h f (ε := 1) zero_lt_one
      exact ⟨x,hx⟩
    obtain ⟨x,hx,hm⟩ := hC.exists_isMinOn hN hF.continuousOn
    refine ⟨x,hx,?_⟩
    change F x ≤ b
    by_contra! hb
    let ε : ℝ := (F x - b) / (4*n)
    have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
    obtain ⟨y,hy,hv⟩ := approx_scalar_band hc ν hsupp h f hε
    have hw : F x ≤ b + 2*(n : ℝ)*ε := (hm hy).trans hv
    have he : 4*(n : ℝ)*ε = F x - b :=
      mul_div_cancel₀ _ (by positivity : 4*(n : ℝ) ≠ 0)
    linarith

#print axioms cellLabel_finite
#print axioms mix_iff_band

end OMA.S_finance_convex_body_complete_mixability
