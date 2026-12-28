import Quadrature

/-!
A complete integer test scheme. A table is defined on the axis-parallel grid
of spacing 1/k. Only finitely many entries can be nonzero. For each table one
is free to use a different balanced tuple.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set
open scoped ENNReal

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def boxIndex {d : ℕ} (k : ℕ) (x : V d) (i : Fin d) : ℤ :=
  ⌊(k : ℝ) * x i⌋

noncomputable def boxValue {d : ℕ} (k : ℕ) (a : (Fin d → ℤ) → ℤ) (x : V d) : ℝ :=
  a (boxIndex k x)

theorem boxIndex_finite {d : ℕ} (k : ℕ) {K : Set (V d)} (hc : IsCompact K) :
    (boxIndex k '' K).Finite := by
  classical
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  have hb (i : Fin d) : ∃ R : Set ℤ, R.Finite ∧ ∀ x ∈ K, boxIndex k x i ∈ R := by
    let f (x : V d) := (k : ℝ) * x i
    have hf : Continuous f := continuous_const.mul (EuclideanSpace.proj i).continuous
    obtain ⟨l,_,hl⟩ := hc.exists_isMinOn h hf.continuousOn
    obtain ⟨u,_,hu⟩ := hc.exists_isMaxOn h hf.continuousOn
    exact ⟨Icc ⌊f l⌋ ⌊f u⌋, Set.finite_Icc _ _,
      fun x hx => ⟨Int.floor_mono (hl hx), Int.floor_mono (hu hx)⟩⟩
  choose R hr hb' using hb
  have hR (i : Fin d) : Finite (R i) := hr i
  let p : ((i : Fin d) → R i) → Fin d → ℤ := fun v i => v i
  apply (Set.finite_range p).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => ⟨_,hb' i x hx⟩,rfl⟩

theorem boxValue_integrable {d : ℕ} (k : ℕ) {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsFiniteMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    (a : (Fin d → ℤ) → ℤ) : Integrable (boxValue k a) ν := by
  have hmeas : Measurable (boxIndex (d := d) k) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_const.mul (EuclideanSpace.proj i).continuous.measurable).floor
  have hm : Measurable (boxValue k a) :=
    (measurable_of_countable (fun t => (a t : ℝ))).comp hmeas
  obtain ⟨C,hC⟩ := ((boxIndex_finite k hc).image (fun t => ‖(a t : ℝ)‖)).bddAbove
  apply Integrable.of_bound hm.aestronglyMeasurable C
  filter_upwards [hsupp] with x hx
  exact hC ⟨boxIndex k x, ⟨x,hx,rfl⟩, rfl⟩

private theorem box_dist {d k : ℕ} {δ : ℝ}
    (hk : Real.sqrt d < (k : ℝ)*δ) (x y : V d) (he : boxIndex k x = boxIndex k y) :
    dist x y < δ := by
  have hcoord (i : Fin d) : ‖((k : ℝ) • (x-y)).ofLp i‖ ^ 2 ≤ 1 := by
    have eq : ⌊(k : ℝ)*x i⌋ = ⌊(k : ℝ)*y i⌋ := congrFun he i
    have hy := Int.floor_le ((k : ℝ)*y i)
    have hy' := Int.lt_floor_add_one ((k : ℝ)*y i)
    rw [← eq] at hy hy'
    have hx := Int.floor_le ((k : ℝ)*x i)
    have hx' := Int.lt_floor_add_one ((k : ℝ)*x i)
    change ‖(k : ℝ) * (x i - y i)‖ ^ 2 ≤ 1
    rw [Real.norm_eq_abs, sq_abs, mul_sub]
    nlinarith [mul_nonneg (show 0 ≤ 1-((k : ℝ)*x i - (k : ℝ)*y i) by linarith)
      (show 0 ≤ 1+((k : ℝ)*x i - (k : ℝ)*y i) by linarith)]
  have hb : ‖(k : ℝ) • (x-y)‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hc : ‖(k : ℝ) • (x-y)‖ ≤ Real.sqrt d := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity),
      Real.sqrt_nonneg (d : ℝ), norm_nonneg ((k : ℝ) • (x-y))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ))] at hc
  rw [dist_eq_norm]
  by_contra! hh
  exact hk.not_ge (le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) hc)

theorem approx_by_boxes {d : ℕ} {K : Set (V d)} (hc : IsCompact K)
    (f : V d → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a : (Fin d → ℤ) → ℤ), 0 < k ∧ (Function.support a).Finite ∧
      ∀ x ∈ K, |boxValue k a x / k - f x| < ε := by
  classical
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (Real.sqrt d / δ) (1 / (ε/2)))
  have h₁ : Real.sqrt d < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hk)
  have h₂ : 1 < (k : ℝ) * (ε/2) :=
    (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp ((le_max_right _ _).trans_lt hk)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity : (0 : ℝ) < 1/(ε/2))
    ((le_max_right _ _).trans_lt hk)
  let R := boxIndex k '' K
  have hs (t : R) : ∃ x ∈ K, boxIndex k x = t.val := t.property
  choose p hp hp' using hs
  let a (t : Fin d → ℤ) := if ht : t ∈ R then ⌊(k : ℝ) * f (p ⟨t,ht⟩)⌋ else (0 : ℤ)
  refine ⟨k,a,by exact_mod_cast hk', ?_, ?_⟩
  · apply (boxIndex_finite k hc).subset
    intro t ht
    by_contra h
    exact ht (dif_neg h)
  · intro x hx
    have ht : boxIndex k x ∈ R := ⟨_,hx,rfl⟩
    let t : R := ⟨boxIndex k x,ht⟩
    have hdist := box_dist h₁ (p t) x (hp' t)
    have hnear := hh (p t) (hp t) x hx hdist
    rw [Real.dist_eq] at hnear
    have hfloor : boxValue k a x = (⌊(k : ℝ)*f (p t)⌋ : ℝ) := by
      simp only [boxValue, a, dif_pos ht, t]
    rw [hfloor]
    have hfl := Int.floor_le ((k : ℝ)*f (p t))
    have hlt := Int.lt_floor_add_one ((k : ℝ)*f (p t))
    have H : |(⌊(k : ℝ)*f (p t)⌋ : ℝ) / k - f (p t)| < ε/2 := by
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hk']
        nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hk']
        nlinarith
    exact (abs_sub_le _ (f (p t)) _).trans_lt (by linarith)

#print axioms approx_by_boxes

end OMA.S_finance_convex_body_complete_mixability
