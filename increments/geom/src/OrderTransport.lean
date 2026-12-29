import AngularOrder
import Mathlib.Tactic.FinCases

/-! A compact form of monotone transport for coordinate order.
Turn the two potentials in the dual problem into a single bounded
increasing Lipschitz function using a penalty for violated coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {d : ℕ}

def violation (x y : Vec d) := ∑ j, min 1 (max 0 (x j - y j))

lemma violation_mem (x y : Vec d) : violation x y ∈ Icc (0:ℝ) d := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _)
  · simpa [Finset.sum_const,violation] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        min_le_left (1:ℝ) (max 0 (x j - y j)))

lemma violation_zero (x y : Vec d) : violation x y = 0 ↔ x ≤ y := by
  rw [violation,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    le_min zero_le_one (le_max_left _ _))]
  simp [min_eq_iff,Pi.le_def]
  exact ⟨fun h i => (h i).1,fun h i => ⟨h i,by linarith [h i]⟩⟩

lemma violation_dist (x y z : Vec d) :
    violation x z - violation x y ≤ (d:ℝ) * dist y z := by
  unfold violation
  rw [← Finset.sum_sub_distrib]
  have h (j : Fin d) :
      min 1 (max 0 (x j-z j)) - min 1 (max 0 (x j-y j)) ≤ dist y z := by
    have he := dist_le_pi_dist y z j
    rw [Real.dist_eq] at he
    have h₁ := (le_abs_self _).trans he
    have h₂ := dist_nonneg (x := y) (y := z)
    simp only [min_def,max_def]
    split_ifs <;> linarith
  simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

lemma violation_anti (x : Vec d) : Antitone (violation x) := by
  intro y z hy
  exact Finset.sum_le_sum fun j _ => min_le_min le_rfl
    (max_le_max le_rfl (sub_le_sub_left (hy j) _))

lemma Rate.cont {X : Type} [MetricSpace X] {f : X → ℝ} {L : ℝ}
    (hf : Rate f L) (hl : 0 ≤ L) : Continuous f := by
  apply LipschitzWith.continuous (K := ⟨L,hl⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨hf x y,(hf y x).trans_eq (by rw [dist_comm]; rfl)⟩

variable {A B : Set (Vec d)}

lemma penalize (ha : IsCompact A) (hb : IsCompact B)
    (a b : Test (Vec d)) (s : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y → s < a x + b y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A, ∀ y ∈ B, s < a x + b y + M * violation x y := by
  let C := (A ×ˢ B) ∩ {p | a p.1 + b p.2 ≤ s}
  have hc : IsCompact C := (ha.prod hb).inter_right (isClosed_le
    ((a.continuous.comp continuous_fst).add (b.continuous.comp continuous_snd)) continuous_const)
  rcases C.eq_empty_or_nonempty with h0|hne
  · refine ⟨0,le_rfl,fun x hx y hy => ?_⟩
    rw [zero_mul,add_zero]
    exact lt_of_not_ge fun he => (notMem_empty (x,y))
      (h0 ▸ (show (x,y) ∈ C from ⟨⟨hx,hy⟩,he⟩))
  have hv : Continuous fun p : Vec d × Vec d => violation p.1 p.2 := by
    unfold violation
    fun_prop
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hne hv.continuousOn
  have hpos : 0 < violation p.1 p.2 :=
    (violation_mem _ _).1.lt_of_ne (fun he =>
      (h p.1 hp.1.1 p.2 hp.1.2 ((violation_zero _ _).mp he.symm)).not_ge hp.2)
  let M := (|s| + ‖a‖ + ‖b‖ + 1) / violation p.1 p.2
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hm,fun x hx y hy => ?_⟩
  rcases lt_or_ge s (a x + b y) with hlt|hle
  · exact hlt.trans_le (le_add_of_nonneg_right (mul_nonneg hm (violation_mem x y).1))
  have hx' := (abs_le.mp (show |a x| ≤ ‖a‖ from a.norm_coe_le_norm _)).1
  have hy' := (abs_le.mp (show |b y| ≤ ‖b‖ from b.norm_coe_le_norm _)).1
  have hv' : violation p.1 p.2 ≤ violation x y := hmin
    (show (x,y) ∈ C from ⟨⟨hx,hy⟩,hle⟩)
  have he := mul_le_mul_of_nonneg_left hv' hm
  have heq : M * violation p.1 p.2 = |s| + ‖a‖ + ‖b‖ + 1 := div_mul_cancel₀ _ hpos.ne'
  linarith [le_abs_self s]

lemma order_separator (ha : IsCompact A) (hne : A.Nonempty) (hb : IsCompact B)
    (a b : Test (Vec d)) (s : ℝ) (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y → s < a x + b y) :
    ∃ (f : Test (Vec d)) (L : ℝ), Monotone f ∧ 0 ≤ L ∧ Rate f L ∧
      (∀ x ∈ A, -a x ≤ f x) ∧ ∀ y ∈ B, s < b y - f y := by
  obtain ⟨M,hm,hp⟩ := penalize ha hb a b s h
  let g (y x : Vec d) := -a x - M * violation x y
  have hc (y : Vec d) : Continuous (g y) := by
    unfold g violation
    fun_prop
  choose z hz he using fun y => ha.exists_isMaxOn hne (hc y).continuousOn
  let f (y : Vec d) := g y (z y)
  have hr : Rate f (M * d) := by
    intro x y
    have h₁ : g y (z x) ≤ f y := he y (hz x)
    refine (sub_le_sub_left h₁ (f x)).trans ?_
    change g x (z x) - g y (z x) ≤ _
    unfold g
    linarith [mul_le_mul_of_nonneg_left (violation_dist (z x) x y) hm]
  have hl : 0 ≤ M * d := by positivity
  have hbd (y : Vec d) : ‖f y‖ ≤ ‖a‖ + M*d := by
    have h₀ := violation_mem (z y) y
    have h₁ := abs_le.mp (show |a (z y)| ≤ ‖a‖ from a.norm_coe_le_norm _)
    rw [Real.norm_eq_abs,abs_le]
    unfold f g
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₀.2 hm,mul_nonneg hm h₀.1]
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f (hr.cont hl) _ hbd,_,?_,hl,hr,?_,?_⟩
  · intro x y hxy
    refine le_trans ?_ (he y (hz x))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (violation_anti (z x) hxy) hm) _
  · intro x hx
    have he' : -a x = g x x := by simp [g,(violation_zero x x).mpr le_rfl]
    exact he'.trans_le (he x hx)
  · intro y hy
    change s < b y - g y (z y)
    unfold g
    linarith [hp (z y) (hz y) y hy]

theorem order_pair (ha : IsCompact A) (hb : IsCompact B)
    (μ ν : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ A) (hν : ∀ᵐ y ∂ν, y ∈ B)
    (h : ∀ (f : Test (Vec d)) (L : ℝ), Monotone f → 0 ≤ L → Rate f L →
      (∫ x, f x ∂μ) ≤ ∫ y, f y ∂ν) (a b : Test (Vec d)) :
    ∃ x ∈ A, ∃ y ∈ B, x ≤ y ∧ a x + b y ≤ (∫ x, a x ∂μ) + ∫ y, b y ∂ν := by
  by_contra! hn
  obtain ⟨f,L,hm,hl,hr,ha',hb'⟩ := order_separator ha hμ.exists hb a b _ hn
  have h₁ := integral_mono_ae (a.integrable μ).neg (f.integrable μ)
    (hμ.mono fun x hx => ha' x hx)
  obtain ⟨y,hy,he⟩ := sample_le hν ((b.integrable ν).sub (f.integrable ν))
  simp only [Pi.neg_apply,integral_neg] at h₁
  simp only [Pi.sub_apply,integral_sub (b.integrable ν) (f.integrable ν)] at he
  linarith [hb' y hy,h f L hm hl hr]

theorem ordered_coupling (ha : IsCompact A) (hb : IsCompact B)
    (μ ν : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ A) (hν : ∀ᵐ y ∂ν, y ∈ B)
    (h : ∀ (f : Test (Vec d)) (L : ℝ), Monotone f → 0 ≤ L → Rate f L →
      (∫ x, f x ∂μ) ≤ ∫ y, f y ∂ν) :
    ∃ π : Measure (Vec d × Vec d), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ ∀ᵐ p ∂π, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ p.2 := by
  let S : Fin 2 → Set (Vec d) := ![A,B]
  let m : Fin 2 → Measure (Vec d) := ![μ,ν]
  have hs (i : Fin 2) : IsCompact (S i) := by fin_cases i; exact ha; exact hb
  have hi (i : Fin 2) : IsProbabilityMeasure (m i) := by fin_cases i <;> assumption
  let C : Set (Fin 2 → Vec d) := {p | ∀ i, p i ∈ S i} ∩ {p | p 0 ≤ p 1}
  have hc : IsCompact C := (isCompact_pi_infinite hs).inter_right
    (isClosed_le (continuous_apply _) (continuous_apply _))
  have hj : Joint C m := by
    apply JointMoment.joint hc
    intro f
    obtain ⟨x,hx,y,hy,he,hv⟩ := order_pair ha hb μ ν hμ hν h (f 0) (f 1)
    refine ⟨![x,y],⟨?_,he⟩,?_⟩
    · intro i; fin_cases i; exact hx; exact hy
    · rw [Fin.sum_univ_two,Fin.sum_univ_two]
      exact hv
  obtain ⟨σ,hσ,hs',hm⟩ := hj
  let G (p : Fin 2 → Vec d) := (p 0,p 1)
  have hg : Measurable G := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ⟨σ.map G,Measure.isProbabilityMeasure_map hg.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hg]
    exact hm 0
  · rw [Measure.map_map measurable_snd hg]
    exact hm 1
  · apply (ae_map_iff hg.aemeasurable
      ((ha.measurableSet.preimage measurable_fst).inter
        ((hb.measurableSet.preimage measurable_snd).inter
          (isClosed_le continuous_fst continuous_snd).measurableSet))).mpr
    exact hs'.mono fun _ hp => ⟨hp.1 0,hp.1 1,hp.2⟩

end Wang.Radial
