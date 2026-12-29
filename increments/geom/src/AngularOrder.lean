import VertexAveraging

/-! Iteration of the averaging inequality compares all bounded
increasing Lipschitz tests against the face of the simplex. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {d k : ℕ}

def Rate {X : Type} [MetricSpace X] (f : X → ℝ) (L : ℝ) : Prop :=
  ∀ x y, f x - f y ≤ L * dist x y

def ratio (d : ℕ) := ∫ r, r ∂radius d

lemma radius_int (hd : 0 < d) : Integrable (fun r => r) (radius d) := by
  have := radius_prob hd
  exact Integrable.of_bound measurable_id.aestronglyMeasurable 1
    ((radius_mem d).mono fun _ hr => (Real.norm_of_nonneg hr.1.le).le.trans hr.2.le)

lemma ratio_mem (hd : 0 < d) : ratio d ∈ Ico (0:ℝ) 1 := by
  have := radius_prob hd
  have hi := radius_int hd
  refine ⟨integral_nonneg_of_ae ((radius_mem d).mono fun _ hr => hr.1.le),?_⟩
  have hp : 0 < ∫ r, 1-r ∂radius d := by
    have hn : 0 ≤ᵐ[radius d] (fun r => 1-r) :=
      (radius_mem d).mono fun _ hr => sub_nonneg.mpr hr.2.le
    refine (integral_nonneg_of_ae hn).lt_of_ne ?_
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp he.symm
    obtain ⟨r,hr,hr'⟩ := ((radius_mem d).and he').exists
    exact (sub_pos.mpr hr.2).ne' hr'
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hp
  exact sub_pos.mp hp

lemma walk_contracts (hd : 0 < d) (f : Test (Vec d))
    {L : ℝ} (hf : Rate f L) : Rate (walk hd f) (ratio d * L) := by
  have := radius_prob hd
  intro x y
  rw [walk_apply,walk_apply,← mul_sub,← Finset.sum_sub_distrib]
  have h (i : Fin d) :
      (∫ r, f (move i x r) ∂radius d) - (∫ r, f (move i y r) ∂radius d) ≤
        ratio d * L * dist x y := by
    have hi (z : Vec d) := pull_int (radius d) f (g := move i z) (by unfold move; fun_prop)
    rw [← integral_sub (hi x) (hi y),ratio,← integral_mul_const,← integral_mul_const]
    apply integral_mono_ae ((hi x).sub (hi y)) (((radius_int hd).mul_const L).mul_const _)
    filter_upwards [radius_mem d] with r hr
    refine (hf _ _).trans_eq ?_
    rw [move,move,dist_add_right,dist_smul₀,Real.norm_of_nonneg hr.1.le]
    ring
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => h i)) (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (d:ℝ) ≠ 0)]

variable {K : Set (Vec (k+1))} {ν ρ : Measure (Vec (k+1))}

lemma damp (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (hb : base (k+1) ⊆ K) (hp : Polar (k+1) K (uniform volume K) ν) (h : Law ρ)
    (f : Test (Vec (k+1))) (hm : Monotone f) {L : ℝ} (hf : Rate f L) (m : ℕ) :
    ∃ g : Test (Vec (k+1)), Monotone g ∧ Rate g (ratio (k+1)^m * L) ∧
      (∫ x, f x ∂ρ) ≤ (∫ x, g x ∂ρ) ∧ (∫ x, g x ∂ν) ≤ ∫ x, f x ∂ν := by
  induction m with
  | zero => exact ⟨f,hm,by simpa only [pow_zero,one_mul] using hf,le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨g,hgm,hg,h₁,h₂⟩ := ih
    refine ⟨walk (by omega : 0 < k+1) g,walk_mono _ _ hgm,?_,
      h₁.trans (walk_increases h g hgm),(walk_decreases hk hv hn hb hp g hgm).trans h₂⟩
    rw [pow_succ',mul_assoc]
    exact walk_contracts _ _ hg

theorem angular_order (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (hb : base (k+1) ⊆ K) (hp : Polar (k+1) K (uniform volume K) ν) (h : Law ρ)
    (f : Test (Vec (k+1))) (hm : Monotone f) {L : ℝ} (hl : 0 ≤ L) (hf : Rate f L) :
    (∫ x, f x ∂ρ) ≤ ∫ x, f x ∂ν := by
  have := hp.prob
  have := h.prob
  have hd : 0 < k+1 := by omega
  obtain ⟨q0,q1⟩ := ratio_mem hd
  have hne : K.Nonempty := ⟨0,hb (base_zero _)⟩
  obtain ⟨p,_,hmax⟩ := (hk.prod hk).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  let C := dist p.1 p.2
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1
  have hp0 := ((ht.mul_const L).mul_const C).const_add (∫ x, f x ∂ν)
  rw [zero_mul,zero_mul,add_zero] at hp0
  apply ge_of_tendsto hp0
  filter_upwards with m
  obtain ⟨g,_,hg,h₁,h₂⟩ := damp hk hv hn hb hp h f hm hf m
  obtain ⟨x,hx,hx'⟩ := sample_le h.support (g.integrable ρ).neg
  simp only [Pi.neg_apply,integral_neg] at hx'
  obtain ⟨y,hy,hy'⟩ := sample_le hp.inside (g.integrable ν)
  have hxy : dist x y ≤ C := hmax (show (x,y) ∈ K ×ˢ K from
    ⟨hb ⟨hx.1,hx.2.le⟩,hy⟩)
  have he := (hg x y).trans
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg (pow_nonneg q0 _) hl))
  linarith

end Wang.Radial
