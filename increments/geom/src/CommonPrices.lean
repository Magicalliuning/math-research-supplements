import TraceRigidity

/-! Scalar prices for a finite family of directions. Every inequality
can use a different tuple, but each tuple pays the total of all the
listed prices. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {n d : ℕ} {K : Set (V d)}

def price (q : Option (Cut d)) (x : V d) :=
  match q with
  | none => -energy x
  | some a => width a x

lemma price_cont (q : Option (Cut d)) : Continuous (price q) := by
  cases q with
  | none => exact energy_cont.neg
  | some a => exact width_cont a

def pay (K : Set (V d)) (q : Option (Cut d)) (x : V d) :=
  price q x - ∫ y, price q y ∂uniformOn K

def TestPrices (n : ℕ) (K : Set (V d)) : Prop :=
  ∀ (I : Type) [Fintype I] (q : I → Option (Cut d)) (w : I → ℝ),
    (∀ j, 0 ≤ w j) →
    ∃ x ∈ fixedSum n K (n • center K), ∑ i, ∑ j, w j * pay K (q j) (x i) ≤ 0

lemma pay_zero (hk : IsConvexBody K) (q : Option (Cut d)) :
    (∫ x, pay K q x ∂uniformOn K) = 0 := by
  have := uniformOn_probability hk
  unfold pay
  rw [integral_sub (int_on_body hk (price_cont q)) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_self]

lemma pay_cont (K : Set (V d)) (q : Option (Cut d)) : Continuous (pay K q) :=
  (price_cont q).sub continuous_const

lemma zero_observation (hk : IsConvexBody K) (h : Exact n K)
    (f : V d → ℝ) (hf : Continuous f) (hz : (∫ x, f x ∂uniformOn K) = 0) :
    ∃ x ∈ fixedSum n K (n • center K), ∑ i, f (x i) ≤ 0 := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  have := uniformOn_probability hk
  have ha (i : Fin n) : ∀ᵐ x ∂π, x i ∈ K := by
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm]
    exact uniformOn_ae hk.1
  have hx : ∀ᵐ x ∂π, x ∈ fixedSum n K (n • center K) :=
    ((ae_all_iff.mpr ha).and hs).mono fun _ hh => ⟨hh.1,hh.2⟩
  have hi (i : Fin n) : Integrable (fun x => f (x i)) π := by
    have hi := int_on_body hk hf
    rw [← hm i] at hi
    exact hi.comp_measurable (measurable_pi_apply i)
  have he (i : Fin n) : (∫ x, f (x i) ∂π) = 0 := by
    refine Eq.trans ?_ hz
    rw [← hm i]
    exact (integral_map (μ := π) (φ := fun x => x i)
      (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
  obtain ⟨x,hx',hle⟩ := sample_le hx (integrable_finsetSum (s := Finset.univ)
    (f := fun i x => f (x i)) (fun i _ => hi i))
  rw [integral_finsetSum _ (fun i _ => hi i)] at hle
  simp only [he,Finset.sum_const_zero] at hle
  exact ⟨x,hx',hle⟩

theorem prices_of_exact (hk : IsConvexBody K) (h : Exact n K) : TestPrices n K := by
  intro I _ q w _
  have := uniformOn_probability hk
  let f (z : V d) := ∑ j, w j * pay K (q j) z
  have hf : Continuous f := continuous_finsetSum _ fun j _ =>
    (continuous_const (y := w j)).mul (pay_cont K (q j))
  have hz : (∫ z, f z ∂uniformOn K) = 0 := by
    unfold f
    rw [integral_finsetSum _ (fun j _ => (int_on_body hk (pay_cont K (q j))).const_mul (w j))]
    simp only [integral_const_mul,pay_zero hk,mul_zero,Finset.sum_const_zero]
  exact zero_observation hk h f hf hz

lemma labelled (hn : 0 < n) (hp : TestPrices n K)
    (s : Finset (Fin n × Option (Cut d))) (a : ↥s → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ x ∈ fixedSum n K (n • center K),
      ∑ j : ↥s, a j * pay K j.val.2 (x j.val.1) ≤ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx,hl⟩ := hp ↥s (fun j => j.val.2) a ha
  let S (k : Fin n) := ∑ j : ↥s, a j * pay K j.val.2 (x (j.val.1+k))
  have hle : ∑ k, S k ≤ ∑ _ : Fin n, (0:ℝ) := by
    unfold S
    rw [Finset.sum_comm,Finset.sum_const_zero]
    rw [Finset.sum_comm] at hl
    refine le_trans (le_of_eq ?_) hl
    exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addLeft j.val.1)
      (fun i => a j * pay K j.val.2 (x i))
  obtain ⟨k,_,hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨fun i => x (i+k),⟨fun i => hx.1 _,(Equiv.sum_comp (Equiv.addRight k) x).trans hx.2⟩,hk⟩

lemma common_prices (hk : IsConvexBody K) (hn : 0 < n) (hp : TestPrices n K) :
    ∃ π : Measure (Fin n → V d), IsProbabilityMeasure π ∧
      (∀ᵐ x ∂π, x ∈ fixedSum n K (n • center K)) ∧
      ∀ (i : Fin n) (q : Option (Cut d)), (∫ x, pay K q (x i) ∂π) ≤ 0 := by
  let C := fixedSum n K (n • center K)
  have hc : IsCompact C := fixedSum_compact hk.1 _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let T (r : Fin n × Option (Cut d)) : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : C => pay K r.2 (x.val r.1),
      (pay_cont _ _).comp ((continuous_apply r.1).comp continuous_subtype_val)⟩
  have hT (s : Finset (Fin n × Option (Cut d))) (a : ↥s → ℝ) (ha : ∀ i, 0 ≤ a i) :
      ∃ x : C, ∑ i : ↥s, a i * T i.val x ≤ 0 := by
    obtain ⟨x,hx,he⟩ := labelled hn hp s a ha
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨p,hp'⟩ := Positive.simultaneous T hT
  have hm : Measurable (Subtype.val : C → Fin n → V d) := measurable_subtype_coe
  refine ⟨(p : Measure C).map Subtype.val,Measure.isProbabilityMeasure_map hm.aemeasurable,?_,?_⟩
  · apply (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
    exact Eventually.of_forall fun x => x.property
  · intro i q
    have hf : Continuous fun x : Fin n → V d => pay K q (x i) :=
      (pay_cont K q).comp (continuous_apply i)
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact hp' (i,q)

theorem prices_exact (hk : IsConvexBody K) (hn : 0 < n) :
    TestPrices n K ↔ Exact n K := by
  refine ⟨fun h => ?_,prices_of_exact hk⟩
  obtain ⟨π,hπ,hx,he⟩ := common_prices hk hn h
  have := uniformOn_probability hk
  refine ⟨π,hπ,fun i => ?_,hx.mono fun _ hh => hh.2⟩
  let μ := π.map (fun x => x i)
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  have hm : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_map_iff (μ := π) (f := fun x => x i) (p := fun x => x ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet).mpr
      (hx.mono fun _ ht => ht.1 i)
  have hl (q : Option (Cut d)) :
      (∫ x, price q x ∂μ) ≤ ∫ x, price q x ∂uniformOn K := by
    have hp : (∫ x, pay K q x ∂μ) ≤ 0 := by
      unfold μ
      rw [integral_map (measurable_pi_apply i).aemeasurable
        (pay_cont K q).aestronglyMeasurable]
      exact he i q
    unfold pay at hp
    rw [integral_sub (int_on_support hk.1 hm (price_cont q)) (integrable_const _),
      integral_const,probReal_univ,one_smul] at hp
    exact sub_nonpos.mp hp
  apply trace_rigidity hk.1 hm (uniformOn_ae hk.1) (fun q => hl (some q))
  have ht := hl none
  simp only [price,integral_neg,neg_le_neg_iff] at ht
  exact ht

end Wang.Width
