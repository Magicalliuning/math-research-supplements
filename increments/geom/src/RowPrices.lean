import OffSetDual

/-! One family of prices handles the off-set domination and
equality of all row marginals at the same time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n : ℕ} {K A : Set (V d)}

structure RowPrice (n : ℕ) (A : Set (V d)) where
  f : Fin n → V d → ℝ
  cont : ∀ i, Continuous (f i)
  nn : ∀ z, 0 ≤ ∑ i, f i z
  vanish : ∀ z ∈ A, ∑ i, f i z = 0

def sumPrice (g : RowPrice n A) (z : V d) := ∑ i, g.f i z
def excess (K : Set (V d)) (g : RowPrice n A) (x : Fin n → V d) :=
  (∑ i, g.f i (x i)) - ∫ z, sumPrice g z ∂uniformOn K

lemma sum_cont (g : RowPrice n A) : Continuous (sumPrice g) :=
  continuous_finsetSum _ fun i _ => g.cont i

lemma excess_cont (K : Set (V d)) (g : RowPrice n A) : Continuous (excess K g) :=
  (continuous_finsetSum _ fun i _ => (g.cont i).comp (continuous_apply i)).sub continuous_const

lemma minimize_sum (hk : IsConvexBody K) (hn : 0 < n) (h : Test n K A)
    (s : Finset (RowPrice n A)) (a : ↥s → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ x ∈ fixedSum n K (n • center K), ∑ j : ↥s, a j * excess K j.val x ≤ 0 := by
  have := uniformOn_probability hk
  have : NeZero n := ⟨hn.ne'⟩
  let f (z : V d) := ∑ j : ↥s, a j * sumPrice j.val z
  have hf : Continuous f := continuous_finsetSum _ fun j _ =>
    (continuous_const (y := a j)).mul (sum_cont j.val)
  have h0 (z) : 0 ≤ f z :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (j.val.nn z)
  have hh (z) (hz : z ∈ A) : f z = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [sumPrice,j.val.vanish z hz,mul_zero]
  obtain ⟨x,hx,he⟩ := h f hf h0 hh
  let S (k : Fin n) := ∑ j : ↥s, a j * (∑ i, j.val.f i (x (i+k)))
  let b := ∫ z, f z ∂uniformOn K
  have hsum : ∑ k, S k ≤ ∑ _ : Fin n, b := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) he
    unfold S f sumPrice
    rw [Finset.sum_comm,Finset.sum_comm (f := fun i : Fin n =>
      fun j : ↥s => a j * (∑ l, j.val.f l (x i)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,
      Finset.sum_comm (f := fun k : Fin n => fun i => j.val.f i (x k))]
    exact congrArg (a j * ·) (Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addLeft i) (fun l => j.val.f i (x l)))
  obtain ⟨k,_,hmin⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨fun i => x (i+k),⟨fun _ => hx.1 _,(Equiv.sum_comp (Equiv.addRight k) x).trans hx.2⟩,?_⟩
  have hb : b = ∑ j : ↥s, a j * ∫ z, sumPrice j.val z ∂uniformOn K := by
    unfold b f
    rw [integral_finsetSum _ (fun j _ => (int_on_body hk (sum_cont j.val)).const_mul (a j))]
    simp only [integral_const_mul]
  simp only [excess,mul_sub,Finset.sum_sub_distrib,← hb]
  exact sub_nonpos.mpr hmin

lemma row_bound (hk : IsConvexBody K) (hn : 0 < n) (h : Test n K A) :
    ∃ π : Measure (Fin n → V d), IsProbabilityMeasure π ∧
      (∀ᵐ x ∂π, x ∈ fixedSum n K (n • center K)) ∧
      ∀ g : RowPrice n A, (∫ x, excess K g x ∂π) ≤ 0 := by
  let C := fixedSum n K (n • center K)
  have hc : IsCompact C := fixedSum_compact hk.1 _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let T (g : RowPrice n A) : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : C => excess K g x.val,
      (excess_cont K g).comp continuous_subtype_val⟩
  have ht (s : Finset (RowPrice n A)) (a : ↥s → ℝ) (ha : ∀ j, 0 ≤ a j) :
      ∃ x : C, ∑ j : ↥s, a j * T j.val x ≤ 0 := by
    obtain ⟨x,hx,hl⟩ := minimize_sum hk hn h s a ha
    exact ⟨⟨x,hx⟩,hl⟩
  obtain ⟨p,hp⟩ := Positive.simultaneous T ht
  have hm : Measurable (Subtype.val : C → Fin n → V d) := measurable_subtype_coe
  refine ⟨(p : Measure C).map Subtype.val,Measure.isProbabilityMeasure_map hm.aemeasurable,
    (ae_map_iff hm.aemeasurable hc.measurableSet).mpr (Eventually.of_forall fun x =>
      x.property),fun g => ?_⟩
  rw [integral_map hm.aemeasurable (excess_cont K g).aestronglyMeasurable]
  exact hp g

def singlePrice (i : Fin n) (f : V d → ℝ) (j : Fin n) (z : V d) :=
  if j = i then f z else 0

lemma sum_one (i : Fin n) (f : V d → ℝ) (x : Fin n → V d) :
    ∑ j, singlePrice i f j (x j) = f (x i) := by simp [singlePrice]

lemma total_one (i : Fin n) (f : V d → ℝ) (z : V d) :
    ∑ j, singlePrice i f j z = f z := by simp [singlePrice]

lemma single_cont (i : Fin n) {f : V d → ℝ} (hf : Continuous f) (j : Fin n) :
    Continuous (singlePrice i f j) := by
  by_cases h : j = i
  · rw [show singlePrice i f j = f from funext fun _ => if_pos h]
    exact hf
  rw [show singlePrice i f j = (fun _ => 0) from funext fun _ => if_neg h]
  exact continuous_const

variable {π : Measure (Fin n → V d)} [IsProbabilityMeasure π]

lemma compare_rows (h : ∀ g : RowPrice n A, (∫ x, excess K g x ∂π) ≤ 0)
    (i j : Fin n) (f : BoundedContinuousFunction (V d) ℝ) :
    (∫ x, f x ∂π.map (fun x => x i)) ≤ ∫ x, f x ∂π.map (fun x => x j) := by
  let g (l : Fin n) (z : V d) := singlePrice i f l z - singlePrice j f l z
  have hg (z) : ∑ l, g l z = 0 := by
    unfold g
    rw [Finset.sum_sub_distrib,total_one,total_one,sub_self]
  let r : RowPrice n A := ⟨g,fun l =>
    (single_cont i f.continuous l).sub (single_cont j f.continuous l),
    fun z => (hg z).ge,fun z _ => hg z⟩
  have he (x) : excess K r x = f (x i) - f (x j) := by
    change (∑ l, g l (x l)) - (∫ z, ∑ l, g l z ∂uniformOn K) = _
    simp only [hg,integral_zero,sub_zero]
    unfold g
    rw [Finset.sum_sub_distrib,sum_one,sum_one]
  have hi (l : Fin n) : Integrable (fun x => f (x l)) π :=
    (f.integrable (π.map (fun x : Fin n → V d => x l))).comp_measurable (measurable_pi_apply l)
  have hl := h r
  simp only [he] at hl
  rw [integral_sub (hi i) (hi j),sub_nonpos] at hl
  rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (measurable_pi_apply j).aemeasurable f.continuous.aestronglyMeasurable]
  exact hl

theorem free_iff (hk : IsConvexBody K) (ha : IsClosed A) (hn : 0 < n) :
    Free n K A ↔ Test n K A := by
  refine ⟨test_of_free hk,fun h => ?_⟩
  obtain ⟨ρ,hρ,hx,ht⟩ := row_bound hk hn h
  have := uniformOn_probability hk
  have hm (i : Fin n) : IsProbabilityMeasure (ρ.map (fun x => x i)) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  let j : Fin n := ⟨0,hn⟩
  let ν := ρ.map (fun x => x j)
  have : IsProbabilityMeasure ν := hm j
  have hs : ∀ᵐ y ∂ν, y ∈ K :=
    (ae_map_iff (μ := ρ) (f := fun x => x j) (p := fun y => y ∈ K)
      (measurable_pi_apply j).aemeasurable hk.1.measurableSet).mpr (hx.mono fun _ hh => hh.1 j)
  refine ⟨ν,inferInstance,?_,ρ,hρ,hx,fun i => ?_⟩
  · apply off_closed ha
    intro f hf hf0 hv
    let r : RowPrice n A := ⟨singlePrice j f,single_cont j hf,
      fun z => (total_one j f z).symm ▸ hf0 z,fun z hz => (total_one j f z).trans (hv z hz)⟩
    have he (x) : excess K r x = f (x j) - ∫ z, f z ∂uniformOn K := by
      rw [excess,show sumPrice r = f from funext (total_one j f)]
      exact congrArg (· - ∫ z, f z ∂uniformOn K) (sum_one j f x)
    have hb := ht r
    simp only [he] at hb
    have hi : Integrable (fun x => f (x j)) ρ :=
      (int_on_support hk.1 hs hf).comp_measurable (measurable_pi_apply j)
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
      sub_nonpos] at hb
    unfold ν
    rw [integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]
    exact hb
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    exact fun f => (compare_rows ht i j f).antisymm (compare_rows ht j i f)

end Wang.Layer
