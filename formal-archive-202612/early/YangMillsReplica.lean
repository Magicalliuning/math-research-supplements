import YangMillsWilsonTransfer
import YangMillsLinkDensity

namespace YangMillsReplica
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev Pair (g : GaugeGroup) (l : ℕ+) := Configuration g l × Configuration g l
abbrev Mask (l : ℕ+) := ZMod l.val → Bool

def pick (P : Pair g l) (b : Bool) : Configuration g l := if b then P.2 else P.1

def exchange (m : Mask l) (P : Pair g l) : Pair g l :=
  (fun e => pick P (m (e.1 timeAxis)) e, fun e => pick P (!(m (e.1 timeAxis))) e)

theorem exchange_comp (m n : Mask l) (P : Pair g l) :
    exchange m (exchange n P) = exchange (fun t => xor (m t) (n t)) P := by
  apply Prod.ext <;> funext e <;> cases h : m (e.1 timeAxis) <;> cases k : n (e.1 timeAxis) <;>
    simp [exchange, pick, h, k]

theorem exchange_twice (m : Mask l) (P : Pair g l) : exchange m (exchange m P) = P := by
  rw [exchange_comp]
  simp [exchange, pick]

private def pairEquiv (m : Mask l) : Pair g l ≃ᵐ Pair g l :=
  let a := MeasurableEquiv.arrowProdEquivProdArrow g.image g.image (Edge l)
  let s := MeasurableEquiv.piCongrRight fun e : Edge l =>
    if m (e.1 timeAxis) then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  a.symm.trans (s.trans a)

private theorem pairEquiv_apply (m : Mask l) (P : Pair g l) : pairEquiv m P = exchange m P := by
  let f (e : Edge l) : g.image × g.image ≃ᵐ g.image × g.image :=
    if m (e.1 timeAxis) then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  apply Prod.ext
  · funext e
    change (f e (P.1 e, P.2 e)).1 = pick P (m (e.1 timeAxis)) e
    cases h : m (e.1 timeAxis) <;> simp [f, h, pick]
    rfl
  · funext e
    change (f e (P.1 e, P.2 e)).2 = pick P (!(m (e.1 timeAxis))) e
    cases h : m (e.1 timeAxis) <;> simp [f, h, pick]
    rfl

abbrev prior (C : WilsonFamily g) (l : ℕ+) := Measure.pi fun _ : Edge l => C.haar

private theorem prior_preserving (C : WilsonFamily g) (m : Mask l) :
    MeasurePreserving (pairEquiv m) ((prior C l).prod (prior C l)) ((prior C l).prod (prior C l)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  have ha := measurePreserving_arrowProdEquivProdArrow g.image g.image (Edge l)
    (fun _ => C.haar) (fun _ => C.haar)
  let f (e : Edge l) : g.image × g.image ≃ᵐ g.image × g.image :=
    if m (e.1 timeAxis) then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  have hf (e : Edge l) : MeasurePreserving (f e) (C.haar.prod C.haar) (C.haar.prod C.haar) := by
    dsimp only [f]
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hs := measurePreserving_pi (α := fun _ : Edge l => g.image × g.image)
    (β := fun _ : Edge l => g.image × g.image) _ _ hf
  exact ha.comp (hs.comp ha.symm)

def total (P : Pair g l) := wilsonEnergy P.1 + wilsonEnergy P.2

def defect (m : Mask l) (P : Pair g l) := total (exchange m P) - total P

def bottom (p : Face l) := p.1 timeAxis
def topTime (p : Face l) := (p.1 + Pi.single p.2.val.2 1 : Site l) timeAxis

/-- Only the third (upper spatial) edge can come from the other time slice. -/
def faceCost (U V : Configuration g l) (p : Face l) : ℝ :=
  let x := p.1
  let i := p.2.val.1
  let j := p.2.val.2
  let a := U (x,i) * (U (x + Pi.single i 1,j) * ((V (x + Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))
  1 - a.val.val.trace.re / ((g.n+1:ℕ):ℝ)

def jump (P : Pair g l) (p : Face l) := faceCost P.1 P.2 p + faceCost P.2 P.1 p -
  (faceCost P.1 P.1 p + faceCost P.2 P.2 p)

private theorem bottom_shift (p : Face l) :
    (p.1 + Pi.single p.2.val.1 1 : Site l) timeAxis = p.1 timeAxis := by
  have hn : p.2.val.1 ≠ timeAxis :=
    ne_of_lt (p.2.property.trans_le (Fin.le_last _))
  simp [Ne.symm hn]

private theorem exchanged_face (m : Mask l) (P : Pair g l) (p : Face l) :
    cost (exchange m P).1 p + cost (exchange m P).2 p - (cost P.1 p + cost P.2 p) =
      if m (bottom p) = m (topTime p) then 0 else jump P p := by
  have h₁ : cost (exchange m P).1 p =
      faceCost (pick P (m (bottom p))) (pick P (m (topTime p))) p := by
    unfold cost plaquette exchange faceCost bottom topTime
    dsimp only
    rw [bottom_shift p]
  have h₂ : cost (exchange m P).2 p =
      faceCost (pick P (!(m (bottom p)))) (pick P (!(m (topTime p)))) p := by
    unfold cost plaquette exchange faceCost bottom topTime
    dsimp only
    rw [bottom_shift p]
  rw [h₁,h₂]
  change _ - (faceCost P.1 P.1 p + faceCost P.2 P.2 p) = _
  cases h : m (bottom p) <;> cases k : m (topTime p) <;> simp [pick, jump] <;> ring

theorem defect_sum (m : Mask l) (P : Pair g l) :
    defect m P = ∑ p : Face l, if m (bottom p) = m (topTime p) then 0 else jump P p := by
  change (∑ p, cost (exchange m P).1 p) + (∑ p, cost (exchange m P).2 p) -
    ((∑ p, cost P.1 p) + ∑ p, cost P.2 p) = _
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, exchanged_face]

def Separate (m n : Mask l) : Prop :=
  ∀ p : Face l, m (bottom p) = m (topTime p) ∨ n (bottom p) = n (topTime p)

theorem separate_of_time (m n : Mask l)
    (h : ∀ t, m t = m (t+1) ∨ n t = n (t+1)) : Separate m n := by
  intro p
  by_cases hj : p.2.val.2 = timeAxis
  · simpa [bottom, topTime, hj] using h (p.1 timeAxis)
  · exact Or.inl (by simp [bottom, topTime, Ne.symm hj])

theorem defect_xor (m n : Mask l) (h : Separate m n) (P : Pair g l) :
    defect (fun t => xor (m t) (n t)) P = defect m P + defect n P := by
  simp only [defect_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hp := h p
  cases ha : m (bottom p) <;> cases hb : m (topTime p) <;>
    cases hc : n (bottom p) <;> cases hd : n (topTime p) <;> simp_all

theorem defect_invariant (m n : Mask l) (h : Separate m n) (P : Pair g l) :
    defect m (exchange n P) = defect m P := by
  have he := defect_xor m n h P
  unfold defect at *
  rw [exchange_comp]
  linarith

theorem defect_flip (m : Mask l) (P : Pair g l) :
    defect m (exchange m P) = -defect m P := by simp [defect, exchange_twice]

private theorem energy_measurable : Measurable (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply Finset.measurable_sum
  intro p _
  have hp : Measurable fun U : Configuration g l => plaquette U p.1 p.2.1.1 p.2.1.2 := by
    unfold plaquette
    exact (measurable_pi_apply _).mul ((measurable_pi_apply _).mul
      ((measurable_pi_apply _).inv.mul (measurable_pi_apply _).inv))
  have ht : Continuous fun x : g.image => x.val.val.trace.re := by
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ (fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)
  exact measurable_const.sub ((ht.measurable.comp hp).div_const _)

private theorem energy_bounds (U : Configuration g l) :
    0 ≤ wilsonEnergy U ∧ wilsonEnergy U ≤ 2 * (Fintype.card (Face l) : ℝ) := by
  unfold wilsonEnergy
  constructor
  · exact Finset.sum_nonneg fun p _ => (unitary_trace_cost_bounds _).1
  · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun (p : Face l) _ => (unitary_trace_cost_bounds (plaquette U p.1 p.2.1.1 p.2.1.2)).2)

def singleDensity (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) :=
  YangMillsLinkDensity.density (prior C l) (fun V => -β * wilsonEnergy V) U

private theorem density_measurable (C : WilsonFamily g) (β : ℝ) :
    Measurable (singleDensity (l := l) C β) :=
  (Real.measurable_exp.comp (measurable_const.mul energy_measurable)).div_const _

private theorem log_osc {β : ℝ} (hβ : 0 ≤ β) (U V : Configuration g l) :
    -β * wilsonEnergy U - -β * wilsonEnergy V ≤ β * (2 * Fintype.card (Face l)) := by
  have hu := mul_nonneg hβ (energy_bounds U).1
  have hv := mul_le_mul_of_nonneg_left (energy_bounds V).2 hβ
  linarith

private theorem density_pos (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (U : Configuration g l) :
    0 < singleDensity C β U := by
  let : IsProbabilityMeasure C.haar := C.probability
  exact (Real.exp_pos _).trans_le ((YangMillsLinkDensity.density_bounds (prior C l)
    (measurable_const.mul energy_measurable) (log_osc hβ) U).1)

theorem law_probability (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (wilsonLaw g l β C.haar) := by
  let : IsProbabilityMeasure C.haar := C.probability
  exact YangMillsLinkDensity.normalized (prior C l)
    (measurable_const.mul energy_measurable) (log_osc hβ)

def weight (C : WilsonFamily g) (β : ℝ) (P : Pair g l) :=
  singleDensity C β P.1 * singleDensity C β P.2

abbrev law₂ (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :=
  (wilsonLaw g l β C.haar).prod (wilsonLaw g l β C.haar)

private theorem pair_integral (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (H : Pair g l → ℂ) :
    (∫ P, H P ∂law₂ C l β) =
      ∫ P, (weight C β P : ℂ) * H P ∂(prior C l).prod (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let d := singleDensity (l := l) C β
  have hd := (density_measurable (l := l) C β).ennreal_ofReal
  change (∫ P, H P ∂((prior C l).withDensity (fun U => ENNReal.ofReal (d U))).prod
    ((prior C l).withDensity (fun U => ENNReal.ofReal (d U)))) = _
  rw [prod_withDensity hd hd, integral_withDensity_eq_integral_toReal_smul
    (f := fun P : Pair g l => ENNReal.ofReal (singleDensity C β P.1) * ENNReal.ofReal (singleDensity C β P.2))
    ((hd.comp measurable_fst).mul (hd.comp measurable_snd)) (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) H]
  apply integral_congr_ae
  filter_upwards with P
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_pos C hβ _).le,
    Complex.real_smul, Complex.ofReal_mul, weight]

def bias (β : ℝ) (m : Mask l) (P : Pair g l) : ℝ :=
  let r := Real.exp (-β * defect m P)
  (1-r)/(1+r)

theorem abs_bias_lt_one (β : ℝ) (m : Mask l) (P : Pair g l) : |bias β m P| < 1 := by
  have hr := Real.exp_pos (-β * defect m P)
  unfold bias
  rw [abs_div, abs_of_pos (by positivity : 0 < 1+Real.exp (-β * defect m P)),
    div_lt_one (by positivity), abs_lt]
  constructor <;> linarith

private theorem bias_measurable (β : ℝ) (m : Mask l) : Measurable (bias (g := g) β m) := by
  have he : Measurable (exchange (g := g) m) := by
    rw [show exchange (g := g) m = pairEquiv m from (funext (pairEquiv_apply m)).symm]
    exact (pairEquiv m).measurable
  have ht : Measurable (total (g := g) (l := l)) :=
    (energy_measurable.comp measurable_fst).add (energy_measurable.comp measurable_snd)
  have hr := Real.measurable_exp.comp (measurable_const.mul ((ht.comp he).sub ht) :
    Measurable (fun P => -β * (total (exchange m P) - total P)))
  exact (measurable_const.sub hr).div (measurable_const.add hr)

private theorem weight_exchange (C : WilsonFamily g) (β : ℝ) (m : Mask l) (P : Pair g l) :
    weight C β (exchange m P) = Real.exp (-β * defect m P) * weight C β P := by
  let Z := ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂prior C l
  have formula (X : Pair g l) : weight C β X = Real.exp (-β * total X) / Z^2 := by
    unfold weight singleDensity YangMillsLinkDensity.density
    rw [div_mul_div_comm, ← Real.exp_add]
    simp only [total, mul_add, Z, pow_two]
  rw [formula, formula, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  unfold defect
  ring

private theorem even_weight (C : WilsonFamily g) (β : ℝ) (m : Mask l) (P : Pair g l) :
    weight C β (exchange m P) * (1-bias β m (exchange m P)) = weight C β P * (1-bias β m P) := by
  rw [weight_exchange]
  simp only [bias, defect_flip, mul_neg, Real.exp_neg]
  have h := Real.exp_pos (-β * defect m P)
  field_simp
  ring

private theorem mark_integrable {μ : Measure (Pair g l)} {H : Pair g l → ℂ} (hh : Integrable H μ)
    (β : ℝ) (m : Mask l) : Integrable (fun P => H P * (bias β m P : ℂ)) μ := by
  apply hh.norm.mono' (hh.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.measurable.comp (bias_measurable β m)).aestronglyMeasurable)
  filter_upwards with P
  change ‖H P * (bias β m P : ℂ)‖ ≤ ‖H P‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_bias_lt_one β m P).le

theorem insert_bias (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (m : Mask l)
    (H : Pair g l → ℂ) (hi : Integrable H (law₂ C l β))
    (ho : ∀ P, H (exchange m P) = - H P) :
    (∫ P, H P ∂law₂ C l β) = ∫ P, H P * (bias β m P : ℂ) ∂law₂ C l β := by
  apply sub_eq_zero.mp
  rw [← integral_sub hi (mark_integrable hi β m), pair_integral C hβ]
  let D (P : Pair g l) := (weight C β P : ℂ) * (H P - H P * (bias β m P : ℂ))
  have hd (P : Pair g l) : D (pairEquiv m P) = -D P := by
    rw [pairEquiv_apply]
    have hc := congrArg (fun x : ℝ => (x:ℂ)) (even_weight C β m P)
    push_cast at hc
    dsimp only [D]
    rw [ho]
    linear_combination -(H P) * hc
  let μ := (prior C l).prod (prior C l)
  change (∫ P, D P ∂μ) = 0
  have h := (prior_preserving C m).integral_comp' D
  simp_rw [hd] at h
  rw [integral_neg] at h
  linear_combination -h / 2

def factors (β : ℝ) (ms : List (Mask l)) (P : Pair g l) : ℂ :=
  (ms.map fun m => (bias β m P : ℂ)).prod

theorem insert_disjoint (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (ms : List (Mask l))
    (hs : ms.Pairwise Separate) (H : Pair g l → ℂ) (hi : Integrable H (law₂ C l β))
    (ho : ∀ m ∈ ms, ∀ P, H (exchange m P) = -H P) :
    (∫ P, H P ∂law₂ C l β) = ∫ P, H P * factors β ms P ∂law₂ C l β := by
  induction ms generalizing H with
  | nil => simp [factors]
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := List.pairwise_cons.mp hs
    have hh := insert_bias C hβ m H hi (ho m (by simp))
    rw [hh]
    have hodd (n) (hn : n ∈ ms) (P : Pair g l) :
        H (exchange n P) * (bias β m (exchange n P) : ℂ) = -(H P * (bias β m P : ℂ)) := by
      simp [ho n (by simp [hn]) P, bias, defect_invariant m n (hm n hn)]
    simpa only [factors, List.map_cons, List.prod_cons, mul_assoc] using
      ih ht (fun P => H P * (bias β m P : ℂ)) (mark_integrable hi β m) hodd

/-- Dependence only on links starting on the specified side of a time mask. -/
def Supported (F : Configuration g l → ℂ) (m : Mask l) (b : Bool) : Prop :=
  ∀ U V, (∀ e, m (e.1 timeAxis) = b → U e = V e) → F U = F V

theorem insertion_supported (C : WilsonFamily g) (R : WilsonRegularity C) (v : C.Token) :
    ∃ s : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N))
      (m : Mask (C.period p * C.denominator N)) (b : Bool),
      (∀ q ∈ s, m ((q timeAxis : ZMod (C.period p * C.denominator N).val) + x timeAxis) = b) →
      Supported (C.insertion N p v x) m b := by
  classical
  obtain ⟨s,hs⟩ := R.localSupport v
  refine ⟨s, ?_⟩
  intro N p x m b h U V huv
  apply hs
  intro e he _
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp he
  exact huv e (by rw [← heq]; exact h q hq)

theorem supported_product {ι : Type*} [Fintype ι] (F : ι → Configuration g l → ℂ)
    (m : Mask l) (b : Bool) (h : ∀ j, Supported (F j) m b) :
    Supported (fun U => ∏ j, F j U) m b := by
  intro U V he
  exact Finset.prod_congr rfl (fun j _ => h j U V he)

def differences (F G : Configuration g l → ℂ) (P : Pair g l) :=
  (F P.1 - F P.2) * (G P.1 - G P.2)

theorem differences_odd (F G : Configuration g l → ℂ) (m : Mask l)
    (hf : Supported F m true) (hg : Supported G m false) (P : Pair g l) :
    differences F G (exchange m P) = -differences F G P := by
  have f₁ := hf (exchange m P).1 P.2 (fun e h => by simp [exchange, pick, h])
  have f₂ := hf (exchange m P).2 P.1 (fun e h => by simp [exchange, pick, h])
  have g₁ := hg (exchange m P).1 P.1 (fun e h => by simp [exchange, pick, h])
  have g₂ := hg (exchange m P).2 P.2 (fun e h => by simp [exchange, pick, h])
  unfold differences
  rw [f₁,f₂,g₁,g₂]
  ring

private theorem expand_diff {X : Type*} (F G : X → ℂ) (P : X × X) :
    (F P.1-F P.2)*(G P.1-G P.2) =
    (F P.1*G P.1 + F P.2*G P.2) - (F P.1*G P.2 + G P.1*F P.2) := by ring

/-- The connected correlation in the actual finite periodic Wilson law. -/
theorem connected_replica (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (ms : List (Mask l)) (hs : ms.Pairwise Separate) (F G : Configuration g l → ℂ)
    (hf : ∀ m ∈ ms, Supported F m true) (hg : ∀ m ∈ ms, Supported G m false)
    (hF : Integrable F (wilsonLaw g l β C.haar)) (hG : Integrable G (wilsonLaw g l β C.haar))
    (hFG : Integrable (fun U => F U * G U) (wilsonLaw g l β C.haar)) :
    2 * ((∫ U, F U * G U ∂wilsonLaw g l β C.haar) -
      (∫ U, F U ∂wilsonLaw g l β C.haar) * ∫ U, G U ∂wilsonLaw g l β C.haar) =
      ∫ P, differences F G P * factors β ms P ∂law₂ C l β := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := law_probability C hβ
  change Integrable F μ at hF
  change Integrable G μ at hG
  change Integrable (fun U => F U * G U) μ at hFG
  let a (P : Pair g l) := F P.1 * G P.1
  let b (P : Pair g l) := F P.2 * G P.2
  let c (P : Pair g l) := F P.1 * G P.2
  let d (P : Pair g l) := G P.1 * F P.2
  have ha : Integrable a (μ.prod μ) := hFG.comp_fst μ
  have hb : Integrable b (μ.prod μ) := hFG.comp_snd μ
  have hc : Integrable c (μ.prod μ) := hF.mul_prod hG
  have hd : Integrable d (μ.prod μ) := hG.mul_prod hF
  have he : differences F G = (a+b)-(c+d) := funext (expand_diff F G)
  have hi : Integrable (differences F G) (μ.prod μ) := by rw [he]; exact (ha.add hb).sub (hc.add hd)
  rw [← insert_disjoint C hβ ms hs _ hi (fun m hm => differences_odd F G m (hf m hm) (hg m hm))]
  change 2 * ((∫ U, F U * G U ∂μ) - (∫ U, F U ∂μ) * ∫ U, G U ∂μ) =
    ∫ P, differences F G P ∂μ.prod μ
  rw [he]
  change _ = ∫ P, (a P + b P) - (c P + d P) ∂μ.prod μ
  have hdif := integral_sub (ha.add hb) (hc.add hd)
  simp only [Pi.add_apply] at hdif
  rw [hdif, integral_add ha hb, integral_add hc hd]
  dsimp only [a,b,c,d]
  rw [integral_prod_mul, integral_prod_mul, integral_fun_fst (fun x => F x * G x),
    integral_fun_snd (fun x => F x * G x)]
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  simp only [hμ, one_smul]
  ring

/-- The radius-k cyclic interval about zero. Its two boundary bonds are disjoint
from those of every smaller concentric interval before the half period. -/
def ballMask (l : ℕ+) (k : ℕ) (t : ZMod l.val) := decide (t.val ≤ k ∨ l.val ≤ t.val+k)

private theorem next_val (t : ZMod l.val) : (t+1).val = t.val+1 ∨
    (t.val+1 = l.val ∧ (t+1).val = 0) := by
  have he : ((t.val+1 : ℕ) : ZMod l.val) = t+1 := by rw [Nat.cast_succ, ZMod.natCast_zmod_val]
  by_cases h : t.val+1 < l.val
  · exact Or.inl (by rw [← he, ZMod.val_natCast_of_lt h])
  · have ha : t.val+1 = l.val := by have := t.val_lt; omega
    exact Or.inr ⟨ha, by rw [← he, ZMod.val_natCast, ha, Nat.mod_self]⟩

private theorem crossed_radius {k : ℕ} (t : ZMod l.val)
    (h : ballMask l k t ≠ ballMask l k (t+1)) : t.val = k ∨ t.val+k+1 = l.val := by
  by_contra! hb
  apply h
  have ht := t.val_lt
  have hc := next_val t
  have he : (t.val ≤ k ∨ l.val ≤ t.val+k) ↔ ((t+1).val ≤ k ∨ l.val ≤ (t+1).val+k) := by
    rcases hc with hp | ⟨hp,h0⟩ <;> omega
  simp only [ballMask, he]

theorem nested_separate {r : ℕ} (h : 2*r ≤ l.val) :
    (List.ofFn fun i : Fin r => ballMask l i.val).Pairwise Separate := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  apply separate_of_time
  intro t
  by_contra! hc
  have hi := crossed_radius t hc.1
  have hj := crossed_radius t hc.2
  have hk : i.val < j.val := hij
  have := j.isLt
  omega

theorem nested_endpoints {r k : ℕ} (hk : k < r) (h : 2*r ≤ l.val) :
    ballMask l k 0 = true ∧ ballMask l k (r : ZMod l.val) = false := by
  have hr : r < l.val := by omega
  simp [ballMask, ZMod.val_natCast_of_lt hr]
  omega

end
end YangMillsReplica
