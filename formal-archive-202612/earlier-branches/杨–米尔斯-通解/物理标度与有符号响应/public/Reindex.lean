import YMBase

/-! Invariance of the actual WPC data under sparse equal-side reindexing.
YMBase contains only the definitions through PositiveFiniteMassGap.
This file contains no result asserting a mass gap. -/
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology Classical
noncomputable section
namespace Reindex
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Keep the exact torus. Each fixed physical period eventually sees the identity. -/
structure Change (C : WilsonFamily g) where
  m : ℕ → ℕ → ℕ
  a : ℕ → ℕ → ℕ
  same (n p : ℕ) : C.period (a n p) * C.denominator (m n p) = C.period p * C.denominator n
  later (n p : ℕ) : n ≤ m n p
  stable (p : ℕ) : ∀ᶠ n in atTop, m n p = n ∧ a n p = p
  scale : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p,
    |Real.log (C.mesh (m n p))⁻¹ / Real.log (C.mesh n)⁻¹ - 1| < ε

variable (σ : Change C)

def move {l l' : ℕ+} {α : Type} (h : l = l')
    (F : α → Site l → Configuration g l → ℂ) :
    α → Site l' → Configuration g l' → ℂ := h ▸ F

def revised : WilsonFamily g := { C with
  beta := fun n p => C.beta (σ.m n p) (σ.a n p)
  insertion := fun n p => move (σ.same n p) (C.insertion (σ.m n p) (σ.a n p)) }

def sameFields (T : Hierarchy C) : Hierarchy (revised σ) := { T with project := T.project }

theorem perturb {b x y : ℝ} {ε : ℝ} (_he : 0 < ε)
    (hx : |x - b| < ε / 4) (hy : |y - 1| < min 1 (ε / (2 * (|b|+1)))) :
    |x*y-b| < ε := by
  have h1 := (lt_min_iff.mp hy).1

  have h3 := (lt_div_iff₀ (by positivity : 0 < 2 * (|b| + 1))).mp (lt_min_iff.mp hy).2
  have h4 : |y| < 2 := by
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith
  rw [show x*y-b = (x-b)*y + b*(y-1) by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have h5 := mul_lt_mul_of_pos_right hx (by norm_num : (0:ℝ) < 2)
  have h6 := mul_le_mul_of_nonneg_left h4.le (abs_nonneg (x-b))
  nlinarith [abs_nonneg (y-1)]

theorem regular (h : WilsonRegularity C) : WilsonRegularity (revised σ) := by
  constructor
  · obtain ⟨b, hb, ht⟩ := h.running
    refine ⟨b,hb,fun ε he => ?_⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 (ht (ε / 4) (by positivity))
    filter_upwards [eventually_ge_atTop k,
      σ.scale (min 1 (ε/(2*(|b|+1)))) (by positivity)] with n hn hr p
    have hmp := hk (σ.m n p) (hn.trans (σ.later n p)) (σ.a n p)
    have hlarge : 0 < Real.log (C.mesh (σ.m n p))⁻¹ := by
      have hh : 0 < Real.log (C.mesh (σ.m n p))⁻¹ / Real.log (C.mesh n)⁻¹ := by
        have hlt := (abs_lt.mp (lt_min_iff.mp (hr p)).1).1
        linarith
      have hnonneg : 0 ≤ Real.log (C.mesh (σ.m n p))⁻¹ := by
        unfold WilsonFamily.mesh
        rw [inv_inv]
        exact Real.log_nonneg (by exact_mod_cast (C.denominator (σ.m n p)).property)
      exact lt_of_le_of_ne hnonneg (fun e => by rw [← e, zero_div] at hh; exact lt_irrefl _ hh)
    have hfinal := perturb he hmp (hr p)
    rw [div_mul_div_cancel₀ hlarge.ne'] at hfinal
    exact hfinal
  · intro n p v x
    let a := σ.m n p
    let b := σ.a n p
    suffices ∀ l : ℕ+, ∀ e : C.period b * C.denominator a = l, ∀ z : Site l,
        Continuous (move e (C.insertion a b) v z) from this _ (σ.same n p) x
    intro l e z
    subst l
    exact h.continuous a b v z
  · intro n p v x
    let a := σ.m n p
    let b := σ.a n p
    suffices ∀ l : ℕ+, ∀ e : C.period b * C.denominator a = l, ∀ z : Site l,
        ∀ (t : Site l → g.image) (U : Configuration g l), move e (C.insertion a b) v z
          (fun i => t i.1 * U i * (t (i.1 + Pi.single i.2 1))⁻¹) =
          move e (C.insertion a b) v z U from this _ (σ.same n p) x
    intro l e z
    subst l
    exact h.invariant a b v z
  · intro v
    obtain ⟨s, hs⟩ := h.localSupport v
    refine ⟨s, fun n p x => ?_⟩
    let a := σ.m n p
    let b := σ.a n p
    suffices ∀ l : ℕ+, ∀ e : C.period b * C.denominator a = l, ∀ z : Site l,
        let sites := s.image fun k => (fun i => (k i : ZMod l.val)) + z
        ∀ U V : Configuration g l, (∀ i, i.1 ∈ sites → i.1 + Pi.single i.2 1 ∈ sites → U i = V i) →
          move e (C.insertion a b) v z U =
          move e (C.insertion a b) v z V from this _ (σ.same n p) x
    intro l e z
    subst l
    exact hs a b z

/-- Exact identity of the finite law, before any ordered limit. -/
theorem law (n p : ℕ) :
    HEq (wilsonLaw g (C.period (σ.a n p) * C.denominator (σ.m n p))
      (C.beta (σ.m n p) (σ.a n p)) C.haar)
      (wilsonLaw g ((revised σ).period p * (revised σ).denominator n)
        ((revised σ).beta n p) (revised σ).haar) := by
  exact (show ∀ l : ℕ+, C.period (σ.a n p) * C.denominator (σ.m n p) = l →
    HEq (wilsonLaw g (C.period (σ.a n p) * C.denominator (σ.m n p))
      (C.beta (σ.m n p) (σ.a n p)) C.haar)
      (wilsonLaw g l (C.beta (σ.m n p) (σ.a n p)) C.haar) by
        rintro _ rfl
        rfl) _ (σ.same n p)

theorem fixed (p : ℕ) {j : ℕ} (v : Fin j → C.Token) (t : WilsonFamily.SeparatedTest j) :
    (fun n => (revised σ).smear n p v t) =ᶠ[atTop] (fun n => C.smear n p v t) := by
  filter_upwards [σ.stable p] with n hn
  have hI : (revised σ).insertion n p = C.insertion n p := by
    change move (σ.same n p) (C.insertion (σ.m n p) (σ.a n p)) = C.insertion n p
    generalize σ.same n p = e
    revert e
    rw [hn.1, hn.2]
    intro e
    rfl
  have hB : (revised σ).beta n p = C.beta n p := by
    change C.beta (σ.m n p) (σ.a n p) = _
    rw [hn.1,hn.2]
  unfold WilsonFamily.smear WilsonFamily.finiteMoment
  simp only [hI,hB]
  rfl

theorem limits {T : Hierarchy C} {o : ℕ → ℕ} (h : T.Properties o) :
    (sameFields σ T).Properties o := by
  constructor
  · intro j v t
    obtain ⟨ha,row,hr,hl⟩ := h.wilson j v t
    exact ⟨ha,row, fun p hp => (hr p hp).congr' (fixed σ p v t).symm, hl⟩
  · rcases h.reconstruction with ⟨a,b,c,d,e,f,k,l,m,n,r,s,u,v,w⟩
    exact ⟨a,b,c,d,e,f,k,l,m,n,r,s,u,v,w⟩
  · exact ⟨h.ope.coefficients,h.ope.remainder⟩
  · rcases h.nonfree with ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩

theorem stress {T : Hierarchy C} (h : HasTranslationStressTensor T) :
    HasTranslationStressTensor (sameFields σ T) := h

theorem content {T : Hierarchy C} (h : HasCurvatureFieldContent T) :
    HasCurvatureFieldContent (sameFields σ T) := h

theorem spectrum (T : Hierarchy C) :
    (sameFields σ T).theory.energyMomentum = T.theory.energyMomentum := rfl

/-- Energy-band truth values, in either direction. -/
theorem gap (T : Hierarchy C) :
    PositiveFiniteMassGap (sameFields σ T).theory ↔ PositiveFiniteMassGap T.theory := Iff.rfl

/-- The change really fixes all sufficiently late entries of a column. -/
theorem sparse {n p : ℕ → ℕ} (hp : StrictMono p) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ¬ ∃ i, r = n i ∧ k = p i := by
  filter_upwards [eventually_gt_atTop ((Finset.range (k+1)).sup n)] with r hr
  rintro ⟨i, rfl, hi⟩
  have hi' : i ≤ p i := hp.id_le i
  have hmem : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hi'.trans_eq hi.symm))
  exact (not_le_of_gt hr) (Finset.le_sup hmem)

/-- No joint vanishing modulus can bound a positive subsequential limit. -/
theorem obstruction {x bound : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hx : Tendsto x atTop (𝓝 b)) (hr : Tendsto bound atTop (𝓝 0)) :
    ∀ᶠ i in atTop, bound i < x i := by
  filter_upwards [hx.eventually (lt_mem_nhds (by linarith : b/2 < b)),
    hr.eventually (gt_mem_nhds (by linarith : (0:ℝ) < b/2))] with i hi hj
  exact lt_trans hj hi

/-- An infinite sequence of individual transfers. No rate depending on a
volume period is required for the eventual equality in 'stable'. -/
structure Plan (C : WilsonFamily g) where
  n : ℕ → ℕ
  m : ℕ → ℕ
  p : ℕ → ℕ
  a : ℕ → ℕ
  inc : StrictMono p
  next (i : ℕ) : n i ≤ m i
  equal (i : ℕ) : C.period (a i) * C.denominator (m i) = C.period (p i) * C.denominator (n i)
  slow : Tendsto (fun i => Real.log (C.mesh (m i))⁻¹ / Real.log (C.mesh (n i))⁻¹)
    atTop (𝓝 1)

namespace Plan
variable (P : Plan C)
def pair (r k : ℕ) : ℕ × ℕ :=
  if h : ∃ i, r = P.n i ∧ k = P.p i then (P.m h.choose, P.a h.choose) else (r,k)

theorem hits (i : ℕ) : P.pair (P.n i) (P.p i) = (P.m i,P.a i) := by
  have h : ∃ j, P.n i = P.n j ∧ P.p i = P.p j := ⟨i,rfl,rfl⟩
  rw [pair,dif_pos h,P.inc.injective h.choose_spec.2.symm]

theorem options (r k : ℕ) : P.pair r k = (r,k) ∨
    ∃ i, r = P.n i ∧ k = P.p i ∧ P.pair r k = (P.m i,P.a i) := by
  by_cases h : ∃ i, r = P.n i ∧ k = P.p i
  · obtain ⟨i,rfl,rfl⟩ := h
    exact Or.inr ⟨i,rfl,rfl,P.hits i⟩
  · exact Or.inl (dif_neg h)

def realize : Change C where
  m r k := (P.pair r k).1
  a r k := (P.pair r k).2
  same r k := by
    rcases P.options r k with h | ⟨i,rfl,rfl,h⟩
    · rw [h]
    · rw [h]
      exact P.equal i
  later r k := by
    rcases P.options r k with h | ⟨i,rfl,rfl,h⟩
    · rw [h]
    · rw [h]
      exact P.next i
  stable k := by
    filter_upwards [sparse (n := P.n) P.inc k] with r hr
    simp [pair,hr]
  scale ε he := by
    obtain ⟨j,hj⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp P.slow) ε he)
    filter_upwards [eventually_gt_atTop ((Finset.range j).sup P.n),
      eventually_gt_atTop (1:ℕ)] with r hr hbig k
    rcases P.options r k with h | ⟨i,rfl,rfl,h⟩
    · have hpos : 0 < Real.log (C.mesh r)⁻¹ := by
        unfold WilsonFamily.mesh
        rw [inv_inv]
        apply Real.log_pos
        exact_mod_cast lt_of_lt_of_le hbig (C.denominatorStrict.id_le r)
      rw [h]
      simpa only [div_self hpos.ne', sub_self, abs_zero] using he
    · have hi : j ≤ i := by
        by_contra! hlt
        exact (not_le_of_gt hr) (Finset.le_sup (Finset.mem_range.mpr hlt))
      rw [h]
      exact Real.dist_eq _ _ ▸ hj i hi

theorem copied (i : ℕ) :
    (revised P.realize).beta (P.n i) (P.p i) = C.beta (P.m i) (P.a i) := by
  change C.beta (P.pair (P.n i) (P.p i)).1 (P.pair (P.n i) (P.p i)).2 = _
  rw [P.hits i]

end Plan

/-- Exact finite transfer of any normalized observation defined on
the torus data and a distance in lattice steps. -/
abbrev Readout (C : WilsonFamily g) :=
  (l : ℕ+) → ℝ → (C.Token → Site l → Configuration g l → ℂ) → ℕ → ℝ

def readAt (C : WilsonFamily g) (F : Readout C) (n p r : ℕ) :=
  F (C.period p * C.denominator n) (C.beta n p) (C.insertion n p) r

theorem relocate (F : Readout C) (n p r : ℕ) :
    readAt (revised σ) F n p r = readAt C F (σ.m n p) (σ.a n p) r := by
  suffices ∀ l : ℕ+, ∀ e : C.period (σ.a n p) * C.denominator (σ.m n p) = l,
      F l (C.beta (σ.m n p) (σ.a n p))
        (move e (C.insertion (σ.m n p) (σ.a n p))) r =
      readAt C F (σ.m n p) (σ.a n p) r from this _ (σ.same n p)
  rintro _ rfl
  rfl

theorem Plan.persistent (P : Plan C) (F : Readout C) (r : ℕ → ℕ)
    {b : ℝ} (hb : 0 < b)
    (hx : Tendsto (fun i => readAt C F (P.m i) (P.a i) (r i)) atTop (𝓝 b))
    {bound : ℕ → ℝ} (hr : Tendsto bound atTop (𝓝 0)) :
    ∀ᶠ i in atTop, bound i < readAt (revised P.realize) F (P.n i) (P.p i) (r i) := by
  filter_upwards [obstruction hb hx hr] with i hi
  rw [relocate]
  change bound i < readAt C F (P.pair (P.n i) (P.p i)).1 (P.pair (P.n i) (P.p i)).2 _
  rw [P.hits i]
  exact hi

/-- Scalar consequence of the Weyl-pair covariance inequality.
u, v, s denote the squared moduli of the two expectations and the sine. -/
theorem width {u v s : ℝ} (hw : s*u*v ≤ (1-u)*(1-v)) (hd : 0 < 1-u+s*u) :
    s*u / (1-u+s*u) ≤ 1-v := by
  rw [div_le_iff₀ hd]
  nlinarith

/-- Algebraic part of the reference-radius estimate, valid for arbitrarily late R. -/
theorem crossover {R t s L : ℝ} (hs : 0 < s) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (ht : t = s*R) :
    min R (1/s) / (2+L) ≤ R / (1+L+t) := by
  subst t
  have hR0 : 0 < R := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left R (1/s)) (by positivity : 0 ≤ 1+L)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right R (1/s)) (by positivity : 0 ≤ s*R)
  rw [show 1/s * (s*R) = R by field_simp] at h2
  linarith

end Reindex

#print axioms Reindex.perturb
#print axioms Reindex.regular
#print axioms Reindex.law
#print axioms Reindex.fixed
#print axioms Reindex.limits
#print axioms Reindex.stress
#print axioms Reindex.content
#print axioms Reindex.spectrum
#print axioms Reindex.gap
#print axioms Reindex.sparse
#print axioms Reindex.obstruction
#print axioms Reindex.Plan.hits
#print axioms Reindex.Plan.options
#print axioms Reindex.Plan.realize
#print axioms Reindex.Plan.copied
#print axioms Reindex.relocate
#print axioms Reindex.Plan.persistent
#print axioms Reindex.width
#print axioms Reindex.crossover
