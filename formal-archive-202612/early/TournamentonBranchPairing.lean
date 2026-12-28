import FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton
import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Representation
import Mathlib.Tactic

open MeasureTheory LimitObjects

namespace TournamentonBranchPairing

private lemma weighted_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {k : α → UnitInterval} (hk : Measurable k) :
    Integrable (fun y => (k y : ℝ) * f y) μ := by
  apply hf.bdd_mul (c := 1) (measurable_subtype_coe.comp hk).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖(k y : ℝ)‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (k y).property.1] using (k y).property.2

/-- Attach two identically oriented rooted branches at `x`, in opposite directions. -/
theorem opposite_attachments (W : Tournamenton) (f : UnitInterval → ℝ)
    (hf : Integrable f) (x : UnitInterval) :
    (∫ y, (W (x, y) : ℝ) * f y) * (∫ y, (W (y, x) : ℝ) * f y) ≤
      (∫ y, f y) ^ 2 / 4 := by
  let a := ∫ y, (W (x, y) : ℝ) * f y
  let b := ∫ y, (W (y, x) : ℝ) * f y
  have ha : Integrable (fun y => (W (x, y) : ℝ) * f y) := weighted_integrable hf
    (W.measurable.comp (measurable_const.prodMk measurable_id) :
      Measurable fun y => W (x, y))
  have hb : Integrable (fun y => (W (y, x) : ℝ) * f y) := weighted_integrable hf
    (W.measurable.comp (measurable_id.prodMk measurable_const) :
      Measurable fun y => W (y, x))
  have hsum : a + b = ∫ y, f y := by
    dsimp only [a, b]
    rw [← integral_add ha hb]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (W (x, y) : ℝ) * f y + (W (y, x) : ℝ) * f y = f y
      rw [← add_mul, W.tournament x y, one_mul]
  change a * b ≤ (∫ y, f y) ^ 2 / 4
  rw [← hsum]
  nlinarith [sq_nonneg (a - b)]

/-- Join two identically oriented rooted halves by a single directed edge. -/
theorem central_edge (W : Tournamenton) (f : UnitInterval → ℝ) (hf : Integrable f) :
    (∫ z : UnitInterval × UnitInterval, (W z : ℝ) * (f z.1 * f z.2)
      ∂(volume.prod volume)) = (∫ x, f x) ^ 2 / 2 := by
  let g (z : UnitInterval × UnitInterval) := (W z : ℝ) * (f z.1 * f z.2)
  let μ : Measure UnitInterval := volume
  have hg : Integrable g (μ.prod μ) := weighted_integrable (hf.mul_prod hf) W.measurable
  have hs : Integrable (fun z : UnitInterval × UnitInterval => g z.swap) (μ.prod μ) := hg.swap
  have hsum : (∫ z, g z ∂μ.prod μ) + (∫ z, g z.swap ∂μ.prod μ) = (∫ x, f x) ^ 2 := by
    rw [← integral_add hg hs, pow_two]
    change _ = (∫ x, f x ∂μ) * ∫ x, f x ∂μ
    rw [← integral_prod_mul (μ := μ) (ν := μ) f f]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ⟨x, y⟩ => by
      dsimp [g]
      rw [mul_comm (f y) (f x), ← add_mul, W.tournament x y, one_mul]
  rw [integral_prod_swap g] at hsum
  change (∫ z, g z ∂μ.prod μ) = (∫ x, f x) ^ 2 / 2
  linarith

section Gluing

open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Keep both digraphs and add the single arc from the left root to the right root. -/
def joinAt (D : Digraph A) (G : Digraph B) (a : A) (b : B) : Digraph (A ⊕ B) where
  Adj
    | .inl i, .inl j => D.Adj i j
    | .inr i, .inr j => G.Adj i j
    | .inl i, .inr j => i = a ∧ j = b
    | .inr _, .inl _ => False

theorem measurable_integrand (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    Measurable (tournamentonHomIntegrand D W) := by
  apply Finset.measurable_prod
  intro i _
  exact measurable_subtype_coe.comp
    (W.measurable.comp ((measurable_pi_apply i.1).prodMk (measurable_pi_apply i.2)))

theorem integrand_bounds (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton)
    (x : A → UnitInterval) : 0 ≤ tournamentonHomIntegrand D W x ∧
      tournamentonHomIntegrand D W x ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => (W (x i.1,x i.2)).property.1
  · exact Finset.prod_le_one (fun i _ => (W (x i.1,x i.2)).property.1)
      (fun i _ => (W (x i.1,x i.2)).property.2)

theorem integrable_integrand (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    Integrable (tournamentonHomIntegrand D W) (Measure.pi fun _ => volume) := by
  apply Integrable.of_bound (measurable_integrand D W).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (integrand_bounds D W x).1] using
      (integrand_bounds D W x).2

private theorem integrand_all_pairs (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton)
    (x : A → UnitInterval) : tournamentonHomIntegrand D W x =
    ∏ i, ∏ j, if D.Adj i j then (W (x i,x j) : ℝ) else 1 := by
  unfold tournamentonHomIntegrand digraphEdgeFinset
  rw [Finset.prod_filter,Fintype.prod_prod_type]

theorem joinAt_integrand (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) (x : A ⊕ B → UnitInterval) :
    tournamentonHomIntegrand (joinAt D G a b) W x =
      (W (x (.inl a),x (.inr b)) : ℝ) *
      (tournamentonHomIntegrand D W (x ∘ Sum.inl) *
       tournamentonHomIntegrand G W (x ∘ Sum.inr)) := by
  let weight (i j : A ⊕ B) : ℝ := if (joinAt D G a b).Adj i j then W (x i,x j) else 1
  have ll (i j : A) : weight (.inl i) (.inl j) =
      if D.Adj i j then (W (x (.inl i),x (.inl j)) : ℝ) else 1 := by
    by_cases h : D.Adj i j <;> simp [weight, joinAt, h]
  have rr (i j : B) : weight (.inr i) (.inr j) =
      if G.Adj i j then (W (x (.inr i),x (.inr j)) : ℝ) else 1 := by
    by_cases h : G.Adj i j <;> simp [weight, joinAt, h]
  have rl (i : B) (j : A) : weight (.inr i) (.inl j) = 1 := by
    exact if_neg (by simp [joinAt])
  have lr (i : A) (j : B) : weight (.inl i) (.inr j) =
      if i = a ∧ j = b then (W (x (.inl i),x (.inr j)) : ℝ) else 1 := by
    by_cases h : i = a ∧ j = b <;> simp [weight, joinAt, h]
  have crossRow (i : A) : (∏ j : B, weight (.inl i) (.inr j)) =
      if i = a then (W (x (.inl a),x (.inr b)) : ℝ) else 1 := by
    simp_rw [lr]
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  rw [integrand_all_pairs]
  change (∏ i, ∏ j, weight i j) = _
  simp_rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
  simp [ll, rr, rl, crossRow, integrand_all_pairs, Function.comp_apply]
  ring

theorem joinAt_density (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D G a b) W =
    ∫ z : (A → UnitInterval) × (B → UnitInterval), (W (z.1 a,z.2 b) : ℝ) *
      (tournamentonHomIntegrand D W z.1 * tournamentonHomIntegrand G W z.2)
      ∂((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) := by
  unfold tournamentonHomDensity
  rw [← (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => (volume : Measure UnitInterval))).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => joinAt_integrand D G a b W _

private theorem bridge_integrable (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    Integrable (fun z : (A → UnitInterval) × (B → UnitInterval) =>
      (W (z.1 a,z.2 b) : ℝ) *
        (tournamentonHomIntegrand D W z.1 * tournamentonHomIntegrand G W z.2))
      ((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) :=
  weighted_integrable ((integrable_integrand D W).mul_prod (integrable_integrand G W))
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd)))

private noncomputable def entering (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ℝ :=
  ∫ x : A → UnitInterval, (W (x a,y) : ℝ) * tournamentonHomIntegrand D W x
    ∂(Measure.pi fun _ => volume)

private noncomputable def leaving (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ℝ :=
  ∫ x : A → UnitInterval, (W (y,x a) : ℝ) * tournamentonHomIntegrand D W x
    ∂(Measure.pi fun _ => volume)

private theorem entering_measurable (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) : Measurable (entering D a W) := by
  let f (z : UnitInterval × (A → UnitInterval)) :=
    (W (z.2 a,z.1) : ℝ) * tournamentonHomIntegrand D W z.2
  have hf : Measurable f := (measurable_subtype_coe.comp
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_snd).prodMk measurable_fst))).mul
    ((measurable_integrand D W).comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ => volume)).measurable

private theorem entering_nonneg (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : 0 ≤ entering D a W y :=
  integral_nonneg fun x => mul_nonneg (W (x a,y)).property.1 (integrand_bounds D W x).1

private theorem leaving_nonneg (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : 0 ≤ leaving D a W y :=
  integral_nonneg fun x => mul_nonneg (W (y,x a)).property.1 (integrand_bounds D W x).1

private theorem entering_norm (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ‖entering D a W y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (entering_nonneg D a W y)]
  calc
    _ ≤ ∫ _x : A → UnitInterval, (1 : ℝ) ∂(Measure.pi fun _ => volume) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
        mul_nonneg (W (x a,y)).property.1 (integrand_bounds D W x).1) (integrable_const _)
        (Filter.Eventually.of_forall fun x => mul_le_one₀ (W (x a,y)).property.2
          (integrand_bounds D W x).1 (integrand_bounds D W x).2)
    _ = 1 := by simp

private theorem attached_product (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) :
    entering D a W y * leaving D a W y ≤ tournamentonHomDensity D W ^ 2 / 4 := by
  have hi := weighted_integrable (integrable_integrand D W)
    (W.measurable.comp ((measurable_pi_apply a).prodMk (measurable_const (a := y))))
  have ho := weighted_integrable (integrable_integrand D W)
    (W.measurable.comp ((measurable_const (a := y)).prodMk (measurable_pi_apply a)))
  dsimp only [Function.comp_apply] at hi ho
  have sum : entering D a W y + leaving D a W y = tournamentonHomDensity D W := by
    unfold entering leaving tournamentonHomDensity
    rw [← integral_add hi ho]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [← add_mul,W.tournament,one_mul]
  rw [← sum]
  nlinarith only [sq_nonneg (entering D a W y-leaving D a W y)]

private theorem integrate_left_copy (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D G a b) W =
    ∫ y : B → UnitInterval, entering D a W (y b)*tournamentonHomIntegrand G W y
      ∂(Measure.pi fun _ => volume) := by
  rw [joinAt_density,integral_prod_symm _ (bridge_integrable D G a b W)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp [entering,← mul_assoc,integral_mul_const]

private theorem integrate_right_copy (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) (f : (A → UnitInterval) → ℝ)
    (hf : Measurable f) (hle : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x : A ⊕ B → UnitInterval, f (x ∘ Sum.inl) * tournamentonHomIntegrand (joinAt D G a b) W x
      ∂(Measure.pi fun _ => volume)) =
    ∫ x : A → UnitInterval, (f x*tournamentonHomIntegrand D W x) * leaving G b W (x a)
      ∂(Measure.pi fun _ => volume) := by
  let F (z : (A → UnitInterval) × (B → UnitInterval)) :=
    f z.1*((W (z.1 a,z.2 b) : ℝ)*(tournamentonHomIntegrand D W z.1*tournamentonHomIntegrand G W z.2))
  have hF : Integrable F ((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) :=
    (bridge_integrable D G a b W).bdd_mul (hf.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hle z.1)
  rw [← (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => (volume : Measure UnitInterval))).integral_comp']
  calc
    _ = ∫ z, F z ∂((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => congrArg (f z.1 * ·) (joinAt_integrand D G a b W _)
    _ = _ := by
      rw [integral_prod _ hF]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        unfold leaving
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by dsimp [F]; ring

theorem opposite_copies_density (R : Digraph A) (D : Digraph B) [DecidableRel R.Adj]
    [DecidableRel D.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D (joinAt R D a b) b (.inl a)) W ≤
    tournamentonHomDensity R W * (tournamentonHomDensity D W ^ 2 / 4) := by
  rw [integrate_left_copy]
  let f (x : A → UnitInterval) := entering D b W (x a)
  change (∫ y, f (y ∘ Sum.inl) * tournamentonHomIntegrand (joinAt R D a b) W y
    ∂(Measure.pi fun _ => volume)) ≤ _
  rw [integrate_right_copy R D a b W f ((entering_measurable D b W).comp (measurable_pi_apply a))
    (fun x => entering_norm D b W (x a))]
  rw [show tournamentonHomDensity R W = ∫ x, tournamentonHomIntegrand R W x
    ∂(Measure.pi fun _ => volume) from rfl, ← integral_mul_const]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun x => mul_nonneg
      (mul_nonneg (entering_nonneg D b W (x a)) (integrand_bounds R W x).1)
      (leaving_nonneg D b W (x a))
  · exact (integrable_integrand R W).mul_const _
  · exact Filter.Eventually.of_forall fun x => by
      change (entering D b W (x a)*_)*_ ≤ _
      rw [mul_comm (entering D b W (x a)),mul_assoc]
      exact mul_le_mul_of_nonneg_left (attached_product D b W (x a)) (integrand_bounds R W x).1

theorem identical_halves_density (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) : tournamentonHomDensity (joinAt D D a a) W =
    tournamentonHomDensity D W ^ 2 / 2 := by
  rw [joinAt_density]
  let μ : Measure (A → UnitInterval) := Measure.pi fun _ => volume
  let f := tournamentonHomIntegrand D W
  let g (z : (A → UnitInterval) × (A → UnitInterval)) :=
    (W (z.1 a,z.2 a) : ℝ) * (f z.1 * f z.2)
  have hf : Integrable f μ := integrable_integrand D W
  have hg : Integrable g (μ.prod μ) := weighted_integrable (hf.mul_prod hf)
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd)))
  have hs : Integrable (fun z : (A → UnitInterval) × (A → UnitInterval) => g z.swap)
      (μ.prod μ) := hg.swap
  have hsum : (∫ z, g z ∂μ.prod μ) + (∫ z, g z.swap ∂μ.prod μ) = (∫ x, f x ∂μ)^2 := by
    rw [← integral_add hg hs, pow_two, ← integral_prod_mul (μ := μ) (ν := μ) f f]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ⟨x,y⟩ => by
      dsimp [g]
      rw [mul_comm (f y) (f x), ← add_mul, W.tournament, one_mul]
  rw [integral_prod_swap g] at hsum
  change (∫ z, g z ∂μ.prod μ) = (∫ x, f x ∂μ)^2 / 2
  linarith

/-- Undirected gluing along one new edge between the distinguished roots. -/
def joinGraph (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) : SimpleGraph (A ⊕ B) :=
  S.sum T ⊔ SimpleGraph.edge (.inl a) (.inr b)

theorem joinGraph_card (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    (joinGraph S T a b).edgeFinset.card = S.edgeFinset.card + T.edgeFinset.card + 1 := by
  have hc := (S.sum T).card_edgeFinset_sup_edge (s := Sum.inl a) (t := Sum.inr b)
    (by simp) (by simp)
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hc ⊢
  rw [Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := S) (H := T)), Nat.card_sum] at hc
  exact hc

omit [Fintype A] [Fintype B] in
theorem joinAt_orientation {D : Digraph A} {G : Digraph B} {S : SimpleGraph A} {T : SimpleGraph B}
    (hD : D.IsOrientation S) (hG : G.IsOrientation T) (a : A) (b : B) :
    (joinAt D G a b).IsOrientation (joinGraph S T a b) := by
  constructor
  · rintro (i | i) (j | j) h
    · exact Or.inl (hD.1 _ _ h)
    · obtain ⟨rfl, rfl⟩ := h
      simp [joinGraph, SimpleGraph.edge_adj]
    · exact False.elim h
    · exact Or.inl (hG.1 _ _ h)
  · rintro (i | i) (j | j) h
    · apply hD.2
      simpa [joinGraph, SimpleGraph.edge_adj] using h
    · simpa [joinGraph, SimpleGraph.edge_adj, joinAt] using h
    · simpa [joinGraph, SimpleGraph.edge_adj, joinAt, and_comm] using h
    · apply hG.2
      simpa [joinGraph, SimpleGraph.edge_adj] using h

private theorem density_nonneg (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    0 ≤ tournamentonHomDensity D W := integral_nonneg fun x => (integrand_bounds D W x).1

/-- A fixed anti-Sidorenko orientation of a half gives one for its double. -/
theorem identical_halves_tas {D : Digraph A} {S : SimpleGraph A} (hD : D.IsOrientation S)
    (hd : ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^S.edgeFinset.card) (a : A) :
    (joinAt D D a a).IsOrientation (joinGraph S S a a) ∧ ∀ W : Tournamenton,
      tournamentonHomDensity (joinAt D D a a) W ≤ (1/2 : ℝ)^(joinGraph S S a a).edgeFinset.card := by
  refine ⟨joinAt_orientation hD hD _ _, fun W => ?_⟩
  rw [identical_halves_density, joinGraph_card]
  simp only [pow_add, pow_one, sq]
  have h := mul_self_le_mul_self (density_nonneg D W) (hd W)
  linarith

/-- Two copies attached at a common vertex extend any fixed anti-Sidorenko orientation. -/
theorem opposite_copies_tas {R : Digraph A} {D : Digraph B} {S : SimpleGraph A} {T : SimpleGraph B}
    (hR : R.IsOrientation S) (hD : D.IsOrientation T)
    (hr : ∀ W : Tournamenton, tournamentonHomDensity R W ≤ (1/2 : ℝ)^S.edgeFinset.card)
    (hd : ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^T.edgeFinset.card)
    (a : A) (b : B) :
    (joinAt D (joinAt R D a b) b (.inl a)).IsOrientation (joinGraph T (joinGraph S T a b) b (.inl a)) ∧
    ∀ W : Tournamenton, tournamentonHomDensity (joinAt D (joinAt R D a b) b (.inl a)) W ≤
      (1/2 : ℝ)^(joinGraph T (joinGraph S T a b) b (.inl a)).edgeFinset.card := by
  refine ⟨joinAt_orientation hD (joinAt_orientation hR hD _ _) _ _, fun W => ?_⟩
  apply (opposite_copies_density R D a b W).trans
  have hs := mul_self_le_mul_self (density_nonneg D W) (hd W)
  rw [sq]
  calc
    _ ≤ (1/2 : ℝ)^S.edgeFinset.card *
          (((1/2 : ℝ)^T.edgeFinset.card * (1/2 : ℝ)^T.edgeFinset.card)/4) :=
      mul_le_mul (hr W) (by linarith) (div_nonneg (mul_self_nonneg _) (by norm_num)) (by positivity)
    _ = _ := by simp only [joinGraph_card, pow_succ, pow_add]; ring

end Gluing

end TournamentonBranchPairing

namespace TournamentonVertexMeasure

/-- Fixed-pattern density against any vertex probability law is realized by
one tournamenton on the project's original unit interval. The new tournamenton
can be chosen simultaneously for every finite pattern. -/
theorem realize (W : Tournamenton) (μ : Measure UnitInterval) [IsProbabilityMeasure μ] :
    ∃ W' : Tournamenton, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (D : Digraph V) [DecidableRel D.Adj], tournamentonHomDensity D W' =
        ∫ x, tournamentonHomIntegrand D W x ∂(Measure.pi fun _ : V => μ) := by
  obtain ⟨q, hq, hmap⟩ := μ.exists_measurable_map_eq
  let W' : Tournamenton := {
    toFun := fun z => W (q z.1, q z.2)
    measurable := W.measurable.comp ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
    tournament := fun x y => W.tournament (q x) (q y) }
  refine ⟨W', ?_⟩
  intro V _ _ D _
  let φ (x : V → UnitInterval) (i : V) := q (x i)
  have hφ : MeasurePreserving φ (Measure.pi fun _ : V => volume)
      (Measure.pi fun _ : V => μ) :=
    measurePreserving_pi _ _ (f := fun _ => q) (fun _ => ⟨hq, hmap⟩)
  have hi : Measurable (tournamentonHomIntegrand D W) := by
    unfold tournamentonHomIntegrand
    apply Finset.measurable_fun_prod
    intro i _
    exact measurable_subtype_coe.comp (W.measurable.comp
      ((measurable_pi_apply i.1).prodMk (measurable_pi_apply i.2)))
  change (∫ x, tournamentonHomIntegrand D W (φ x) ∂(Measure.pi fun _ : V => volume)) = _
  conv_rhs => rw [← hφ.map_eq]
  exact (integral_map hφ.measurable.aemeasurable hi.aestronglyMeasurable).symm

end TournamentonVertexMeasure

namespace TournamentonOrientationBatch

open scoped BigOperators

variable {E Ω : Type*} [DecidableEq E] [MeasurableSpace Ω]

/-- The factors of one orientation of the edges in `edges`. Coordinates fixed
outside the integral, such as the attachment vertex, can be parameters of `f`. -/
def weight (edges kept : Finset E) (f : E → Ω → ℝ) (x : Ω) : ℝ :=
  (∏ i ∈ kept, f i x) * ∏ i ∈ edges \ kept, (2 - f i x)

/-- Using every orientation once on identical blocks has normalized product at most one. -/
theorem batch_product (edges : Finset E) (f : E → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 2)
    (hi : ∀ t ∈ edges.powerset, Integrable (weight edges t f) μ) :
    (∏ t ∈ edges.powerset, ∫ x, weight edges t f x ∂μ) ≤ 1 := by
  classical
  have total (x : Ω) : ∑ t ∈ edges.powerset, weight edges t f x = 2 ^ edges.card := by
    unfold weight
    rw [← Finset.prod_add]
    simp
  have hsum : ∑ t ∈ edges.powerset, (∫ x, weight edges t f x ∂μ) = 2 ^ edges.card := by
    rw [← integral_finsetSum _ hi]
    simp_rw [total]
    simp
  have hzero : ∑ t ∈ edges.powerset, ((∫ x, weight edges t f x ∂μ) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  calc
    _ ≤ ∏ t ∈ edges.powerset, Real.exp ((∫ x, weight edges t f x ∂μ) - 1) := by
      apply Finset.prod_le_prod
      · intro t _
        apply integral_nonneg
        intro x
        exact mul_nonneg (Finset.prod_nonneg fun i _ => (hf i x).1)
          (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hf i x).2)
      · intro t _
        linarith [Real.add_one_le_exp ((∫ x, weight edges t f x ∂μ) - 1)]
    _ = 1 := by rw [← Real.exp_sum, hzero, Real.exp_zero]

/-- Averaging free edge directions keeps the mass of the marked forest. -/
theorem marked_batch_product (edges : Finset E) (f : E → Ω → ℝ)
    (g : Ω → ℝ) (μ : Measure Ω) (hg : ∀ x, 0 ≤ g x)
    (hgpos : 0 < ∫ x, g x ∂μ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 2)
    (hi : ∀ t ∈ edges.powerset, Integrable (fun x => g x * weight edges t f x) μ) :
    (∏ t ∈ edges.powerset, ∫ x, g x * weight edges t f x ∂μ) ≤
      (∫ x, g x ∂μ) ^ edges.powerset.card := by
  classical
  let a := ∫ x, g x ∂μ
  let z := fun t => ∫ x, g x * weight edges t f x ∂μ
  have ha : 0 < a := hgpos
  have hz (t : Finset E) : 0 ≤ z t := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hg x) (mul_nonneg (Finset.prod_nonneg fun i _ => (hf i x).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hf i x).2))
  have total (x : Ω) : ∑ t ∈ edges.powerset, g x * weight edges t f x =
      g x * (2 : ℝ) ^ edges.card := by
    rw [← Finset.mul_sum]
    simp only [weight, ← Finset.prod_add, add_sub_cancel]
    simp
  have hsum : ∑ t ∈ edges.powerset, z t = a * edges.powerset.card := by
    dsimp [z, a]
    rw [← integral_finsetSum _ hi]
    simp_rw [total]
    rw [integral_mul_const]
    simp
  have hzero : ∑ t ∈ edges.powerset, (z t / a - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
    field_simp
    simp
  have hbound : (∏ t ∈ edges.powerset, z t / a) ≤ 1 := calc
    _ ≤ ∏ t ∈ edges.powerset, Real.exp (z t / a - 1) := by
      apply Finset.prod_le_prod
      · exact fun t _ => div_nonneg (hz t) ha.le
      · intro t _
        linarith [Real.add_one_le_exp (z t / a - 1)]
    _ = 1 := by rw [← Real.exp_sum, hzero, Real.exp_zero]
  rw [Finset.prod_div_distrib, Finset.prod_const] at hbound
  exact (div_le_one (by simpa using (pow_pos ha edges.powerset.card))).mp hbound

end TournamentonOrientationBatch

namespace TournamentonTenVertexCertificate

inductive Vertex where
  | u | v | a1 | a2 | a3 | b1 | b2 | c | d1 | d2
  deriving DecidableEq

open Vertex

def pathArcs (path : List Vertex) : List (Vertex × Vertex) := path.zip path.tail

def treeArcs : List (Vertex × Vertex) :=
  pathArcs [a3, a2, a1, u, v, c] ++ pathArcs [u, b1, b2] ++ pathArcs [d2, d1, v]

structure AttachedPair where
  base : Vertex
  firstPrefix : List Vertex
  firstEnd : Vertex
  secondPrefix : List Vertex
  secondEnd : Vertex

def pairs : List AttachedPair :=
  [⟨v, [d2, d1, v], c, [a3, a2, a1], u⟩,
   ⟨u, [d2, d1], v, [a3, a2], a1⟩]

def AttachedPair.vertices (p : AttachedPair) : List Vertex :=
  p.firstPrefix ++ [p.firstEnd] ++ p.secondPrefix ++ [p.secondEnd]

def AttachedPair.arcs (p : AttachedPair) : List (Vertex × Vertex) :=
  pathArcs (p.firstPrefix ++ [p.firstEnd]) ++ pathArcs (p.secondPrefix ++ [p.secondEnd]) ++
    [(p.base, p.firstEnd), (p.secondEnd, p.base)]

-- The fifth component is a five-vertex path with its two arms directed away
-- from the middle. Each arm projects to the same directed path in the base.
def projectedVertices := pairs.flatMap AttachedPair.vertices ++ [b2, b1, u, b1, b2]
def projectedArcs := pairs.flatMap AttachedPair.arcs ++ pathArcs [u, b1, b2] ++ pathArcs [u, b1, b2]

theorem matching_lengths :
    pairs.all (fun p => p.firstPrefix.length == p.secondPrefix.length) = true := by decide

theorem edge_coverage (x y : Vertex) :
    projectedArcs.count (x, y) = (if (x, y) ∈ treeArcs then 2 else 0) := by
  cases x <;> cases y <;> decide

theorem vertex_coverage (x : Vertex) :
    projectedVertices.count x = (if x = c then 1 else 2) := by
  cases x <;> decide

end TournamentonTenVertexCertificate

namespace TournamentonElevenVertexCertificates

abbrev Arc := Nat × Nat

def arcs (p : List Nat) : List Arc := p.zip p.tail

/-- Each pair consists of disjoint copies of two directed paths. Their final
vertices attach to the base by an incoming and an outgoing edge, respectively.
A fold has two disjoint arms apart from their common first vertex. -/
inductive Piece where
  | pair (base : Nat) (incoming outgoing : List Nat)
  | fold (fromMiddle : List Nat) (outward : Bool)
  deriving Repr

def Piece.vertices : Piece → List Nat
  | .pair _ p q => p ++ q
  | .fold p _ => p ++ p.tail

def Piece.edges : Piece → List Arc
  | .pair x p q => arcs p ++ arcs q ++ [(p.getLastD 0, x), (x, q.getLastD 0)]
  | .fold p outward =>
    let e := arcs (if outward then p else p.reverse)
    e ++ e

/-- Nonempty matching paths give the attachment involution. A folded arm
must have length at least two for its doubled, one-turn path to be TAS. -/
def Piece.valid : Piece → Bool
  | .pair _ p q => !p.isEmpty && p.length == q.length
  | .fold p _ => 3 ≤ p.length

structure Certificate where
  tree : List Arc
  denominator : Nat
  parts : List (Nat × Piece)

def Certificate.valid (c : Certificate) : Bool :=
  let labels := List.range 11
  let ec := fun e => (c.parts.map fun (k,p) => k * (p.edges.count e)).sum
  let vc := fun v => (c.parts.map fun (k,p) => k * (p.vertices.count v)).sum
  0 < c.denominator && c.tree.length == 10 && c.tree.Nodup &&
    c.tree.all (fun (x,y) => x < 11 && y < 11 && x != y) &&
    c.parts.all (fun (k,p) => 0 < k && p.valid &&
      p.vertices.all (· < 11) && p.edges.all (fun e => c.tree.contains e)) &&
    c.tree.all (fun e => ec e == c.denominator) &&
    labels.all (fun v => vc v ≤ c.denominator)

open Piece

def spider : Certificate where
  tree := arcs [3,2,0,1] ++ arcs [6,5,4,0] ++ arcs [10,9,8,7,0]
  denominator := 3
  parts := [(1,fold [0,2,3] false), (1,fold [4,5,6] false),
    (1,fold [7,8,9,10] false), (2,pair 0 [4] [1]), (1,pair 0 [7] [1]),
    (1,pair 4 [6,5] [7,0]), (1,pair 7 [10,9,8] [3,2,0])]

def twoDegreeThree : Certificate where
  tree := arcs [4,3,2,0,1,7,8,9] ++ arcs [6,5,0] ++ arcs [10,1]
  denominator := 2
  parts := [(1,fold [0,2,3,4] false), (1,fold [7,8,9] true),
    (1,pair 0 [6,5] [10,1]), (1,pair 1 [6,5,0] [10,1,7])]

def degreesFourThree : Certificate where
  tree := arcs [2,0,3,4] ++ arcs [7,6,5,0,1,8] ++ arcs [10,9,1]
  denominator := 2
  parts := [(1,pair 0 [2] [3]), (1,pair 0 [7,6,5] [10,9,1]),
    (1,pair 1 [7,6,5,0] [10,9,1,8]), (1,pair 3 [2,0] [3,4])]

theorem spider_certificate : spider.valid = true := by decide
theorem twoDegreeThree_certificate : twoDegreeThree.valid = true := by decide
theorem degreesFourThree_certificate : degreesFourThree.valid = true := by decide

end TournamentonElevenVertexCertificates

namespace TournamentonRootedPathBounds

/-- Scalar estimate for the rooted, consistently directed four-edge path at
distance one from its left endpoint. Here `x² = δ`, `y² = 1 + d₂/δ - δ`. -/
theorem short_arm_estimate (δ x y ρ a : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 5) (hx : 0 ≤ x) (hx' : x^2 = δ)
    (hy : 0 ≤ y) (hy' : y^2 = 1 + a - δ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 64 / 100) (ha : a ≤ 41 / 100) :
    (1 - δ + (ρ + x) * y)^2 ≤ 2 * (1 - δ) * (3 - a) + δ := by
  have hl : 0 ≤ 1 - δ + (ρ + x) * y := by
    nlinarith [mul_nonneg (add_nonneg hρ hx) hy]
  have hr : 2 * (1 - δ) * (259 / 100) + δ ≤ 2 * (1 - δ) * (3 - a) + δ := by
    have hp : 0 ≤ 1 - δ := by linarith
    nlinarith [mul_nonneg hp (sub_nonneg.mpr ha)]
  apply le_trans _ hr
  by_cases hs : δ ≤ 1 / 10
  · have hx₁ : x ≤ 317 / 1000 := by nlinarith
    have hy₁ : y ≤ 119 / 100 := by nlinarith
    have hub : 1 - δ + (ρ + x) * y ≤ 1 + (64 / 100 + 317 / 1000) * (119 / 100) := by
      have hmul := mul_le_mul (add_le_add hρ' hx₁) hy₁ hy (by norm_num)
      linarith
    have hsq := mul_le_mul hub hub hl (by norm_num)
    nlinarith
  · have hy₂ : y ≤ 115 / 100 := by nlinarith
    have hub : 1 - δ + (ρ + x) * y ≤ 1 + (64 / 100) * (115 / 100) + (115 / 100)^2 / 4 := by
      have hmul := mul_le_mul (add_le_add_right hρ' x) hy₂ hy (by linarith)
      nlinarith [sq_nonneg (x - 115 / 200)]
    have hsq := mul_le_mul hub hub hl (by norm_num)
    nlinarith

/-- Three-block tournamenton witness against the particular balanced
orientation made by joining nine copies of the rooted directed 3-path. -/
theorem balanced_wedge_excess :
    (1 : ℚ) < (1 / 5 : ℚ) * (29 / 25)^9 +
      (2 / 5 : ℚ) * (112 / 125)^9 + (2 / 5 : ℚ) * (108 / 125)^9 := by norm_num

end TournamentonRootedPathBounds

namespace TournamentonSpiderEstimate

def momentBin (power : ℚ) (i : Nat) (few : Bool) : Bool :=
  let ρ : ℚ := 203 / 500
  let lo : ℚ := i / 192
  let hi : ℚ := (i + 1 : ℕ) / 192
  let root : ℚ := (Nat.sqrt ((i+1)*192) + 1 : ℕ) / 192
  let a : ℚ := if few then 1 else (1-lo)/(1-ρ)
  let t := power * a * (1 + 2*root)
  let s := power * (if few then min (6-ρ) (3+1/(2*hi)) else 1+1/hi)
  let v := a^2 * (1 + 2*(ρ-lo)/(1-ρ) + 4*ρ)
  let psi := ((List.range 6).map fun j => t^j / (Nat.factorial (j+2) : ℚ)).sum +
    t^6 / (40320 * (1-t/9))
  let expLower := ((List.range 6).map fun j =>
    s^(j+1) * lo^j / (Nat.factorial (j+1) : ℚ)).sum
  decide (0 < t ∧ t < 9 ∧ hi ≤ root^2 ∧ power*a/(1-ρ) + power^2*v*psi ≤ expLower)

abbrev bin := momentBin 1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
/-- Rational enclosures for both regimes of the alternating-arm estimate.
The bins `[i/192,(i+1)/192]` cover the degree-variance interval `[0,1/3]`. -/
theorem bounds : (List.range 64).all (fun i => bin i true && bin i false) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem rooted_moment_bounds :
    (List.range 64).all (fun i => momentBin (101/100) i true && momentBin (101/100) i false) =
      true := by decide +kernel

end TournamentonSpiderEstimate
