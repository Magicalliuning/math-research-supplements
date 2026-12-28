import YangMillsReplica

namespace YangMillsReplica
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private def costU (u : g.image) : ℝ := 1-u.val.val.trace.re / ((g.n+1:ℕ):ℝ)

private theorem costU_one : costU (1 : g.image) = 0 := by
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _ = 0
  simp
  rw [div_self (by positivity : (g.n : ℝ)+1 ≠ 0), sub_self]

open scoped ComplexOrder in
private theorem costU_pos (u : g.image) (hu : u ≠ 1) : 0 < costU u := by
  apply lt_of_le_of_ne (unitary_trace_cost_bounds u).1
  intro hz
  let A := u.val.val
  have hs : A * A.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp u.val.property
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have ht : A.trace.re = ((g.n+1:ℕ):ℝ) := by
    change 0 = 1-A.trace.re / _ at hz
    apply (div_eq_one_iff_eq hn.ne').mp
    linarith
  have hB : (A-1) * (A-1).conjTranspose = 1-A.conjTranspose-A+1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, sub_mul, hs, one_mul, mul_one]
    abel
  have htr : ((A-1) * (A-1).conjTranspose).trace = 0 := by
    rw [hB, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose]
    apply Complex.ext <;> simp [ht]
  have hA := sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr)
  exact hu (Subtype.ext (Subtype.ext hA))

/-- A pair of flat fields. One has constant holonomy increment u on each edge
in spatial direction 0. -/
def flatPair (u : g.image) (l : ℕ+) : Pair g l :=
  (fun _ => 1, fun e => if e.2 = 0 then u else 1)

private theorem flat_costs (u : g.image) (p : Face l) :
    cost (flatPair u l).1 p = 0 ∧ cost (flatPair u l).2 p = 0 := by
  have hj : p.2.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.2.property)
  change costU (plaquette _ _ _ _) = 0 ∧ costU (plaquette _ _ _ _) = 0
  by_cases hi : p.2.val.1 = 0 <;> simp [plaquette, flatPair, hi, hj, costU_one]

theorem flat_total (u : g.image) (l : ℕ+) : total (flatPair u l) = 0 := by
  change (∑ p, cost (flatPair u l).1 p) + ∑ p, cost (flatPair u l).2 p = 0
  simp only [(flat_costs u _).1, (flat_costs u _).2, Finset.sum_const_zero, add_zero]

private theorem flat_jump (u : g.image) (p : Face l) :
    jump (flatPair u l) p = if p.2.val.1 = 0 then costU u⁻¹ + costU u else 0 := by
  have hj : p.2.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.2.property)
  change costU _ + costU _ - (cost (flatPair u l).1 p + cost (flatPair u l).2 p) = _
  rw [(flat_costs u _).1,(flat_costs u _).2]
  by_cases hi : p.2.val.1 = 0 <;> simp [flatPair, hi, hj, costU_one]

private def crossed (m : Mask l) : Finset (Face l) := Finset.univ.filter fun p =>
  m (bottom p) ≠ m (topTime p) ∧ p.2.val.1 = 0

private theorem flat_defect (m : Mask l) (u : g.image) :
    defect m (flatPair u l) = ((crossed m).card : ℝ) * (costU u⁻¹ + costU u) := by
  rw [defect_sum, ← nsmul_eq_mul, ← Finset.sum_const, crossed, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : m (bottom p) = m (topTime p) <;> simp [h, flat_jump]

private theorem crossed_card (m : Mask l) (t : ZMod l.val) (ht : m t ≠ m (t+1)) :
    l.val^3 ≤ (crossed m).card := by
  let f (x : YangMillsWilsonSlab.SpatialSite l) : ↥(crossed m) :=
    ⟨(YangMillsWilsonSlab.siteAt x t, ⟨(0,timeAxis), by decide⟩), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, rfl⟩
      change m (YangMillsWilsonSlab.siteAt x t (Fin.last 3)) ≠
        m ((YangMillsWilsonSlab.siteAt x t + Pi.single (Fin.last 3) 1 : Site l) (Fin.last 3))
      simpa only [YangMillsWilsonSlab.siteAt, Pi.add_apply, Pi.single_eq_same, Fin.snoc_last] using ht⟩
  have hf : Function.Injective f := by
    intro x y he
    funext i
    simpa [f, YangMillsWilsonSlab.siteAt] using congrArg
      (fun p : ↥(crossed m) => p.val.1 i.castSucc) he
  simpa [YangMillsWilsonSlab.SpatialSite, SpaceAxis, ZMod.card] using Fintype.card_le_of_injective f hf

/-- Even when both replicas have exactly zero action, one time seam can cost
an amount proportional to the full spatial volume. -/
theorem flat_volume_obstruction (u : g.image) (hu : u ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (l : ℕ+) (m : Mask l) (t : ZMod l.val), m t ≠ m (t+1) →
      total (flatPair u l) = 0 ∧ c * (l.val:ℝ)^3 ≤ defect m (flatPair u l) := by
  let c := costU u⁻¹ + costU u
  have hp : 0 < c := add_pos_of_nonneg_of_pos (unitary_trace_cost_bounds _).1 (costU_pos u hu)
  refine ⟨c, hp, ?_⟩
  intro l m t ht
  refine ⟨flat_total u l, ?_⟩
  rw [flat_defect, mul_comm c]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast crossed_card m t ht) hp.le

theorem simple_flat_obstruction (hg : g.IsSimple) :
    ∃ (u : g.image) (c : ℝ), 0 < c ∧ ∀ (l : ℕ+) (m : Mask l) (t : ZMod l.val), m t ≠ m (t+1) →
      total (flatPair u l) = 0 ∧ c * (l.val:ℝ)^3 ≤ defect m (flatPair u l) := by
  obtain ⟨u,hu⟩ := YangMillsWilsonTransfer.simple_has_holonomy hg
  exact ⟨u, flat_volume_obstruction u hu⟩

/-- Quantitative loss per cut at a positive exchange cost. -/
private theorem bias_lower {β x : ℝ} (m : Mask l) (P : Pair g l) (hx : 0 ≤ x)
    (hb : x ≤ β * defect m P) : 1 - 2/(1+x) ≤ |bias β m P| := by
  let r := Real.exp (-β * defect m P)
  have hr : 0 < r := Real.exp_pos _
  have hx' : 0 < 1+x := by linarith
  have h' : r ≤ 1/(1+x) := by
    dsimp [r]
    rw [neg_mul, Real.exp_neg, one_div]
    apply inv_anti₀ hx'
    linarith [Real.add_one_le_exp (β * defect m P)]
  have hs : 1 - 2*r ≤ (1-r)/(1+r) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg r]
  have hle : 1-2/(1+x) ≤ 1-2*r := by
    rw [div_eq_mul_inv]
    rw [one_div] at h'
    linarith
  exact (hle.trans hs).trans (le_abs_self _)

private theorem factors_norm_le_one (β : ℝ) (ms : List (Mask l)) (P : Pair g l) :
    ‖factors β ms P‖ ≤ 1 := by
  induction ms with
  | nil => simp [factors]
  | cons m ms ih =>
    change ‖(bias β m P : ℂ) * factors β ms P‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_bias_lt_one β m P).le (norm_nonneg _) ih

private theorem factors_norm_lower (β : ℝ) (ms : List (Mask l)) (P : Pair g l)
    {x : ℝ} (hx : 0 ≤ x) (hb : ∀ m ∈ ms, x ≤ β * defect m P) :
    1 - 2*ms.length/(1+x) ≤ ‖factors β ms P‖ := by
  induction ms with
  | nil => simp [factors]
  | cons m ms ih =>
    have h₁ := bias_lower m P hx (hb m (by simp))
    have h₂ := ih (fun n hn => hb n (by simp [hn]))
    have h₃ := factors_norm_le_one β ms P
    have h₄ := (abs_bias_lt_one β m P).le
    change 1-2*((ms.length+1:ℕ):ℝ)/(1+x) ≤ ‖(bias β m P : ℂ) * factors β ms P‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_succ]
    rw [mul_add, add_div]
    linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₃)] 

/-- A uniform pointwise exponential bound on the replica factors cannot be
obtained by using more whole time cuts, even with perfectly flat inputs. -/
theorem flat_factors_lower (hg : g.IsSimple) :
    ∃ (u : g.image) (c : ℝ), 0 < c ∧ ∀ (l : ℕ+) (β : ℝ), 0 ≤ β →
      ∀ ms : List (Mask l), (∀ m ∈ ms, ∃ t, m t ≠ m (t+1)) →
      1 - 2*ms.length/(1+β*c*(l.val:ℝ)^3) ≤ ‖factors β ms (flatPair u l)‖ := by
  obtain ⟨u,c,hc,h⟩ := simple_flat_obstruction hg
  refine ⟨u,c,hc,?_⟩
  intro l β hβ ms hms
  apply factors_norm_lower β ms (flatPair u l) (by positivity)
  intro m hm
  obtain ⟨t,ht⟩ := hms m hm
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h l m t ht).2 hβ

end
end YangMillsReplica
