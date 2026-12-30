import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-! Finite-volume one-link estimates for the Wilson action in the site statement.
The lattice period can equal one. No continuum or transfer estimate is assumed. -/

namespace YangMillsWilsonLink
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set Finset MeasureTheory
open scoped BigOperators Topology

variable {g : GaugeGroup} {l : ℕ+}
abbrev Edge (l : ℕ+) := Site l × Axis
abbrev Face (l : ℕ+) := Site l × Directions

noncomputable def cost (U : Configuration g l) (p : Face l) : ℝ :=
  1 - (plaquette U p.1 p.2.1.1 p.2.1.2).val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

theorem unitary_trace_cost_bounds (U : g.image) :
    0 ≤ 1 - U.val.val.trace.re / ((g.n+1:ℕ):ℝ) ∧
    1 - U.val.val.trace.re / ((g.n+1:ℕ):ℝ) ≤ 2 := by
  let A := U.val.val
  have hu : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp U.val.property
  have hdiag (i : Fin (g.n+1)) : -1 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
    have row : ∑ j, Complex.normSq (A i j) = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.re_sum] using
        congrArg (fun M : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ => (M i i).re) hu
    have h := Finset.single_le_sum (f := fun j => Complex.normSq (A i j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [row, Complex.normSq_apply] at h
    constructor
    · by_contra! hneg
      nlinarith [mul_pos (by linarith : 0 < -(A i i).re - 1)
        (by linarith : 0 < -(A i i).re + 1), sq_nonneg (A i i).im]
    · by_contra! hpos
      nlinarith [mul_pos (by linarith : 0 < (A i i).re - 1)
        (by linarith : 0 < (A i i).re + 1), sq_nonneg (A i i).im]
  have hl : -((g.n+1:ℕ):ℝ) ≤ A.trace.re := by
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hdiag i).1))
  have hr : A.trace.re ≤ ((g.n+1:ℕ):ℝ) := by
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hdiag i).2))
  have hd : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have h₁ : -1 ≤ A.trace.re / ((g.n+1:ℕ):ℝ) := (le_div_iff₀ hd).mpr (by simpa using hl)
  have h₂ : A.trace.re / ((g.n+1:ℕ):ℝ) ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hr)
  change 0 ≤ 1 - A.trace.re / _ ∧ 1 - A.trace.re / _ ≤ 2
  constructor <;> linarith

def dirsAt (k : Axis) : Finset Directions :=
  Finset.univ.filter fun d => d.1.1 = k ∨ d.1.2 = k

private theorem dirs_card (k : Axis) : (dirsAt k).card = 3 := by
  fin_cases k <;> decide

private def other (k : Axis) (d : Directions) := if d.1.1 = k then d.1.2 else d.1.1

/-- All plaquettes which could contain e, allowing coinciding base points. -/
def neighborhood (e : Edge l) : Finset (Face l) :=
  (dirsAt e.2).biUnion fun d =>
    {(e.1,d), (e.1 - Pi.single (other e.2 d) 1,d)}

theorem neighborhood_card_le (e : Edge l) : (neighborhood e).card ≤ 6 := by
  unfold neighborhood
  calc
    _ ≤ (dirsAt e.2).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_le_two)
    _ = 6 := by rw [dirs_card]

theorem cost_eq_off {U V : Configuration g l} (e : Edge l)
    (agree : ∀ f, f ≠ e → U f = V f) (p : Face l) (hout : p ∉ neighborhood e) :
    cost U p = cost V p := by
  obtain ⟨y,k⟩ := e
  obtain ⟨x,d⟩ := p
  have exclude (hd : d.1.1 = k ∨ d.1.2 = k)
      (hs : x = y ∨ x = y - Pi.single (other k d) 1) : False := by
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩, ?_⟩
    rcases hs with hs | hs <;> simp [hs]
  have e1 : (x,d.1.1) ≠ (y,k) := by
    intro h; obtain ⟨hx,ha⟩ := Prod.mk.inj h; exact exclude (Or.inl ha) (Or.inl hx)
  have e4 : (x,d.1.2) ≠ (y,k) := by
    intro h; obtain ⟨hx,ha⟩ := Prod.mk.inj h; exact exclude (Or.inr ha) (Or.inl hx)
  have e2 : (x + Pi.single d.1.1 1,d.1.2) ≠ (y,k) := by
    intro h; obtain ⟨hx,ha⟩ := Prod.mk.inj h
    have hk : d.1.1 ≠ k := by rw [← ha]; exact ne_of_lt d.2
    exact exclude (Or.inr ha) (Or.inr (by simp [other,hk,← hx]))
  have e3 : (x + Pi.single d.1.2 1,d.1.1) ≠ (y,k) := by
    intro h; obtain ⟨hx,ha⟩ := Prod.mk.inj h
    exact exclude (Or.inl ha) (Or.inr (by simp [other,ha,← hx]))
  unfold cost plaquette
  change 1 - ((U _ * (U _ * ((U _)⁻¹ * (U _)⁻¹))).val.val.trace.re / _) =
    1 - ((V _ * (V _ * ((V _)⁻¹ * (V _)⁻¹))).val.val.trace.re / _)
  rw [agree _ e1, agree _ e2, agree _ e3, agree _ e4]

theorem action_diff (U V : Configuration g l) (e : Edge l)
    (agree : ∀ f, f ≠ e → U f = V f) :
    wilsonEnergy U - wilsonEnergy V =
      ∑ p ∈ neighborhood e, (cost U p - cost V p) := by
  change (∑ p, cost U p) - (∑ p, cost V p) = _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun p _ h =>
    sub_eq_zero.mpr (cost_eq_off e agree p h))).symm

theorem action_oscillation (U V : Configuration g l) (e : Edge l)
    (agree : ∀ f, f ≠ e → U f = V f) : |wilsonEnergy U - wilsonEnergy V| ≤ 12 := by
  rw [action_diff U V e agree]
  calc
    _ ≤ ∑ p ∈ neighborhood e, |cost U p - cost V p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ neighborhood e, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      have hu := unitary_trace_cost_bounds (plaquette U p.1 p.2.1.1 p.2.1.2)
      have hv := unitary_trace_cost_bounds (plaquette V p.1 p.2.1.1 p.2.1.2)
      unfold cost
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ 12 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hh : ((neighborhood e).card:ℝ) ≤ 6 := by exact_mod_cast neighborhood_card_le e
      linarith

end YangMillsWilsonLink
