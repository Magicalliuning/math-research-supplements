import RowPrices
import Mathlib.Tactic.FinCases

/-! An additive lemma for arbitrary measurable subsets of an interval.
A bound on total missing length covers a whole interval of sums. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Wang.Layer

def interval := Icc (0:ℝ) 1
def unitLaw := (volume : Measure ℝ).restrict interval
def loss (A : Set ℝ) := unitLaw.real Aᶜ

lemma unit_prob : IsProbabilityMeasure unitLaw := by
  constructor
  rw [unitLaw,Measure.restrict_apply_univ,interval,Real.volume_Icc]
  simp

lemma loss_nn (A : Set ℝ) : 0 ≤ loss A := ENNReal.toReal_nonneg

lemma missing (A : Set ℝ) : volume.real (interval \ A) = loss A := by
  rw [loss,unitLaw,measureReal_def,measureReal_def,Measure.restrict_apply' (show MeasurableSet interval from measurableSet_Icc),
    sdiff_eq,inter_comm]

lemma shortfall {A : Set ℝ} (hA : MeasurableSet A) : loss A = 1-unitLaw.real A := by
  have := unit_prob
  rw [loss,measureReal_compl hA,probReal_univ]

lemma window {a b s : ℝ} (ha : s < b) (hb : a < 1-s)
    (hgap : s < b-a) (hs : s < 1) :
    s < volume.real (Ioo (max 0 a) (min 1 b)) := by
  rw [Real.volume_real_Ioo]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  rw [lt_sub_iff_add_lt,lt_min_iff]
  constructor <;> rcases le_total 0 a with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma sum_two {A B : Set ℝ} (hb : MeasurableSet B) (hl : loss A + loss B < 1)
    {t : ℝ} (ht : loss A + loss B < t) (hu : t < 2 - (loss A + loss B)) :
    ∃ x ∈ A, ∃ y ∈ B, x+y = t := by
  let R := fun x : ℝ => t-x
  let U := interval \ A
  let V := R ⁻¹' (interval \ B)
  have hr := Measure.measurePreserving_sub_left (volume : Measure ℝ) t
  have hv : volume.real V = loss B :=
    (hr.measureReal_preimage (measurableSet_Icc.diff hb).nullMeasurableSet).trans (missing B)
  have hf : volume (U ∪ V) ≠ ⊤ := by
    have he : volume V ≠ ⊤ := by
      unfold V R
      rw [hr.measure_preimage ((show MeasurableSet interval from measurableSet_Icc).diff hb).nullMeasurableSet]
      exact ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) isCompact_Icc.measure_lt_top)
    have hd : volume U ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) isCompact_Icc.measure_lt_top)
    exact ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨hd.lt_top,he.lt_top⟩))
  have hwin := window (a := t-1) (b := t) ht (by linarith) (by linarith) hl
  have hn : ¬ Ioo (max 0 (t-1)) (min 1 t) ⊆ U ∪ V := by
    intro hs
    have h := (measureReal_mono hs hf).trans (measureReal_union_le U V)
    rw [hv,show volume.real U = loss A from missing A] at h
    exact hwin.not_ge h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [mem_Ioo,max_lt_iff,lt_min_iff] at hx
  have hA : x ∈ A := by
    by_contra h
    exact hx' (Or.inl ⟨⟨hx.1.1.le,hx.2.1.le⟩,h⟩)
  refine ⟨x,hA,t-x,?_,by ring⟩
  by_contra h
  exact hx' (Or.inr (show t-x ∈ interval \ B from ⟨⟨by linarith,by linarith⟩,h⟩))

lemma take_first {A : Set ℝ} {m t b : ℝ} (hm : 2 ≤ m) (hb : 0 ≤ b)
    (hl : loss A + b < 1) (ht : loss A + b < t) (hu : t < m+1-(loss A+b)) :
    ∃ x ∈ A, b < t-x ∧ t-x < m-b := by
  have hwin := window (s := loss A) (a := t-(m-b)) (b := t-b)
    (by linarith) (by linarith) (by linarith [loss_nn A]) (by linarith)
  have hf : volume (interval \ A) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) isCompact_Icc.measure_lt_top)
  have hn : ¬ Ioo (max 0 (t-(m-b))) (min 1 (t-b)) ⊆ interval \ A :=
    fun hs => hwin.not_ge ((measureReal_mono hs hf).trans_eq (missing A))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [mem_Ioo,max_lt_iff,lt_min_iff] at hx
  have hxA : x ∈ A := by
    by_contra h
    exact hx' ⟨⟨hx.1.1.le,hx.2.1.le⟩,h⟩
  exact ⟨x,hxA,by linarith,by linarith⟩

theorem interval_sums (k : ℕ) (A : Fin (k+2) → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hl : ∑ i, loss (A i) < 1) (t : ℝ) (ht : ∑ i, loss (A i) < t)
    (hu : t < ((k+2:ℕ):ℝ) - ∑ i, loss (A i)) :
    ∃ u : Fin (k+2) → ℝ, (∀ i, u i ∈ A i) ∧ ∑ i, u i = t := by
  induction k generalizing t with
  | zero =>
    change Fin 2 → Set ℝ at A
    rw [Fin.sum_univ_two] at hl ht hu
    obtain ⟨x,hx,y,hy,he⟩ := sum_two (ha 1) hl ht (by simpa using hu)
    refine ⟨![x,y],?_,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · rw [Fin.sum_univ_two]
      exact he
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hl ht hu
    let B (i : Fin (k+2)) := A i.succ
    let b := ∑ i, loss (B i)
    have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => loss_nn _
    have hn : loss (A 0) + b < 1 := hl
    have hh : (2:ℝ) ≤ ((k+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ k+2)
    rw [show ((k.succ+2:ℕ):ℝ) = ((k+2:ℕ):ℝ) + 1 by push_cast; ring] at hu
    obtain ⟨x,hx,hx1,hx2⟩ := take_first hh hb hn ht hu
    obtain ⟨u,hu',hs⟩ := ih B (fun i => ha i.succ)
      ((le_add_of_nonneg_left (loss_nn (A 0))).trans_lt hn) (t-x) hx1 hx2
    refine ⟨Fin.cons x u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hx
      · rw [Fin.cons_succ]
        exact hu' j
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,hs,add_sub_cancel]

end Wang.Layer
