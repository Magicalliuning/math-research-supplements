import YangMillsPeriodicHeat
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Oriented discrete spectral expansion for a periodic Gibbs two-insertion
trace. The transitions of the adjoint need not agree with those of the
insertion. Degenerate energies, including different states of equal energy,
contribute to the constant term. -/
namespace YangMillsOrientedTransitions
open MeasureTheory Set YangMillsPeriodicHeat
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*}

def adj (B : I → I → ℂ) (i j : I) := star (B j i)
def partition (E : I → ℝ) (L : ℝ) := ∑' i, Real.exp (-L*E i)
def major (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) (p : I × I) :=
  Real.exp (-L * min (E p.1) (E p.2)) * ‖B p.1 p.2‖^2 / Z

def rising (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) (p : I × I) :=
  if E p.1 < E p.2 then major E B L Z p else 0

def level (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) (p : I × I) :=
  if E p.1 = E p.2 then major E B L Z p else 0

def atoms (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) (p : I × I) : Measure ℝ :=
  ENNReal.ofReal (rising E B L Z p) • Measure.dirac (E p.2 - E p.1)

def forward (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) := Measure.sum (atoms E B L Z)

def term (E : I → ℝ) (B : I → I → ℂ) (L Z s : ℝ) (p : I × I) :=
  Real.exp (-(L-s)*E p.1 - s*E p.2) * ‖B p.1 p.2‖^2 / Z

def spectralTrace (E : I → ℝ) (B : I → I → ℂ) (L Z s : ℝ) :=
  ∑' p, term E B L Z s p

private theorem major_nn (E : I → ℝ) (B : I → I → ℂ) (L : ℝ) {Z : ℝ} (hz : 0 ≤ Z) (p) :
    0 ≤ major E B L Z p := by unfold major; positivity

private theorem up_bounds (E : I → ℝ) (B : I → I → ℂ) (L : ℝ) {Z : ℝ} (hz : 0 ≤ Z) (p) :
    0 ≤ rising E B L Z p ∧ rising E B L Z p ≤ major E B L Z p := by
  unfold rising
  split <;> simp [major_nn E B L hz]

private theorem major_adj (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) (p : I × I) :
    major E (adj B) L Z p = major E B L Z p.swap := by simp [major,adj,min_comm]

theorem summable_adj (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (h : Summable (major E B L Z)) : Summable (major E (adj B) L Z) := by
  change Summable (fun p => major E (adj B) L Z p)
  simp_rw [major_adj]
  exact (Equiv.prodComm I I).summable_iff.mpr h

/-- Positive gap obtained by reversing a downward transition of B. -/
def backward (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) : Measure ℝ :=
  Measure.sum fun p : I × I =>
    ENNReal.ofReal (if E p.2 < E p.1 then major E B L Z p else 0) • Measure.dirac (E p.1-E p.2)

theorem backward_eq_adjoint (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) :
    backward E B L Z = forward E (adj B) L Z := by
  ext S hs
  rw [backward,forward,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  rw [← (Equiv.prodComm I I).tsum_eq (fun p => atoms E (adj B) L Z p S)]
  apply tsum_congr
  intro p
  simp [atoms,rising,major,adj,min_comm]

theorem no_nonpositive_forward (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ) :
    forward E B L Z (Iic 0) = 0 := by
  rw [forward,Measure.sum_apply _ measurableSet_Iic]
  apply ENNReal.tsum_eq_zero.mpr
  intro p
  by_cases h : E p.1 < E p.2
  · have off : E p.2 - E p.1 ∉ Iic (0:ℝ) := fun z => (sub_pos.mpr h).not_ge z
    simp [atoms,Measure.smul_apply,Set.indicator_of_notMem off]
  · simp [atoms,rising,h]

def spectrum (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (h : Summable (major E B L Z)) : FiniteMeasure ℝ :=
  ⟨forward E B L Z, ⟨by
    rw [forward, Measure.sum_apply _ MeasurableSet.univ]
    simp only [atoms,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr h.tsum_ofReal_ne_top)
    exact ENNReal.tsum_le_tsum fun p => by unfold rising; split <;> simp⟩⟩

private def damp (s x : ℝ) := Real.exp (-s * max x 0)
private theorem damp_le {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : damp s x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right ..))

private theorem damp_int (σ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (damp s) (σ : Measure ℝ) := by
  have hc : Continuous (damp s) := Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  apply (integrable_const (μ := (σ : Measure ℝ)) (1:ℝ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (damp_le hs x)

private def wave (E : I → ℝ) (B : I → I → ℂ) (L Z s : ℝ) (p : I × I) :=
  rising E B L Z p * damp s (E p.2-E p.1)

theorem heat_spectrum [Countable I] (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) :
    heat (spectrum E B L Z h) s = ∑' p, wave E B L Z s p := by
  let S := spectrum E B L Z h
  have hi : Integrable (damp s) (Measure.sum (atoms E B L Z)) := damp_int S hs
  change (∫ x, damp s x ∂Measure.sum (atoms E B L Z)) = _
  rw [integral_sum_measure hi]
  congr 1
  funext p
  simp [atoms, integral_smul_measure, ENNReal.toReal_ofReal (up_bounds E B L hz p).1, wave]

private theorem summable_wave (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) :
    Summable (wave E B L Z s) := by
  apply Summable.of_nonneg_of_le (fun p => mul_nonneg (up_bounds E B L hz p).1 (Real.exp_pos _).le) _ h
  exact fun p => (mul_le_of_le_one_right (up_bounds E B L hz p).1 (damp_le hs _)).trans (up_bounds E B L hz p).2

private theorem decompose (E : I → ℝ) (B : I → I → ℂ) (L Z s : ℝ) (p : I × I) :
    term E B L Z s p = level E B L Z p + wave E B L Z s p + wave E (adj B) L Z (L-s) p.swap := by
  rcases lt_trichotomy (E p.1) (E p.2) with h|h|h
  · simp only [wave,level,rising,Prod.fst_swap,Prod.snd_swap,h,h.ne,if_true,if_false,
      not_lt.mpr h.le,zero_mul,add_zero,zero_add,major,min_eq_left h.le,
      damp,max_eq_left (sub_nonneg.mpr h.le),term]
    rw [show -(L-s)*E p.1-s*E p.2 = -L*E p.1+(-s*(E p.2-E p.1)) by ring,Real.exp_add]
    ring
  · simp [term,wave,level,rising,major,h]
    congr 3
    ring
  · simp only [wave,level,rising,Prod.fst_swap,Prod.snd_swap,h,h.ne',if_true,if_false,
      not_lt.mpr h.le,zero_mul,add_zero,zero_add,major,min_eq_left h.le,
      adj,norm_star,damp,max_eq_left (sub_nonneg.mpr h.le),term]
    rw [show -(L-s)*E p.1-s*E p.2 = -L*E p.2+(-(L-s)*(E p.1-E p.2)) by ring,Real.exp_add]
    ring

theorem oriented_trace [Countable I] (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) (hL : s ≤ L) :
    spectralTrace E B L Z s = (∑' p, level E B L Z p) + heat (spectrum E B L Z h) s +
      heat (spectrum E (adj B) L Z (summable_adj E B L Z h)) (L-s) := by
  have he : Summable (level E B L Z) := by
    apply Summable.of_nonneg_of_le _ _ h <;> intro p <;> unfold level <;> split <;> simp [major_nn E B L hz]
  have hw := summable_wave E B L Z hz h hs
  have ha := summable_wave E (adj B) L Z hz (summable_adj E B L Z h) (sub_nonneg.mpr hL)
  have hasw : Summable (fun p : I × I => wave E (adj B) L Z (L-s) p.swap) :=
    (Equiv.prodComm I I).summable_iff.mpr ha
  unfold spectralTrace
  simp_rw [decompose]
  rw [(he.add hw).tsum_add hasw,he.tsum_add hw,heat_spectrum _ _ _ _ hz _ hs,
    heat_spectrum _ _ _ _ hz _ (sub_nonneg.mpr hL)]
  congr 1
  exact (Equiv.prodComm I I).tsum_eq _

theorem adjoint_reflection (E : I → ℝ) (B : I → I → ℂ) (L Z s : ℝ) :
    spectralTrace E (adj B) L Z s = spectralTrace E B L Z (L-s) := by
  unfold spectralTrace
  calc
    _ = ∑' p : I × I, term E B L Z (L-s) p.swap := by
      apply tsum_congr
      intro p
      unfold term
      simp only [adj,norm_star,Prod.fst_swap,Prod.snd_swap]
      congr 3
      ring
    _ = _ := (Equiv.prodComm I I).tsum_eq _

theorem combined_trace [Countable I] (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) (hL : s ≤ L) :
    spectralTrace E B L Z s + spectralTrace E (adj B) L Z s =
      reading (spectrum E B L Z h + spectrum E (adj B) L Z (summable_adj E B L Z h))
        (2 * ∑' p, level E B L Z p) L s := by
  let S := spectrum E B L Z h
  let T := spectrum E (adj B) L Z (summable_adj E B L Z h)
  have add (x : ℝ) (hx : 0 ≤ x) : heat (S+T) x = heat S x + heat T x :=
    integral_add_measure (damp_int S hx) (damp_int T hx)
  rw [adjoint_reflection,oriented_trace E B L Z hz h hs hL,
    oriented_trace E B L Z hz h (sub_nonneg.mpr hL) (by linarith),sub_sub_cancel]
  change _ = reading (S+T) _ L s
  rw [reading,add s hs,add (L-s) (sub_nonneg.mpr hL)]
  dsimp [S,T]
  ring

/-- Thermal trace-class weights and uniform squared row/column norms give
an absolutely summable majorant, with no lower bound on transition energies. -/
theorem summable_major_of_rows_and_columns (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (hp : Summable (fun i => Real.exp (-L*E i))) {M : ℝ}
    (row : ∀ i, Summable (fun j => ‖B i j‖^2))
    (col : ∀ j, Summable (fun i => ‖B i j‖^2))
    (br : ∀ i, (∑' j, ‖B i j‖^2) ≤ M) (bc : ∀ j, (∑' i, ‖B i j‖^2) ≤ M) :
    Summable (major E B L Z) := by
  let w (i : I) := Real.exp (-L*E i) / Z
  have hw : Summable w := hp.div_const Z
  have wnn (i) : 0 ≤ w i := div_nonneg (Real.exp_pos _).le hz
  have rows (A : I → I → ℂ) (r : ∀ i, Summable (fun j => ‖A i j‖^2))
      (b : ∀ i, (∑' j, ‖A i j‖^2) ≤ M) :
      Summable (fun p : I × I => w p.1 * ‖A p.1 p.2‖^2) := by
    let f (p : I × I) := w p.1 * ‖A p.1 p.2‖^2
    have fnn : 0 ≤ f := fun p => mul_nonneg (wnn p.1) (sq_nonneg ‖A p.1 p.2‖)
    apply (summable_prod_of_nonneg (f := f) fnn).mpr
    constructor
    · intro i
      exact (r i).mul_left (w i)
    · change Summable (fun i : I => ∑' j : I, w i * ‖A i j‖^2)
      simp_rw [tsum_mul_left]
      apply Summable.of_nonneg_of_le _ _ (hw.mul_right M)
      · exact fun i => mul_nonneg (wnn i) (tsum_nonneg fun j => sq_nonneg ‖A i j‖)
      · exact fun i => mul_le_mul_of_nonneg_left (b i) (wnn i)
  have r := rows B row br
  have c := rows (fun j i => B i j) col bc
  have c' : Summable (fun p : I × I => w p.2 * ‖B p.1 p.2‖^2) := (Equiv.prodComm I I).summable_iff.mpr c
  apply Summable.of_nonneg_of_le (major_nn E B L hz) _ (r.add c')
  intro p
  have nn := sq_nonneg ‖B p.1 p.2‖
  rcases le_total (E p.1) (E p.2) with h|h
  · rw [major,min_eq_left h, mul_div_right_comm]
    exact le_add_of_nonneg_right (mul_nonneg (wnn _) nn)
  · rw [major,min_eq_right h, mul_div_right_comm]
    exact le_add_of_nonneg_left (mul_nonneg (wnn _) nn)

/-- For a bounded insertion on a complex Hilbert space, Bessel's inequality
supplies both row and column estimates. A full energy eigenbasis is used
when interpreting these coefficients as the entire Gibbs trace. -/
theorem summable_major_of_bounded_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : I → H) (hv : Orthonormal ℂ v)
    (A : H →L[ℂ] H) (E : I → ℝ) (L Z : ℝ) (hz : 0 ≤ Z)
    (hp : Summable (fun i => Real.exp (-L*E i))) :
    Summable (major E (fun i j => inner ℂ (v i) (A (v j))) L Z) := by
  have flip (i j) : ‖inner ℂ (v i) (A (v j))‖ = ‖inner ℂ (v j) (A.adjoint (v i))‖ := by
    rw [← A.adjoint_inner_left]
    exact norm_inner_symm ..
  have bound (T : H →L[ℂ] H) (i : I) : ‖T (v i)‖^2 ≤ ‖T‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [hv.1 i,mul_one] using T.le_opNorm (v i)
  apply summable_major_of_rows_and_columns _ _ _ _ hz hp (M := max (‖A‖^2) (‖A.adjoint‖^2))
  · intro i
    simp_rw [flip]
    exact hv.inner_products_summable _
  · exact fun j => hv.inner_products_summable _
  · intro i
    simp_rw [flip]
    exact ((hv.tsum_inner_products_le _).trans (bound _ _)).trans (le_max_right ..)
  · exact fun j => ((hv.tsum_inner_products_le _).trans (bound _ _)).trans (le_max_left ..)

theorem partition_pos [Nonempty I] (E : I → ℝ) (L : ℝ)
    (hp : Summable (fun i => Real.exp (-L*E i))) : 0 < partition E L :=
  hp.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary I) (Real.exp_pos _)

theorem summable_thermal (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) (hL : s ≤ L) :
    Summable (term E B L Z s) := by
  apply Summable.of_nonneg_of_le (fun p => by unfold term; positivity) _ h
  intro p
  apply div_le_div_of_nonneg_right _ hz
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_left (min_le_left (E p.1) (E p.2)) (sub_nonneg.mpr hL)
  have v := mul_le_mul_of_nonneg_left (min_le_right (E p.1) (E p.2)) hs
  linarith

private theorem star_weight (z : ℂ) (a : ℝ) :
    (z * ((a : ℂ) * star z)).re = a * ‖z‖^2 := by
  rw [mul_left_comm,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- In a complete energy eigenbasis the diagonal series of the genuine
operator product converges to the double spectral sum. Only the two heat
operators at the indicated times and the one Gibbs partition are required. -/
theorem gibbs_operator_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : HilbertBasis I ℂ H) (A D₀ D₁ : H →L[ℂ] H)
    (E : I → ℝ) (L s : ℝ) (hs : 0 ≤ s) (hL : s ≤ L)
    (hp : Summable (fun i => Real.exp (-L*E i)))
    (d₀ : ∀ i x, inner ℂ (v i) (D₀ x) =
      (Real.exp (-(L-s)*E i) : ℂ) * inner ℂ (v i) x)
    (d₁ : ∀ i x, inner ℂ (v i) (D₁ x) =
      (Real.exp (-s*E i) : ℂ) * inner ℂ (v i) x) :
    HasSum (fun i => (inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))).re / partition E L)
      (spectralTrace E (fun i j => inner ℂ (v i) (A (v j))) L (partition E L) s) := by
  let B (i j : I) := inner ℂ (v i) (A (v j))
  let Z := partition E L
  have hz : 0 ≤ Z := tsum_nonneg fun _ => (Real.exp_pos _).le
  have summ := summable_thermal E B L Z hz
    (summable_major_of_bounded_operator v v.orthonormal A E L Z hz hp) hs hL
  have row (i : I) : (∑' j, term E B L Z s (i,j)) =
      (inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))).re / Z := by
    let w := A.adjoint (v i)
    have wj (j : I) : inner ℂ (v j) w = star (B i j) := by
      rw [show inner ℂ (v j) w = inner ℂ (A (v j)) (v i) from A.adjoint_inner_right ..]
      exact (inner_conj_symm (A (v j)) (v i)).symm
    have one (j : I) : (inner ℂ w (v j) * inner ℂ (v j) (D₁ w)).re =
        Real.exp (-s*E j) * ‖B i j‖^2 := by
      rw [d₁,wj,show inner ℂ w (v j) = B i j from A.adjoint_inner_left ..,star_weight]
    have hsum := RCLike.hasSum_re ℂ (v.hasSum_inner_mul_inner w (D₁ w))
    change HasSum (fun j => (inner ℂ w (v j) * inner ℂ (v j) (D₁ w)).re) (inner ℂ w (D₁ w)).re at hsum
    simp_rw [one] at hsum
    calc
      _ = ∑' j, Real.exp (-(L-s)*E i) * (Real.exp (-s*E j) * ‖B i j‖^2) / Z := by
        apply tsum_congr
        intro j
        unfold term
        rw [show -(L-s)*E i-s*E j = -(L-s)*E i+(-s*E j) by ring,Real.exp_add]
        ring
      _ = Real.exp (-(L-s)*E i) * (inner ℂ w (D₁ w)).re / Z :=
        ((hsum.mul_left (Real.exp (-(L-s)*E i))).div_const Z).tsum_eq
      _ = _ := by
        rw [d₀,← A.adjoint_inner_left]
        simp only [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change HasSum (fun i => (inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))).re / Z) (∑' p, term E B L Z s p)
  rw [summ.tsum_prod]
  have e : (fun i => (inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))).re / Z) =
      (fun i => ∑' j, term E B L Z s (i,j)) := funext fun i => (row i).symm
  rw [e]
  exact summ.prod.hasSum

/-- The imaginary part of every Gibbs diagonal is zero. Thus the
positive reading identifies the complex trace itself. -/
theorem gibbs_operator_trace_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : HilbertBasis I ℂ H) (A D₀ D₁ : H →L[ℂ] H)
    (E : I → ℝ) (L s : ℝ) (hs : 0 ≤ s) (hL : s ≤ L)
    (hp : Summable (fun i => Real.exp (-L*E i)))
    (d₀ : ∀ i x, inner ℂ (v i) (D₀ x) =
      (Real.exp (-(L-s)*E i) : ℂ) * inner ℂ (v i) x)
    (d₁ : ∀ i x, inner ℂ (v i) (D₁ x) =
      (Real.exp (-s*E i) : ℂ) * inner ℂ (v i) x) :
    HasSum (fun i => inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i))))) / (partition E L : ℂ))
      (spectralTrace E (fun i j => inner ℂ (v i) (A (v j))) L (partition E L) s : ℂ) := by
  have zero (w : H) : (inner ℂ w (D₁ w)).im = 0 := by
    have hi := RCLike.hasSum_im ℂ (v.hasSum_inner_mul_inner w (D₁ w))
    change HasSum (fun j => (inner ℂ w (v j) * inner ℂ (v j) (D₁ w)).im) (inner ℂ w (D₁ w)).im at hi
    have entry (j : I) : (inner ℂ w (v j) * inner ℂ (v j) (D₁ w)).im = 0 := by
      rw [d₁,show inner ℂ (v j) w = star (inner ℂ w (v j)) from (inner_conj_symm (v j) w).symm,
        mul_left_comm,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_im]
    simpa only [entry,tsum_zero] using hi.tsum_eq.symm
  have h := gibbs_operator_trace v A D₀ D₁ E L s hs hL hp d₀ d₁
  have hc := (RCLike.hasSum_ofReal (𝕜 := ℂ)).mpr h
  let k (i : I) := inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))
  have kr (i : I) : ((k i).re : ℂ) = k i := by
    apply Complex.ext
    · rfl
    · change 0 = (inner ℂ (v i) (D₀ (A (D₁ (A.adjoint (v i)))))).im
      rw [d₀,← A.adjoint_inner_left]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero,zero_mul,mul_zero,add_zero]
  have e (i : I) : k i / (partition E L : ℂ) = (((k i).re / partition E L : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,kr]
  change HasSum (fun i => k i / (partition E L : ℂ)) _
  simp_rw [e]
  exact hc

theorem coefficient_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : I → H) (A : H →L[ℂ] H) :
    (fun i j => inner ℂ (v i) (A.adjoint (v j))) = adj (fun i j => inner ℂ (v i) (A (v j))) := by
  funext i j
  rw [A.adjoint_inner_right]
  exact (inner_conj_symm (A (v i)) (v j)).symm

theorem forward_atom_pos (E : I → ℝ) (B : I → I → ℂ) (L : ℝ) {Z : ℝ} (hz : 0 < Z)
    (i j : I) (h : E i < E j) (hb : B i j ≠ 0) :
    0 < forward E B L Z {E j - E i} := by
  rw [forward,Measure.sum_apply _ (measurableSet_singleton _)]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum (a := (i,j)))
  simp [atoms,rising,h,major,ENNReal.ofReal_pos,
    div_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hb))) hz]

theorem combined_atom_pos (E : I → ℝ) (B : I → I → ℂ) (L : ℝ) {Z : ℝ} (hz : 0 < Z)
    (i j : I) (h : E i < E j) (hb : B i j ≠ 0 ∨ B j i ≠ 0) :
    0 < (forward E B L Z + forward E (adj B) L Z) {E j - E i} := by
  rw [Measure.add_apply]
  rcases hb with hb|hb
  · exact lt_of_lt_of_le (forward_atom_pos E B L hz i j h hb) le_self_add
  · exact lt_of_lt_of_le (forward_atom_pos E (adj B) L hz i j h (by simpa [adj] using hb)) le_add_self

section Finite
variable [Fintype I] [DecidableEq I]

def gibbsDiagonal (E : I → ℝ) (s : ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => (Real.exp (-s*E i) : ℂ))

/-- Finite-dimensional identification with the matrix trace of the actual
two-insertion product, including the Gibbs partition normalization. -/
theorem matrix_trace (E : I → ℝ) (B : Matrix I I ℂ) (L s : ℝ) :
    ((gibbsDiagonal E (L-s) * B * gibbsDiagonal E s * B.conjTranspose).trace).re / partition E L =
      spectralTrace E B L (partition E L) s := by
  classical
  have entry (i j : I) : ((gibbsDiagonal E (L-s) * B * gibbsDiagonal E s) i j *
      B.conjTranspose j i).re =
      Real.exp (-(L-s)*E i - s*E j) * ‖B i j‖^2 := by
    rw [gibbsDiagonal,gibbsDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
    change (((Real.exp (-(L-s)*E i) : ℂ) * B i j * (Real.exp (-s*E j) : ℂ)) *
      star (B i j)).re = _
    rw [show ((Real.exp (-(L-s)*E i) : ℂ)*B i j*(Real.exp (-s*E j) : ℂ))*star (B i j) =
        (((Real.exp (-(L-s)*E i) : ℂ)*(Real.exp (-s*E j) : ℂ))*(B i j*star (B i j))) by ring]
    rw [Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq,← Real.exp_add]
    congr 2
    ring
  simp only [spectralTrace,tsum_fintype,Fintype.sum_prod_type,term,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Complex.re_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· / partition E L) (entry i j)
end Finite

end
end YangMillsOrientedTransitions
