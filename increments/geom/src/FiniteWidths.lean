import CommonPrices
import Reduction

/-! An exact reduction with one fixed quadratic term. Coefficients
are absorbed by the linear forms and offsets. The tests involve only
finite lists and individual balanced tuples. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {d n : ℕ} {K : Set (V d)} {I : Type} [Fintype I]

def score (q : I → Cut d) (x : V d) := (∑ j, width (q j) x) - energy x

def Test (n : ℕ) (K : Set (V d)) : Prop :=
  ∀ (I : Type) [Fintype I] (q : I → Cut d),
    ∃ x ∈ fixedSum n K (n • center K),
      (∑ i, score q (x i)) ≤ (n:ℝ) * ∫ z, score q z ∂uniformOn K

lemma score_cont (q : I → Cut d) : Continuous (score q) :=
  (continuous_finsetSum _ fun i _ => width_cont (q i)).sub energy_cont

theorem exact_test (hk : IsConvexBody K) (h : Exact n K) : Test n K := by
  have := uniformOn_probability hk
  intro I _ q
  let t := ∫ z, score q z ∂uniformOn K
  have hf : Continuous fun z => score q z - t := (score_cont q).sub continuous_const
  have hz : (∫ z, score q z - t ∂uniformOn K) = 0 := by
    rw [integral_sub (int_on_body hk (score_cont q)) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    exact sub_self _
  obtain ⟨x,hx,hb⟩ := zero_observation hk h _ hf hz
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hb
  exact ⟨x,hx,sub_nonpos.mp hb⟩

lemma at_center (hk : IsConvexBody K) (q : Cut d) : pay K (some q) (center K) ≤ 0 := by
  have := uniformOn_probability hk
  change |q.1 (center K) - q.2| - (∫ x, |q.1 x - q.2| ∂uniformOn K) ≤ 0
  rw [sub_nonpos,← Real.norm_eq_abs]
  have hi := q.1.integrable_comp (id_int hk)
  have he : q.1 (center K)-q.2 = ∫ x, q.1 x - q.2 ∂uniformOn K := by
    rw [integral_sub hi (integrable_const _),q.1.integral_comp_comm (id_int hk),
      integral_const,probReal_univ,one_smul]
    rfl
  rw [he]
  exact norm_integral_le_integral_norm (fun x => q.1 x - q.2)

def weightE (q : Option (Cut d)) (w : ℝ) :=
  match q with
  | none => w
  | some _ => 0

def scaledCut (q : Option (Cut d)) (w c : ℝ) : Cut d :=
  match q with
  | none => (0,0)
  | some (L,t) => ((w/c) • L, (w/c)*t)

lemma split_price (q : Option (Cut d)) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (x : V d) :
    w * price q x = c * width (scaledCut q w c) x - weightE q w * energy x := by
  rcases q with _|⟨L,t⟩
  · simp [price,weightE,scaledCut,width]
  · change w * |L x - t| = c * |(w/c) * L x - (w/c)*t| - 0*energy x
    rw [zero_mul,sub_zero,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hw hc.le),
      ← mul_assoc,mul_div_cancel₀ _ hc.ne']

lemma scale_total (q : I → Option (Cut d)) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    {c : ℝ} (hc : 0 < c) (he : ∑ j, weightE (q j) (w j) = c) (x : V d) :
    (∑ j, w j * price (q j) x) = c * score (fun j => scaledCut (q j) (w j) c) x := by
  simp only [fun j => split_price (q j) hc (hw j) x,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,he,score,mul_sub]

lemma test_prices (hk : IsConvexBody K) (h : Test n K) : TestPrices n K := by
  have := uniformOn_probability hk
  intro I _ q w hw
  let c := ∑ j, weightE (q j) (w j)
  have hn (i) : 0 ≤ weightE (q i) (w i) := by
    have hi := hw i
    unfold weightE
    split <;> first | assumption | exact le_rfl
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hn i
  rcases hc.eq_or_lt with h0|hp
  · refine ⟨fun _ => center K,⟨fun _ => center_mem hk,by simp⟩,?_⟩
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    have he : weightE (q j) (w j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ => hn k)).mp
        h0.symm j (Finset.mem_univ _)
    cases hj : q j with
    | none =>
      rw [hj] at he
      change w j = 0 at he
      rw [he,zero_mul]
    | some u => exact mul_nonpos_of_nonneg_of_nonpos (hw j) (at_center hk u)
  let r (j : I) := scaledCut (q j) (w j) c
  have he (x) : (∑ j, w j * price (q j) x) = c * score r x := scale_total q w hw hp rfl x
  have he' : (∑ j, w j * ∫ y, price (q j) y ∂uniformOn K) =
      c * ∫ y, score r y ∂uniformOn K := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ =>
      (int_on_body hk (price_cont (q i))).const_mul (w i))]
    simp only [he]
  obtain ⟨x,hx,hb⟩ := h I r
  refine ⟨x,hx,?_⟩
  have eq (z) : (∑ j, w j * pay K (q j) z) =
      c * (score r z - ∫ y, score r y ∂uniformOn K) := by
    simp only [pay,mul_sub,Finset.sum_sub_distrib,he,he']
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hb)

/-- For each test the witness is a single tuple. The conclusion
assembles all directions, thresholds and rows into one probability. -/
theorem width_iff (hk : IsConvexBody K) (hn : 0 < n) : Test n K ↔ Exact n K :=
  ⟨fun h => (prices_exact hk hn).mp (test_prices hk h),exact_test hk⟩

theorem width_reduction : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → Test (d+1) K := by
  constructor
  · exact fun h d K hd hk => exact_test hk ((exact_iff K hk _).mpr (h d K _ hd hk le_rfl))
  intro h d K n hd hk hn
  let k := n - (d+1)
  rw [show n = d+k+1 by unfold k; omega]
  apply from_critical hk
  intro A ha
  exact (exact_iff A ha _).mp ((width_iff ha (by omega)).mp (h (d+k) A (by omega) ha))

end Wang.Width
