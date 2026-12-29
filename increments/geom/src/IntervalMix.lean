import Height

/- The two-coordinate instance gives a joint test for intervals of arbitrary
lengths when their midpoints sum to T and no length exceeds the sum of the rest. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {k : ℕ} {T : ℝ} {f : ℝ → ℝ}

def Tested (k : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Vec k, (∀ i, x i ∈ Icc (0:ℝ) 1) → ∑ i, x i = T → 0 ≤ ∑ i, f (x i)

def average (f : ℝ → ℝ) (b w : ℝ) := ∫ u in (0:ℝ)..1, f (b-w+w*u)

lemma avg_zero (f : ℝ → ℝ) (b : ℝ) : average f b 0 = f b := by
  simp [average, intervalIntegral.integral_const]

lemma avg_integral (f : ℝ → ℝ) (b w : ℝ) :
    w * average f b w = ∫ t in b-w..b, f t := by
  unfold average
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul f w (b-w),
    mul_zero, add_zero, mul_one, sub_add_cancel]

lemma avg_via_simple (hf : Continuous f) (b w : ℝ) :
    (∫ x, f (b-w+w*x 0) ∂simple 2) = average f b w := by
  have hc : Continuous (fun u : ℝ => f (b-w+w*u)) := by fun_prop
  have he := integral_map (φ := fun z : Vec 2 => z 0) (μ := simple 2)
    (measurable_pi_apply (0 : Fin 2)).aemeasurable hc.aestronglyMeasurable
  rw [Wang.beta_projection (d := 1) (by decide) 0, beta_integral] at he
  simpa only [dens, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, average] using he.symm

lemma interval_mix (hf : Continuous f) (ht : Tested k T f) {e : ℝ} (he : 0 ≤ e)
    (b w : Vec k) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) (min (b i) e))
    (hs : ∑ i, b i = T+e) (hl : ∑ i, w i = 2*e) :
    0 ≤ ∑ i, average f (b i) (w i) := by
  rcases he.eq_or_lt with h0|hp
  · have hz (i) : w i = 0 :=
      le_antisymm ((hw i).2.trans ((min_le_right _ e).trans_eq h0.symm)) (hw i).1
    simp only [hz, avg_zero]
    exact ht b hb (by rw [hs, ← h0, add_zero])
  let g := fun i (x : Vec 2) => f (b i - w i + w i * x 0)
  have hg (i) : Continuous (g i) := by unfold g; fun_prop
  have hc (i) : w i ∈ Icc (0:ℝ) e := ⟨(hw i).1,(hw i).2.trans (min_le_right _ e)⟩
  have hi (i) : (∫ x, g i x ∂simple 2) = average f (b i) (w i) :=
    avg_via_simple hf _ _
  simp_rw [← hi]
  refine weighted_test (m := 2) le_rfl w hp hc (by simpa using hl) g hg ?_
  intro z hz hz'
  apply ht (fun i => b i - w i + w i * z i 0)
  · intro i
    have hu := (hw i).2.trans (min_le_left _ e)
    obtain ⟨h₁,h₂⟩ := mem_unit (hz i) 0
    constructor
    · exact add_nonneg (sub_nonneg.mpr hu) (mul_nonneg (hw i).1 h₁)
    · linarith [mul_le_mul_of_nonneg_left h₂ (hw i).1, (hb i).2]
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, hl, hz']
    ring

lemma symmetric_interval (hk : 2 ≤ k) {u : ℝ} (hu : 2*u ≤ 1)
    (hf : Continuous f) (ht : Tested k (k*u) f) {s : ℝ} (hs : s ∈ Icc 0 u) :
    0 ≤ ∫ t in s..(2*u-s), f t := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 ≤ u-s := sub_nonneg.mpr hs.2
  let e := (k:ℝ)*(u-s)
  let b : Vec k := fun _ => 2*u-s
  let w : Vec k := fun _ => 2*(u-s)
  have hb (i) : b i ∈ Icc (0:ℝ) 1 := by
    dsimp [b]; constructor <;> linarith [hs.1,hs.2]
  have hw' (i) : w i ∈ Icc (0:ℝ) (min (b i) e) := by
    refine ⟨mul_nonneg (by norm_num) hw, le_min ?_ (mul_le_mul_of_nonneg_right hk' hw)⟩
    dsimp [w,b]; linarith [hs.1]
  have hsum : ∑ i, b i = (k:ℝ)*u+e := by
    simp only [b, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlen : ∑ i, w i = 2*e := by
    simp only [w, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hi := interval_mix hf ht (show 0 ≤ e by unfold e; positivity) b w hb hw' hsum hlen
  simp only [b,w,Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
  have hpos := nonneg_of_mul_nonneg_right hi (show 0 < (k:ℝ) by linarith)
  have he := mul_nonneg (show 0 ≤ 2*(u-s) by positivity) hpos
  rw [avg_integral, show 2*u-s-2*(u-s) = s by ring] at he
  exact he

end SimplexCone
