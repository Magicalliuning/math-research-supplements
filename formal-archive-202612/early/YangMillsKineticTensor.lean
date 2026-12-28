import YangMillsWilsonTransfer

/-! Finite-coordinate tensorization of a centered Hilbert-space contraction.
For product Haar space the projection at a coordinate is the conditional
mean in that coordinate. The inputs below are operator identities, rather
than estimates on a spanning family of individual observables. -/

namespace YangMillsKineticTensor

noncomputable section
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- One coordinate kinetic operator and its orthogonal mean. The kinetic
operator preserves the mean and fixes all vectors independent of its coordinate. -/
structure Layer (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  kinetic : H →L[𝕜] H
  mean : H →L[𝕜] H
  idempotent (v : H) : mean (mean v) = mean v
  symmetric (x y : H) : inner 𝕜 (mean x) y = inner 𝕜 x (mean y)
  fixesMean (v : H) : kinetic (mean v) = mean v
  preservesMean (v : H) : mean (kinetic v) = mean v

private theorem split_norm (L : Layer 𝕜 H) (v : H) :
    ‖v‖ ^ 2 = ‖L.mean v‖ ^ 2 + ‖v - L.mean v‖ ^ 2 := by
  have h := L.symmetric (L.mean v) v
  rw [L.idempotent] at h
  have ho : inner 𝕜 (L.mean v) (v - L.mean v) = 0 := by
    rw [inner_sub_right, h, sub_self]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [show L.mean v + (v - L.mean v) = v by abel] at he
  simpa only [pow_two] using he

def kineticProduct : List (Layer 𝕜 H) → H →L[𝕜] H
  | [] => ContinuousLinearMap.id 𝕜 H
  | a :: s => a.kinetic.comp (kineticProduct s)

def fullMean : List (Layer 𝕜 H) → H →L[𝕜] H
  | [] => ContinuousLinearMap.id 𝕜 H
  | a :: s => (fullMean s).comp a.mean

/-- The mean and the kinetic operator in distinct coordinates commute.
The order of a list allows using only the pairs required by the proof. -/
def Compatible (L M : Layer 𝕜 H) : Prop :=
  ∀ v, L.mean (M.kinetic v) = M.kinetic (L.mean v)

private theorem commute_product (a : Layer 𝕜 H) (s : List (Layer 𝕜 H))
    (hc : ∀ b ∈ s, Compatible a b) (v : H) :
    a.mean (kineticProduct s v) = kineticProduct s (a.mean v) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change a.mean (b.kinetic (kineticProduct s v)) = b.kinetic (kineticProduct s (a.mean v))
    rw [hc b (List.mem_cons_self), ih (fun c h => hc c (List.mem_cons_of_mem _ h))]

/-- The centered one-coordinate contraction implies nonexpansion before centering. -/
theorem nonexpansive_of_centered (a : Layer 𝕜 H) {r : ℝ} (hr' : r ≤ 1)
    (h : ∀ v, a.mean v = 0 → ‖a.kinetic v‖ ≤ r * ‖v‖) (v : H) :
    ‖a.kinetic v‖ ≤ ‖v‖ := by
  have hzero : a.mean (v - a.mean v) = 0 := by rw [map_sub, a.idempotent, sub_self]
  have hk := (h _ hzero).trans (mul_le_of_le_one_left (norm_nonneg _) hr')
  rw [map_sub, a.fixesMean] at hk
  have ho := split_norm a (a.kinetic v)
  rw [a.preservesMean] at ho
  have hs := split_norm a v
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (a.kinetic v - a.mean v)]) hk,
    norm_nonneg v, norm_nonneg (a.kinetic v)]

private theorem product_nonexpansive (s : List (Layer 𝕜 H)) {r : ℝ} (hr' : r ≤ 1)
    (h : ∀ a ∈ s, ∀ v, a.mean v = 0 → ‖a.kinetic v‖ ≤ r * ‖v‖) (v : H) :
    ‖kineticProduct s v‖ ≤ ‖v‖ := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    exact (nonexpansive_of_centered a hr' (h a List.mem_cons_self) _).trans
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- The finite product has the common one-coordinate contraction factor on the
orthogonal complement of fully averaged functions. No factor of the number of
coordinates occurs, and no joint diagonalization is assumed. -/
theorem centered_product_bound (s : List (Layer 𝕜 H)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hc : s.Pairwise Compatible)
    (h : ∀ a ∈ s, ∀ v, a.mean v = 0 → ‖a.kinetic v‖ ≤ r * ‖v‖)
    (v : H) (hv : fullMean s v = 0) : ‖kineticProduct s v‖ ≤ r * ‖v‖ := by
  induction s generalizing v with
  | nil =>
    change v = 0 at hv
    simp [hv, kineticProduct]
  | cons a s ih =>
    obtain ⟨hcomm,htail⟩ := List.pairwise_cons.mp hc
    have hs : ∀ b ∈ s, ∀ w, b.mean w = 0 → ‖b.kinetic w‖ ≤ r * ‖w‖ :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    let K := kineticProduct s
    have he (w : H) : a.mean (K w) = K (a.mean w) := commute_product a s hcomm w
    have h₁ : ‖K (a.mean v)‖ ≤ r * ‖a.mean v‖ := ih htail hs _ hv
    have hz : a.mean (K (v-a.mean v)) = 0 := by
      rw [he, map_sub, a.idempotent, sub_self, map_zero]
    have h₂ : ‖a.kinetic (K (v-a.mean v))‖ ≤ r * ‖v-a.mean v‖ :=
      (h a List.mem_cons_self _ hz).trans (mul_le_mul_of_nonneg_left
        (product_nonexpansive s hr' hs _) hr)
    have hout := split_norm a (a.kinetic (K v))
    rw [a.preservesMean, he] at hout
    have hfix : a.kinetic (K (a.mean v)) = K (a.mean v) := by
      rw [← he, a.fixesMean]
    rw [map_sub, map_sub, hfix] at h₂
    change ‖a.kinetic (K v)‖ ≤ _
    have hh₁ := mul_self_le_mul_self (norm_nonneg _) h₁
    have hh₂ := mul_self_le_mul_self (norm_nonneg _) h₂
    have hsq : ‖a.kinetic (K v)‖ ^ 2 ≤ (r * ‖v‖)^2 := by
      rw [hout, mul_pow, split_norm a v]
      nlinarith [hh₁,hh₂]
    exact le_of_sq_le_sq hsq (mul_nonneg hr (norm_nonneg _))

theorem product_preserves_full_mean (s : List (Layer 𝕜 H)) (hc : s.Pairwise Compatible)
    (v : H) : fullMean s (kineticProduct s v) = fullMean s v := by
  induction s generalizing v with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨hcomm,htail⟩ := List.pairwise_cons.mp hc
    change fullMean s (a.mean (a.kinetic (kineticProduct s v))) = fullMean s (a.mean v)
    rw [a.preservesMean, commute_product a s hcomm, ih htail]

/-- Iterating pure kinetic time steps, including a mesh-dependent physical
block, preserves the centered space and raises the dimension-free rate to n. -/
theorem centered_power_bound (s : List (Layer 𝕜 H)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hc : s.Pairwise Compatible)
    (h : ∀ a ∈ s, ∀ v, a.mean v = 0 → ‖a.kinetic v‖ ≤ r * ‖v‖)
    (v : H) (hv : fullMean s v = 0) (n : ℕ) :
    ‖(kineticProduct s : H → H)^[n] v‖ ≤ r ^ n * ‖v‖ := by
  have hzero (j : ℕ) : fullMean s ((kineticProduct s : H → H)^[j] v) = 0 := by
    induction j with
    | zero => exact hv
    | succ j ih => rw [Function.iterate_succ_apply', product_preserves_full_mean s hc, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (centered_product_bound s hr hr' hc h _ (hzero n)).trans <| by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hr

section Wilson
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer MeasureTheory
variable {g : GaugeGroup} {l : ℕ+}

/-- Direct identification on a finite sum of elementary tensors for the original
Wilson temporal kernel with integrated temporal links. Only their sum must be
gauge-invariant. The kinetic operator here has no spatial half-weights. -/
theorem wilson_tensor_sum {ι : Type*} [Fintype ι] (C : WilsonFamily g) {β : ℝ}
    (hβ : 0 ≤ β) (U : Slice g l) (f : ι → SpatialEdge l → g.image → ℝ)
    (hg : GaugeInvariant (fun V => ∑ i, ∏ e, f i e (V e)))
    (hm : Measurable (fun V : Slice g l => ∑ i, ∏ e, f i e (V e)))
    {b : ℝ} (hb : ∀ V : Slice g l, |∑ i, ∏ e, f i e (V e)| ≤ b)
    (hi : ∀ i, Integrable (fun X : Slice g l =>
      ∏ e, incrementWeight β (X e) * f i e (X e * U e)) (boundaryHaar C l)) :
    (∫ V, slabWeight C β U V * (∑ i, ∏ e, f i e (V e)) ∂boundaryHaar C l) =
      ∑ i, ∏ e, ∫ x, incrementWeight β x * f i e (x * U e) ∂C.haar := by
  classical
  let : IsProbabilityMeasure C.haar := C.probability
  rw [slab_convolution C hβ U _ hg hm hb]
  simp_rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ =>
    integral_fintype_prod_eq_prod (μ := fun _ : SpatialEdge l => C.haar)
      (fun e x => incrementWeight β x * f i e (x * U e)))

end Wilson

end
end YangMillsKineticTensor

