import SignedBudget

/-! If the least mean of a pair is negative, compensate using a small
odd frame. A uniform bound is retained even for a nonsymmetric input. -/
noncomputable section
open Set MeasureTheory ConeRows
open OMA.S_finance_convex_body_complete_mixability
namespace SymmetricReserve
variable {d n k j r : ℕ} {K : Set (E d)} {μ ν : Measure (E d)}
    {f : Test d} {a m : ℝ}

def Margin (n : ℕ) (K : Set (E d)) (μ : Measure (E d)) (a : ℝ) : Prop :=
  ∀ f : Test d, SumTest n K f → ∀ v ∈ K, (∀ x ∈ K, 0 ≤ gap f (pair f v) x) →
    0 ≤ (1-a)*eval μ (gap f (pair f v)) + pair f v

theorem even_margin (hn : n=2*r) (hn' : 0 < n) (hk : ∀ x ∈ K, -x ∈ K)
    (μ : Measure (E d)) : Margin n K μ 1 := by
  intro f hf v hv _
  subst n
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : ∀ y ∈ fixedSum (0+2*r) K 0, 0 ≤ ∑ i, f (y i) := by
    rw [Nat.zero_add]; exact hf
  have hh := strip_pairs (f := f) v hv (hk v hv) 0 r 0 ht
    (0 : Fin 0 → E d) (by constructor <;> simp)
  have hvv : 0 ≤ (r:ℝ)*(f v+f (-v)) := by
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,sub_nonpos] using hh
  have he : 0 ≤ f v+f (-v) := nonneg_of_mul_nonneg_right hvv hr
  simp [pair,div_nonneg he (show (0:ℝ) ≤ 2 by norm_num)]

theorem Frame.pair_bound (h : Frame j K ν ν) (hn : n = j+1+2*r)
    (hf : SumTest n K f) (v : E d) (hv : v ∈ K) (hv' : -v ∈ K) :
    0 ≤ ((j:ℝ)+1) * (eval ν f - pair f v) + n * pair f v := by
  subst n
  have hb := h.bound (f := f) (b := 0-r*(f v+f (-v)))
    (strip_pairs v hv hv' (j+1) r 0 hf)
  unfold pair
  push_cast
  linarith

theorem frame_margin [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hn : n = j+1+2*r) (hk : ∀ x ∈ K, -x ∈ K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hsym : reflect ν = ν) (h : Frame j K ν ν)
    (hm : 0 < m) (hd : ENNReal.ofReal m • ν ≤ μ)
    (ha : (j:ℝ)+1 ≤ (n:ℝ)*m*(1-a)) (ha' : a ≤ 1) :
    Margin n K μ a := by
  intro f hf v hv hg
  let g := gap f (pair f v)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hvv := h.pair_bound hn hf v hv (hk v hv)
  rw [← gap_even hsym] at hvv
  have hl := eval_lower hs hg hm.le hd
  have hz : 0 ≤ eval ν g := by
    have hν : ∀ᵐ x ∂ν, x ∈ K := by
      have hh : ∀ᵐ x ∂(ENNReal.ofReal m • ν), x ∈ K := (ae_mono hd) hs
      rw [ae_iff,Measure.smul_apply,smul_eq_mul] at hh
      rw [ae_iff]
      exact (mul_eq_zero.mp hh).resolve_left (ENNReal.ofReal_pos.mpr hm).ne'
    exact integral_nonneg_of_ae (hν.mono fun x hx => hg x hx)
  change 0 ≤ (1-a)*eval μ g + pair f v
  have h₁ : m*eval ν g ≤ eval μ g := hl
  have h₂ : 0 ≤ ((j:ℝ)+1)*eval ν g + n*pair f v := hvv
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [h₂,mul_le_mul_of_nonneg_right ha hz,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le (sub_nonneg.mpr ha'))]

theorem margin_test [IsProbabilityMeasure μ] (hK : IsCompact K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂μ, x ∈ K) (he : reflect μ = μ)
    (ha : 0 ≤ a) (hm : Margin n K μ a) (hf : SumTest n K f) : 0 ≤ eval μ f := by
  obtain ⟨v,hv,hg⟩ := pair_min hK hz f
  have h := hm _ hf v hv hg
  have hg' : 0 ≤ eval μ (gap f (pair f v)) :=
    integral_nonneg_of_ae (hs.mono fun x hx => hg x hx)
  linarith only [gap_even he f (pair f v),h,mul_nonneg ha hg']

#print axioms even_margin
#print axioms frame_margin
#print axioms margin_test
end SymmetricReserve
