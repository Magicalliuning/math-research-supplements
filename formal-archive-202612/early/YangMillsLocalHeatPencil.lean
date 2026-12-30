import Mathlib
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace YangMillsLocalHeatPencil
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def weight (a x : ℝ) := (1-x)*(a-x)

/-- Three real Euclidean times implement the signed multiplier exactly. -/
theorem three_times (a x b : ℝ) :
    b*weight a x = a*b - (1+a)*(b*x) + b*x^2 := by unfold weight; ring

theorem negative_iff {a x : ℝ} (hx : x ≤ 1) :
    weight a x < 0 ↔ a < x ∧ x < 1 := by
  unfold weight
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h,g⟩|⟨h,_⟩)
    · exact ⟨by linarith,by linarith⟩
    · linarith
  · rintro ⟨h₁,h₂⟩; exact Or.inl ⟨by linarith,by linarith⟩

/-- Once its Laplace transform is analytic, a countable sampling set with
one interior accumulation point suffices for the uniqueness step. -/
theorem local_uniqueness {f : ℝ → ℝ} {S : Set ℝ} {s : ℝ} (hs : 0 < s)
    (ha : AnalyticOnNhd ℝ f (Ioi 0)) (acc : s ∈ closure (S \ {s}))
    (zeros : ∀ t ∈ S, f t = 0) : ∀ t > 0, f t = 0 := by
  apply ha.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_Ioi hs
  apply closure_mono _ acc
  intro t ht
  exact ⟨zeros t ht.1,ht.2⟩

/-- On each finite test space, after dividing out the null directions of
D₀, its unit sphere is compact. The strict pointwise quotient then gives
a strict numerical bound for that test space. -/
theorem finite_strict {V : Type*} [TopologicalSpace V] {K : Set V}
    (compact : IsCompact K) (nonempty : K.Nonempty) {r : V → ℝ}
    (cont : ContinuousOn r K) (strict : ∀ v ∈ K, r v < 1) :
    ∃ a < 1, ∀ v ∈ K, r v ≤ a := by
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn nonempty cont
  exact ⟨r x,strict _ hx,fun v hv => hmax hv⟩

/-- Strictness for each individual nonzero test. This does not assume a
gap or discreteness of the original positive spectrum. -/
theorem strict_reading {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x h : X → ℝ) (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1)
    (pos : 0 < ∫ p, (1-x p)*(h p)^2 ∂μ)
    (I₀ : Integrable (fun p => (1-x p)*(h p)^2) μ)
    (I₁ : Integrable (fun p => x p*((1-x p)*(h p)^2)) μ) :
    (∫ p, x p*((1-x p)*(h p)^2) ∂μ) < ∫ p, (1-x p)*(h p)^2 ∂μ := by
  let a := fun p => (1-x p)*(h p)^2
  let b := fun p => x p*a p
  have hab : ∀ p, b p ≤ a p := fun p => mul_le_of_le_one_left
    (mul_nonneg (sub_nonneg.mpr (hx p).2) (sq_nonneg _)) (hx p).2
  apply lt_of_le_of_ne (integral_mono I₁ I₀ hab)
  intro eqn
  have lim : (∫ p, (a p-b p) ∂μ) = 0 := by rw [integral_sub I₀ I₁]; exact sub_eq_zero.mpr eqn.symm
  have ae := (integral_eq_zero_iff_of_nonneg (fun p => sub_nonneg.mpr (hab p)) (I₀.sub I₁)).mp lim
  have za : a =ᵐ[μ] 0 := by
    filter_upwards [ae] with p hp
    change a p-b p=0 at hp
    have z : (1-x p)*a p=0 := by dsimp only [b] at hp; linarith
    rcases mul_eq_zero.mp z with e|e
    · dsimp only [a]; rw [e,zero_mul]; rfl
    · exact e
  exact pos.ne' (by simpa [a] using integral_congr_ae za)
end
end YangMillsLocalHeatPencil
