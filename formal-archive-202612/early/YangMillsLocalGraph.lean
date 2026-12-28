import YangMillsPacketLimit
import Mathlib

namespace YangMillsLocalGraph
open MeasureTheory Filter Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Topology
noncomputable section

/-- Optimize a geodesic log-density quadratic minorant. The slope may
depend on every exterior variable; the Hessian bound is shared. -/
theorem score_budget {P p K v : ℝ} (hp : 0<p) (hP : p≤P) (hK : 0<K)
    (minor : ∀ t : ℝ, Real.log p+v*t-K*t^2/2 ≤ Real.log P) :
    (p*v)^2 ≤ 2*K*P^2 := by
  have h := minor (v/K)
  have quad : v*(v/K)-K*(v/K)^2/2 = v^2/(2*K) := by field_simp; ring
  have first : v^2 ≤ (Real.log P-Real.log p)*(2*K) := by
    apply (div_le_iff₀ (by positivity)).mp
    linarith only [h,quad]
  rw [←Real.log_div (hp.trans_le hP).ne' hp.ne'] at first
  have lg := (Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hP) hp)).trans (by linarith : P/p-1≤P/p)
  have v2 := first.trans (mul_le_mul_of_nonneg_right lg (by positivity))
  have v3 := mul_le_mul_of_nonneg_right v2 (sq_nonneg p)
  have rhs : P/p*(2*K)*p^2=2*K*(p*P) := by field_simp
  rw [rhs] at v3
  nlinarith only [v3,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hK.le)
    (mul_nonneg (sub_nonneg.mpr hP) (hp.le.trans hP))]

/-- Weak mass convergence in fixed small windows, plus equicontinuity of
their densities, gives pointwise convergence even for rare orbit cells. -/
theorem density_from_averages (f : ℕ → ℝ) (v : ℝ) (a : ℝ → ℕ → ℝ)
    (b : ℝ → ℝ) (L : ℝ) (hl : 0≤L)
    (local_n : ∀ r>0, ∀ᶠ n in atTop, |f n-a r n| ≤ L*r)
    (local_lim : ∀ r>0, |b r-v| ≤ L*r)
    (mass : ∀ r>0, Tendsto (a r) atTop (𝓝 (b r))) :
    Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/(4*(L+1))
  have hr : 0<r := by dsimp [r]; positivity
  have small : L*r≤ε/4 := by
    have eq : (4*(L+1))*r=ε := by dsimp [r]; field_simp
    nlinarith only [eq,hr.le]
  filter_upwards [local_n r hr,Metric.tendsto_nhds.mp (mass r hr) (ε/4) (by positivity)] with n hn hm
  rw [Real.dist_eq] at hm ⊢
  have tri := abs_add_le (f n-a r n) (a r n-b r)
  have fin := abs_add_le (f n-b r) (b r-v)
  rw [sub_add_sub_cancel] at tri fin
  linarith [local_lim r hr]

/-- A finite net turns pointwise density convergence into uniform convergence
on the fixed graph chart. No rate of weak convergence is required. -/
theorem density_uniform {X : Type*} [PseudoMetricSpace X] (K : Set X)
    (f : ℕ → X → ℝ) (g : X → ℝ) {L : ℝ} (hL : 0≤L)
    (net : ∀ r>0, ∃ F : Finset X, ∀ x ∈ K, ∃ y ∈ F, dist x y≤r)
    (lf : ∀ n x y, |f n x-f n y|≤L*dist x y)
    (lg : ∀ x y, |g x-g y|≤L*dist x y)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |f n x-g x|<ε := by
  classical
  let r := ε/(4*(L+1))
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨F,hF⟩ := net r hr
  have pts : ∀ᶠ n in atTop, ∀ y ∈ F, |f n y-g y|<ε/4 :=
    F.eventually_all.mpr fun y _ => by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (lim y) (ε/4) (by positivity)
  filter_upwards [pts] with n hn x hx
  obtain ⟨y,hy,near⟩ := hF x hx
  have err : L*dist x y≤ε/4 := by
    have eq : (4*(L+1))*r=ε := by dsimp [r]; field_simp
    nlinarith only [eq,hr.le,mul_le_mul_of_nonneg_left near hL]
  have t := abs_add_le (f n x-f n y) (f n y-g y)
  have u := abs_add_le (f n x-g y) (g y-g x)
  rw [sub_add_sub_cancel] at t u
  have last := lg y x
  rw [dist_comm] at last
  linarith [lf n x y,hn y hy]

/-- A uniform estimate on a compact chart and a small complementary
projection control every state, without dividing by a tail probability. -/
theorem split_norm {X : Type*} [NormedAddCommGroup X] (v lo hi : X)
    {a b : ℝ} (decomp : v=lo+hi) (hlo : ‖lo‖≤a) (hhi : ‖hi‖≤b) :
    ‖v‖≤a+b := decomp ▸ (norm_add_le lo hi).trans (add_le_add hlo hhi)

end
end YangMillsLocalGraph
