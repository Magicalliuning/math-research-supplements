import Mathlib

namespace YangMillsElectricWindow
open Finset Filter
open scoped Topology
noncomputable section

/-- A bounded relative kernel error controls the whole test space in its
physical L² norm, including tests supported on a single rare spin. -/
theorem relative_form {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (K : ι → ι → ℝ)
    (η : ℝ) (hp : ∀ i ∈ s, 0≤p i) (hη : 0≤η)
    (prob : ∑ i ∈ s, p i ≤ 1)
    (err : ∀ i ∈ s, ∀ j ∈ s, |K i j| ≤ η*(p i*p j)) :
    |∑ i ∈ s, ∑ j ∈ s, f i*f j*K i j| ≤ η*∑ i ∈ s, p i*(f i)^2 := by
  have point (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      |f i*f j*K i j| ≤ η/2*((p i*(f i)^2)*p j+p i*(p j*(f j)^2)) := by
    simp only [abs_mul]
    have q := mul_le_mul_of_nonneg_left (err i hi j hj) (mul_nonneg (abs_nonneg (f i)) (abs_nonneg (f j)))
    have w := mul_nonneg (mul_nonneg hη (mul_nonneg (hp i hi) (hp j hj))) (sq_nonneg (|f i|-|f j|))
    ring_nf at w
    simp only [sq_abs] at w
    nlinarith only [q,w] 
  have first := (Finset.abs_sum_le_sum_abs _ s).trans (Finset.sum_le_sum (fun i (_ : i ∈ s) =>
    Finset.abs_sum_le_sum_abs (fun j => f i*f j*K i j) s))
  apply first.trans
  apply (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => point i hi j hj))).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  have nn : 0 ≤ ∑ i ∈ s, p i*(f i)^2 := Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  nlinarith only [mul_nonneg (mul_nonneg hη nn) (sub_nonneg.mpr prob)]

/-- The quadratic radial Hermite term acts as a rank-one form. -/
theorem leading_form {ι : Type*} (s : Finset ι) (p f h : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i*f j*(a*(p i*h i)*(p j*h j))) =
      a*(∑ i ∈ s, f i*(p i*h i))^2 := by
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Relative convergence is valid at the bottom spin too, as soon as
the *per degeneracy* one-time weights have a common positive lower bound. -/
theorem to_relative {α b p q ref dx : ℝ} (hα : 0≤α) (hb : 0<b)
    (hp : b≤p) (hq : b≤q) (difference : |dx-ref*(p*q)|≤α) :
    |dx/(p*q)-ref| ≤ α/b^2 := by
  have hpq : 0<p*q := mul_pos (hb.trans_le hp) (hb.trans_le hq)
  rw [div_sub' hpq.ne',mul_comm (p*q) ref,abs_div,abs_of_pos hpq]
  apply (div_le_div_iff₀ hpq (sq_pos_of_pos hb)).mpr
  have bb : b^2≤p*q := by rw [pow_two]; exact mul_le_mul hp hq hb.le (hb.le.trans hp)
  exact (mul_le_mul_of_nonneg_right difference (sq_nonneg b)).trans
    (mul_le_mul_of_nonneg_left bb hα)

/-- Pass from a lattice lag fixed first, with its own onset of validity,
to any diverging physical-time sampling sequence by monotonicity. -/
theorem vanishes_at_late_times (cost : ℕ → ℕ → ℝ) (bound : ℕ → ℝ) (k : ℕ → ℕ)
    (nn : ∀ D n, 0≤cost D n) (ht : Tendsto bound atTop (𝓝 0))
    (fixed : ∀ n, ∀ ε>0, ∀ᶠ D in atTop, cost D n≤bound n+ε)
    (late : ∀ n, ∀ᶠ D in atTop, cost D (k D)≤cost D n) :
    Tendsto (fun D => cost D (k D)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := ((ht.eventually (gt_mem_nhds (half_pos he))).and
    (Eventually.of_forall fun _ : ℕ => True.intro)).exists
  filter_upwards [fixed n (ε/2) (half_pos he),late n] with D hd hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn D _)]
  linarith [hn.1]

end
end YangMillsElectricWindow
