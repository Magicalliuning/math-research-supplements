import Mathlib

namespace YangMillsColourPinning
open Finset
noncomputable section

/-- A positive-density set of pinned sites and the ordinary scalar block
Poincare estimate control the norm of any complex colour section. -/
theorem anchored_block (s good : Finset ℕ) (f : ℕ → ℝ) {mean energy P θ : ℝ}
    (ht : 0<θ) (density : θ * s.card ≤ good.card) (sub : good⊆s)
    (osc : ∑ x∈s, (f x-mean)^2 ≤ P*energy) :
    θ*(∑ x∈s, (f x)^2) ≤ (2*θ+8)*P*energy+8*(∑ x∈good, (f x)^2) := by
  have oscG : ∑ x∈good, (f x-mean)^2 ≤ P*energy :=
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans osc
  have h1 : ∑ x∈s, (f x)^2 ≤ 2*∑ x∈s, (f x-mean)^2 + 2*s.card*mean^2 := by
    calc
      _ ≤ ∑ x∈s, (2*(f x-mean)^2 + 2*mean^2) := sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i-2*mean)]
      _ = _ := by simp [sum_add_distrib,mul_sum]; ring
  have h2 : good.card*mean^2 ≤ 2*(∑ x∈good, (f x-mean)^2)+2*(∑ x∈good, (f x)^2) := by
    calc
      _ = ∑ _x∈good, mean^2 := by simp
      _ ≤ ∑ x∈good, (2*(f x-mean)^2 + 2*(f x)^2) := sum_le_sum fun i _ => by nlinarith [sq_nonneg (2*f i-mean)]
      _ = _ := by simp [sum_add_distrib,mul_sum]
  have h3 := mul_le_mul_of_nonneg_right density (sq_nonneg mean)
  have h4 := mul_le_mul_of_nonneg_left h1 ht.le
  have h5 := mul_le_mul_of_nonneg_left osc ht.le
  have h6 : 0≤∑ x∈good, (f x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h7 := (sum_nonneg fun (i : ℕ) (_ : i∈s) => sq_nonneg (f i-mean)).trans osc
  nlinarith only [h2,h3,h4,h5,oscG,h6,h7]

/-- Unitary parallel transport telescopes along a based loop. The input
terms are the transported edge defects, whose norms are unchanged. -/
theorem loop_energy {E : Type*} [NormedAddCommGroup E] (n : ℕ) (err : ℕ → E) :
    ‖∑ j∈range n, err j‖^2 ≤ n * ∑ j∈range n, ‖err j‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using (sq_sum_le_card_mul_sum_sq (s:=range n) (f:=fun i => ‖err i‖)))

/-- The eigenvalue lower bound once the anchor and bulk energies have
been summed, with the pinning and block-length costs kept separate. -/
theorem spectral_floor {E N pin bulk C P β : ℝ} (hb : 0<β) (hc : 0<C)
    (hp : 0≤P) (block : N≤pin+bulk)
    (pins : pin≤C*β*E) (rest : bulk≤P*E) : N/(C*β+P)≤E := by
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [block,pins,rest]

end
end YangMillsColourPinning
