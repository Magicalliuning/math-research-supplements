import Mathlib.Tactic

/-! Finite parts of synchronizing a graph-valued mark.
Probabilistic lifting, information chain rule and countable limits are in the text. -/
namespace E86Sync
open Finset
noncomputable section

/-- A deterministic projection is unchanged under any finite supported choice. -/
theorem frozen {ι α β : Type*} [Fintype ι] (w : ι → ℝ)
    (P : ι → α → ℝ) (f : α → β) (g : ι → β)
    (h : ∀ i a, 0 < P i a → f a = g i)
    (pick : ι → α) (hp : ∀ i, 0 < P i (pick i)) (test : β → ℝ) :
    ∑ i, w i * test (f (pick i)) = ∑ i, w i * test (g i) := by
  exact Finset.sum_congr rfl fun i _ => by rw [h i _ (hp i)]

/-- A common seed preserves the complete graph distribution at every single site. -/
theorem seed {ι α U : Type*} [Fintype ι] [Fintype α] [Fintype U] [DecidableEq α]
    (w : ι → ℝ) (ν : U → ℝ) (P : ι → α → ℝ) (f : ι → U → α)
    (sample : ∀ i a, ∑ u, (if f i u = a then ν u else 0) = P i a)
    (test : α → ℝ) :
    ∑ i, w i * (∑ u, ν u * test (f i u)) =
      ∑ i, w i * (∑ a, P i a * test a) := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp_rw [← sample, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  simp

/-- Algebraic use of relative entropy for a one-sided thinning channel.
A latent one has conditional probability q, the retention probability is a. -/
def ent (x : ℝ) : ℝ := -x * Real.log x - (1-x)*Real.log (1-x)

theorem thin_identity (a q : ℝ) (ha : 0 < a) (hu : a < 1)
    (hq : 0 < q) (hm : q ≤ 1) :
    ent (a*q) - q*ent a =
    q * (-a*Real.log q - (1-a)*Real.log ((1-a*q)/(1-a))) -
    (1-q)*Real.log (1-a*q) := by
  have h : 0 < 1-a*q := by nlinarith
  unfold ent
  rw [Real.log_mul ha.ne' hq.ne', Real.log_div h.ne' (by linarith : 1-a ≠ 0)]
  ring

theorem thin_lower (a q : ℝ) (ha : 0 < a) (hu : a < 1)
    (hq : 0 ≤ q) (hm : q ≤ 1) :
    a*q*(1-q) ≤ ent (a*q) - q*ent a := by
  rcases hq.eq_or_lt with hn|hp
  · subst q
    simp [ent]
  rw [thin_identity a q ha hu hp hm]
  have hs : 0 < 1-a := by linarith
  have ht : 0 < 1-a*q := by nlinarith
  have lq := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) ha.le
  have lr := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ht hs)) hs.le
  rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at lr
  have hkl : 0 ≤ -a*Real.log q - (1-a)*Real.log ((1-a*q)/(1-a)) := by
    linarith
  have hc := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht)
    (sub_nonneg.mpr hm)
  nlinarith only [hc, mul_nonneg hq hkl]

theorem bit_error (q : ℝ) (hl : 0 ≤ q) (hu : q ≤ 1) :
    min q (1-q) ≤ 2*q*(1-q) := by
  rcases le_total q (1-q) with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem pooled_error {ι : Type*} [Fintype ι] (w q : ι → ℝ) (a budget : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (ha : 0 < a) (hu : a < 1)
    (cap : ∑ i, w i * (ent (a*q i) - q i * ent a) ≤ budget) :
    a * (∑ i, w i * min (q i) (1-q i)) ≤ 2 * budget := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 2 by norm_num))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := mul_le_mul_of_nonneg_left (bit_error _ (hq i).1 (hq i).2) ha.le
  have hx := thin_lower a _ ha hu (hq i).1 (hq i).2
  have hh : a * min (q i) (1-q i) ≤ 2 * (ent (a*q i) - q i*ent a) := by
    nlinarith only [he,hx]
  nlinarith only [mul_le_mul_of_nonneg_left hh (hw i)]

/-- The alternating perturbations are applied to complete graph marks. -/
theorem edge (a x y : ℝ) (ha : 0 < a) (hu : a < 1) :
    (1-a^2)*(((1+a*x)/(1+a))*((1-a*y)/(1-a))+
      ((1-a*x)/(1-a))*((1+a*y)/(1+a)))/2 + a^2*x*y = 1 := by
  have hp : 1+a ≠ 0 := by linarith
  have hm : 1-a ≠ 0 := by linarith
  field_simp
  ring

theorem bound (a p u v : ℝ) (ha : 0 < a) (hu : a < 1)
    (h : p = (1-a^2)*u + a^2*v) (h₁ : u ≤ p) (h₂ : v ≤ p) : v = p := by
  by_contra hn
  have hpos := mul_pos (sq_pos_of_pos ha) (sub_pos.mpr (lt_of_le_of_ne h₂ hn))
  have hnon := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith) (sub_nonneg.mpr h₁)
  nlinarith

end
end E86Sync

#print axioms E86Sync.frozen
#print axioms E86Sync.seed
#print axioms E86Sync.thin_identity
#print axioms E86Sync.thin_lower
#print axioms E86Sync.bit_error
#print axioms E86Sync.pooled_error
#print axioms E86Sync.edge
#print axioms E86Sync.bound
