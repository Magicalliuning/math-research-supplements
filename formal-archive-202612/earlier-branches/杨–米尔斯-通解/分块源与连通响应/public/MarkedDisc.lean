import Mathlib

/-! A finite disc estimate for a pole-cleared connected response.
    The factorization, boundary budget, and torus interpolation hypotheses
    must be supplied. No hypothesis or assertion of a Yang--Mills gap. -/
noncomputable section
namespace MarkedDisc
open Metric Complex
open scoped ComplexConjugate

def factor (a w : ℂ) := (w-a)/(1-conj a*w)

theorem unit_factor {w a : ℂ} (hw : ‖w‖ = 1) (ha : ‖a‖ < 1) :
    ‖factor a w‖ = 1 := by
  have he : 1 - conj a*w = conj (w-a)*w := by
    rw [map_sub, sub_mul, mul_comm (conj w) w, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have hne : w - a ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,hw] at ha
    exact lt_irrefl _ ha)
  rw [factor,he,norm_div,norm_mul,RCLike.norm_conj,hw,mul_one,div_self (norm_ne_zero_iff.mpr hne)]

def clear (p : List ℂ) (w : ℂ) := (p.map (fun a => factor a w)).prod

theorem unit_clear (p : List ℂ) (hp : ∀ a ∈ p, ‖a‖ < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖clear p w‖ = 1 := by
  induction p with
  | nil => simp [clear]
  | cons a p ih =>
    rw [clear,List.map_cons,List.prod_cons,norm_mul,unit_factor hw (hp a (by simp)),one_mul]
    exact ih fun x hx => hp x (List.mem_cons_of_mem a hx)

theorem disc_estimate (p : List ℂ) (hp : ∀ a ∈ p, ‖a‖ < 1)
    (G H : ℂ → ℂ) (d : ℕ) (hG : DiffContOnCl ℂ G (ball 0 1))
    (r : ℂ) (hr : ‖r‖ < 1) (hrp : clear p r ≠ 0)
    (hfac : ∀ z, (‖z‖ = 1 ∨ z = r) → clear p z * H z = z^d * G z)
    (C : ℝ) (hC : ∀ z, ‖z‖ = 1 → ‖H z‖ ≤ C) :
    ‖H r‖ ≤ ‖r‖^d * C / ‖clear p r‖ := by
  have hmax : ‖G r‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG ?_ ?_
    · intro z hz
      have hw : ‖z‖ = 1 := by
        simpa [mem_sphere,dist_zero_right] using frontier_ball_subset_sphere hz
      have h := congrArg norm (hfac z (Or.inl hw))
      rw [norm_mul,norm_mul,norm_pow,unit_clear p hp hw,hw,one_pow,one_mul,one_mul] at h
      exact h ▸ hC z hw
    · exact subset_closure (by simpa [mem_ball,dist_zero_right] using hr)
  apply (le_div_iff₀ (norm_pos_iff.mpr hrp)).mpr
  rw [mul_comm,← norm_mul,hfac r (Or.inr rfl),norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hmax (by positivity)

theorem interp {x x₀ x₁ c g k k₀ k₁ : ℝ}
    (h₀ : k₀ ≤ k) (h₁ : k ≤ k₁) (hlen : k₀ < k₁)
    (hfirst : x₀ ≤ c - g*k₀) (hlast : x₁ ≤ c - g*k₁)
    (hconvex : (k₁-k₀)*x ≤ (k₁-k)*x₀ + (k-k₀)*x₁) :
    x ≤ c - g*k := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlen)
  calc
    _ ≤ _ := hconvex
    _ ≤ (k₁-k)*(c-g*k₀)+(k-k₀)*(c-g*k₁) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left hlast (sub_nonneg.mpr h₀))
    _ = _ := by ring

theorem under_budget {d k b γ gain pole edge x : ℝ} (hb : 0 ≤ b) (hd : gain*k ≤ d)
    (hcost : pole + edge ≤ (gain*b-γ)*k)
    (hlog : x ≤ -d*b + pole + edge) : x ≤ -γ*k := by
  nlinarith [mul_le_mul_of_nonneg_right hd hb]

theorem ring (t : ℂ) (i j : ℕ) (h : t ≠ 0) :
    (t^i+t^j)/(1+t^(i+j)) =
      ((t⁻¹)^i+(t⁻¹)^j)/(1+(t⁻¹)^(i+j)) := by
  rw [inv_pow,inv_pow,inv_pow]
  have h0 : t^i ≠ 0 := pow_ne_zero _ h
  have h1 : t^j ≠ 0 := pow_ne_zero _ h
  rw [pow_add]
  symm
  rw [← mul_div_mul_left _ _ (mul_ne_zero h0 h1)]
  congr 1
  · field_simp
    ring
  · rw [mul_add,mul_one,mul_inv_cancel₀ (mul_ne_zero h0 h1),add_comm]

/-- Diagonal part of a centered two-slab trace, allowing any thickness.
Here p is a free propagation weight and a is the empty slab weight. -/
theorem slab_variance {ι : Type*} (I : Finset ι) (p a x : ι → ℝ) :
    2 * ((∑ i ∈ I, p i * (a i)^2) * (∑ i ∈ I, p i * (x i)^2)
       - (∑ i ∈ I, p i * a i * x i)^2)
    = ∑ i ∈ I, ∑ j ∈ I, p i * p j * (x i * a j - x j * a i)^2 := by
  have h (i j : ι) :
      p i * p j * (x i * a j - x j * a i)^2 =
        p i * x i ^ 2 * (p j * a j ^ 2)
        + p i * a i ^ 2 * (p j * x j ^ 2)
        - (p i * a i * x i) * (2 * (p j * a j * x j)) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

end MarkedDisc
#print axioms MarkedDisc.unit_factor
#print axioms MarkedDisc.unit_clear
#print axioms MarkedDisc.disc_estimate
#print axioms MarkedDisc.interp
#print axioms MarkedDisc.under_budget
#print axioms MarkedDisc.ring
#print axioms MarkedDisc.slab_variance
