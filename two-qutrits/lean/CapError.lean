import Rayleigh
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

theorem shifted {A : Op} {L t : ℝ} {v x : Vec} (ha : A.IsHermitian)
    (he : A *ᵥ v = (L:ℂ) • v) (hv : star v ⬝ᵥ v = 1) (h : star v ⬝ᵥ x = (t:ℂ)) :
    rv A (x-(t:ℂ) • v) = rv A x - L*t^2 := by
  have hc (r : ℝ) : star (r:ℂ) = (r:ℂ) := by simp
  have hs : star x ⬝ᵥ v = (t:ℂ) := by
    have e := congrArg star h
    simpa only [dotProduct,Pi.star_apply,star_sum,star_mul,star_star,hc] using e
  have h0 : star v ⬝ᵥ A *ᵥ x = (L:ℂ) * t := by
    rw [dotProduct_mulVec,← ha.eq,← Matrix.star_mulVec,he,star_smul,
      hc,smul_dotProduct,h,smul_eq_mul]
  have e : star (x-(t:ℂ) • v) ⬝ᵥ A *ᵥ (x-(t:ℂ) • v) =
      star x ⬝ᵥ A *ᵥ x - ((L*t^2:ℝ):ℂ) := by
    rw [star_sub,star_smul,hc,Matrix.mulVec_sub,
      Matrix.mulVec_smul,he,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,h0]
    simp only [dotProduct_smul,hv,hs,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [rv,e,Complex.sub_re,Complex.ofReal_re]; rfl

theorem shifted_norm {t : ℝ} {v x : Vec} (hv : star v ⬝ᵥ v=1) (h : star v ⬝ᵥ x = (t:ℂ)) :
    normV (x-(t:ℂ) • v) = normV x - t^2 := by
  have e := shifted (A:=(1:Op)) (L:=1) isHermitian_one (by simp) hv h
  simpa only [rv,normV,one_mulVec,one_mul] using e

theorem lower_on_cap {Y : Op} {L t d l u : ℝ} {v x : Vec}
    (hy : Y.IsHermitian) (hs : Spectrum Y L) (hv : star v ⬝ᵥ v=1)
    (h : star v ⬝ᵥ x = (t:ℂ)) (he : Y *ᵥ v = (L:ℂ) • v)
    (hd : 0 < d) (hl : 0 ≤ l) (h0 : l ≤ d*L) (h1 : d*L ≤ u)
    {r : ℝ} (hb : (1-r)*normV x ≤ t^2) :
    0 ≤ pointG Y d l u x + (l+d/2)*(u+d/2)*r*normV x := by
  have hp := spectrum_floor hs hd hl h1 (x-(t:ℂ) • v)
  rw [pointG,shifted hy he hv h,shifted (square_h hy) (eig_two he) hv h,
     shifted_norm hv h] at hp
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (l+d/2)*(u+d/2) by have : 0 ≤ u := hl.trans (h0.trans h1); positivity)
  unfold pointG
  linarith only [hp,h2,h3]

end
end Wave.Edge

#print axioms Wave.Edge.lower_on_cap
