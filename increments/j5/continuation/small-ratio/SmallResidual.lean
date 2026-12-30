import WideResidual
import QuarticBootstrap

/-! An elementary small-ratio counterpart to the uniform residual
estimate, with the same arm and corner inputs of a22886, Section 5. -/
noncomputable section
namespace Qutrit.WideResidual

theorem small {g b s u h j S K T : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/4) (hb : 0 ≤ b) (hs : s ≤ T-b)
    (hu : 0 ≤ u) (hub : 2*u ≤ b) (hh : 0 ≤ h)
    (hT : 2*g*h ≤ T-b + g^2*s + 2*g*u)
    (hj : j ≤ b*(T-b + g^2*s + 2*g*u + 2*g*h))
    (hS : S ≤ (T-b + g^2*s + 2*g*u)^2 - 2*g*u*(1+g^2)*s - g^2*(2+g^2)*s^2)
    (hK : K ≤ b^2 + 2*(h^2-u^2) + 2*j + S) :
    g^2*K ≤ 2/3*T^2 := by
  let t := T-b + g^2*s + 2*g*u
  let r := T-b/2
  have hg2 : g^2 ≤ 1/16 := by nlinarith
  have ht0 : 0 ≤ t := (show 0 ≤ 2*g*h by positivity).trans hT
  have ht : t ≤ (1+g^2)*r := by
    have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg g)
    have h₂ := mul_le_mul_of_nonneg_left hub hg
    have h₃ := mul_nonneg hb (sq_nonneg (g-1))
    unfold t r
    linarith only [h₁,h₂,h₃]
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right (ht0.trans ht) (by positivity)
  have hm : t ≤ 17/16*r := ht.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hj' : j ≤ 2*b*t := by
    change j ≤ b*(t + 2*g*h) at hj
    change 2*g*h ≤ t at hT
    linarith only [hj,mul_le_mul_of_nonneg_left hT hb]
  have hS' : S ≤ t^2+5*u^2 := by
    unfold t
    linarith only [hS,loss_square (s := s) (u := u) (by linarith : g^2 ≤ 2)]
  have hu' : 4*u^2 ≤ b^2 := by nlinarith only [hu,hub]
  have ht' : K ≤ 2*b^2 + 2*h^2 + 4*b*t + t^2 := by
    linarith only [hK,hS',hj',hu',sq_nonneg u]
  have hh' := pow_le_pow_left₀ (show 0 ≤ 2*g*h by positivity) (show 2*g*h ≤ t from hT) 2
  have hs' : g^2*K ≤ b^2/8 + b*t/4 + 9/16*t^2 := by
    have he := mul_le_mul_of_nonneg_right hg2
      (show 0 ≤ 2*b^2+4*b*t+t^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg g),hh',he]
  have hlast : g^2*K ≤ 2/3*(b/2+r)^2 := by
    linarith only [hs',mul_le_mul_of_nonneg_left hm hb,pow_le_pow_left₀ ht0 hm 2,
      sq_nonneg b,sq_nonneg r,mul_nonneg hb hr]
  rwa [show b/2+r=T by unfold r;ring] at hlast

theorem force_near {P L F g : ℝ}
    (hp : 999/1000 ≤ P) (hp' : P ≤ 1) (hl : 92/100 < L) (hl' : L ≤ 1)
    (hg : g^2*(P-L^2) ≤ 2/3*(1-L)^2)
    (hu : F ≤ 2*quartic L)
    (hz : ∀ z : ℝ, 1/2 ≤ z → z ≤ L - radius*g^2 → lower4 z P ≤ F) :
    996/1000 < L := by
  by_contra! hn
  let e := 1-L
  have he : 4/1000 ≤ e := by unfold e;linarith
  have he' : e ≤ 8/100 := by unfold e;linarith
  have he0 : 0 < e := by linarith
  have hr : 5/3*e ≤ P-L^2 := by
    unfold e
    linarith only [hp,hn,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hl')]
  have hs : g^2 ≤ 2/5*e := by
    apply le_of_mul_le_mul_left _ he0
    change g^2*(P-L^2) ≤ 2/3*e^2 at hg
    linarith only [hg,mul_le_mul_of_nonneg_left hr (sq_nonneg g)]
  let z := 1-3/2*e
  have h₁ : 1/2 ≤ z := by unfold z;linarith
  have h₂ : z ≤ L-radius*g^2 := by
    unfold z radius
    have heq : L=1-e := by unfold e;ring
    linarith only [hs,heq,he]
  have h₃ := hz z h₁ h₂
  have h₄ : 19975/10000 - 6*e ≤ F := by
    have hlow : 110888/100000 ≤ 10*P^2/9-2*(1-P)^2 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999/1000) hp 2
      have hsl := pow_le_pow_left₀ (sub_nonneg.mpr hp') (show 1-P ≤ 1/1000 by linarith) 2
      linarith only [hsq,hsl]
    have hdiff : 8/9 - 3*e ≤ z^2-P/9 := by
      unfold z
      linarith only [hp',sq_nonneg e]
    unfold lower4 at h₃
    linarith only [h₃,hlow,hdiff,sq_nonneg (z^2-P/9-8/9)]
  have h₅ : F ≤ 2-67/10*e := by
    have hq : e^2 ≤ 8/100*e := by
      linarith only [mul_le_mul_of_nonneg_right he' he0.le]
    have hc : 0 ≤ e^3 := by positivity
    unfold quartic radius at hu
    rw [show L=1-e by unfold e;ring] at hu
    linarith only [hu,hq,hc,he]
  linarith only [he,h₄,h₅]

#print axioms small
#print axioms force_near
end Qutrit.WideResidual
