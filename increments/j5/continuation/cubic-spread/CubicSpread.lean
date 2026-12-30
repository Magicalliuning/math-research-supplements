import NestedLoss
import SpreadPrice

/-! A positive remainder in the sharp factor-four comparison. All
arguments are for a single pencil. The other pencil can be dropped. -/
noncomputable section
namespace Qutrit.Ranges
open Qutrit.CommonList

theorem lower_eighth {x : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) : x 0-x 7 ≤ 5*x 7 := by
  have hh := (halfForm_psd ..).mp hp ![1,2/5,0]
  change 0 ≤ x 8*1^2 + x 5*(2/5)^2 + x 3*0^2 - (x 0-x 7)*(1*(2/5)) -
    (x 1-x 6)*(1*0) - (x 2-x 4)*((2/5)*0) at hh
  linarith only [hh,h8,ho (by decide : (0 : Fin 9) ≤ 5),ho (by decide : (7 : Fin 9) ≤ 8)]

theorem mean_side {x : Spec} (ho : Antitone x) (h7 : 0 ≤ x 7) :
    3*(x 3+x 5) ≤ 8*average x := by
  have he : firstSum x = x 0+x 1+x 2+x 3+x 4+x 5+x 6+x 7 := by
    simp only [firstSum,Fin.sum_univ_succ]
    ring!
  rw [average,he]
  linarith only [ho (by decide : (0 : Fin 9) ≤ 3),ho (by decide : (1 : Fin 9) ≤ 3),
    ho (by decide : (2 : Fin 9) ≤ 3),ho (by decide : (3 : Fin 9) ≤ 5),
    ho (by decide : (4 : Fin 9) ≤ 5),ho (by decide : (6 : Fin 9) ≤ 7),h7]

theorem range_joint {x : Spec} (ho : Antitone x) (hp : (H x 6 5).PosSemidef) :
    (x 3 + x 5)*spans x + 2*(x 0-x 7)*(x 3-x 4)^2 ≤
      2*x 8*(x 3+x 5)^2 := by
  let u := x 0-x 7
  let v := x 1-x 6
  let t := x 3+x 5
  let p := x 3-x 4
  have hv : 0 ≤ v := sub_nonneg.mpr (ho (by decide))
  have hvu : v ≤ u := by
    unfold u v
    linarith only [ho (by decide : (0 : Fin 9) ≤ 1),ho (by decide : (6 : Fin 9) ≤ 7)]
  have hu := hv.trans hvu
  have hpp : 0 ≤ p := sub_nonneg.mpr (ho (by decide))
  have hpv : p ≤ v := sub_le_sub (ho (by decide)) (ho (by decide))
  have hph : p ≤ x 2-x 4 := sub_le_sub (ho (by decide)) le_rfl
  have he : 0 ≤ x 8*t^2 + x 5*u^2 + x 3*v^2 - u*(t*u) - v*(t*v) - (x 2-x 4)*(u*v) :=
    (halfForm_psd ..).mp hp ![t,u,v]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hph hpv hpp (hpp.trans hph)) hu
  have h₂ := mul_nonneg (sub_nonneg.mpr (ho (by decide : (3 : Fin 9) ≤ 5)))
    (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu 2))
  change t*(u^2+v^2) + 2*u*p^2 ≤ 2*x 8*t^2
  unfold t at he ⊢
  linear_combination 2*he + 2*h₁ + h₂

theorem refined_spread {x : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) :
    (x 3+x 5)*spread x + x 7*((x 0-x 7)^2-(x 3-x 4)^2)/4 +
      3/2*(x 0-x 7)*(x 3-x 4)^2 ≤ (x 3+x 5)*(4*average x*x 8) := by
  have h7 := h8.trans (ho (by decide : (7 : Fin 9) ≤ 8))
  have h5 := h7.trans (ho (by decide : (5 : Fin 9) ≤ 7))
  have ht := add_nonneg (h5.trans (ho (by decide : (3 : Fin 9) ≤ 5))) h5
  rcases ht.eq_or_lt with hh|hh
  · have hz := no_mass ho h8 hp hh.symm
    simp [hz]
  have hm := mean_side ho h7
  have hmp : 0 ≤ 2*average x := by linarith only [hm,hh]
  have hu := sub_nonneg.mpr (ho (by decide : (0 : Fin 9) ≤ 7))
  apply le_of_mul_le_mul_left _ hh
  linear_combination mul_le_mul_of_nonneg_left (weighted_loss ho h7) hh.le +
    mul_le_mul_of_nonneg_left (range_joint ho hp) hmp +
    (1/2)*mul_le_mul_of_nonneg_right hm (mul_nonneg hu (sq_nonneg (x 3-x 4)))

theorem cubic_spread {x : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) :
    (x 0-x 7)^3 ≤ 20*(x 3+x 5)*(4*average x*x 8 - spread x) := by
  have hu := sub_nonneg.mpr (ho (by decide : (0 : Fin 9) ≤ 7))
  have hv : 0 ≤ x 3-x 4 := sub_nonneg.mpr (ho (by decide))
  have hvu : x 3-x 4 ≤ x 0-x 7 := sub_le_sub (ho (by decide)) (ho (by decide))
  have hq := sub_nonneg.mpr (pow_le_pow_left₀ hv hvu 2)
  linear_combination 20*refined_spread ho h8 hp +
    mul_le_mul_of_nonneg_right (lower_eighth ho h8 hp) hq +
    29*mul_nonneg hu (sq_nonneg (x 3-x 4))

theorem spread_strict {x : Spec} (ho : Antitone x) (h8 : 0 < x 8)
    (hp : (H x 6 5).PosSemidef) :
    spread x < 4*average x*x 8 := by
  rcases (ho (by decide : (0 : Fin 9) ≤ 7)).eq_or_lt with hh|hh
  · have he : ∀ i : Fin 8, x i.castSucc = x 7 := by
      intro i
      exact le_antisymm ((ho (Fin.zero_le i.castSucc)).trans hh.ge) (ho (show i.castSucc ≤ (7 : Fin 9) from Nat.le_of_lt_succ i.isLt))
    have hm : average x = x 7 := by
      simp only [average,firstSum,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat]
      ring
    have hv : spread x = 0 := by simp [spread,hm,he]
    rw [hv,hm]
    have h7 := h8.trans_le (ho (by decide : (7 : Fin 9) ≤ 8))
    positivity
  have hu := pow_pos (sub_pos.mpr hh) 3
  have ht : 0 ≤ 20*(x 3+x 5) := mul_nonneg (by norm_num)
    (add_nonneg (h8.le.trans (ho (by decide))) (h8.le.trans (ho (by decide))))
  exact sub_pos.mp (pos_of_mul_pos_right (hu.trans_le (cubic_spread ho h8.le hp)) ht)

#print axioms lower_eighth
#print axioms mean_side
#print axioms range_joint
#print axioms refined_spread
#print axioms cubic_spread
#print axioms spread_strict
end Qutrit.Ranges
