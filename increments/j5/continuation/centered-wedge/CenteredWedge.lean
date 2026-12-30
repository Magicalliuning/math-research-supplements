import SpreadPrice
import ListSpectral

/-! A centered Cauchy comparison for a trace-one real list. Compare
Y. Yu, *Absolutely PPT equals absolutely separable for two qutrits*,
E4 (WEDGE). The small-entry variance is centered before paying for it.
Only H x 6 5 is used. No ordering of the price list is required. -/
noncomputable section
namespace Qutrit.Ranges
open Qutrit.CommonList

def centered (x w : Spec) :=
  ∑ i : Fin 8, (x i.castSucc-average x)*(w i.castSucc-average w)

theorem centered_id (x w : Spec) :
    centered x w = (∑ i, x i*w i) - x 8*w 8 - 8*average x*average w := by
  rw [Fin.sum_univ_castSucc]
  simp only [centered,sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  unfold average firstSum
  ring!

theorem centered_sq (x w : Spec) :
    centered x w ^ 2 ≤ spread x * spread w :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 8 => x i.castSucc-average x)
    (fun i : Fin 8 => w i.castSucc-average w)

theorem wedge_purity {w : Spec} (ht : (∑ i, w i) = 1) :
    spread w ≤ w 8*(1-w 8) ↔ (∑ i, w i^2) ≤ w 8 + (1-w 8)^2/8 := by
  rw [moment_split]
  rw [trace_split] at ht
  rw [show average w = (1-w 8)/8 by linarith only [ht]]
  constructor <;> intro h <;> linarith only [h]

theorem wedge_list {x w : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) (ht : (∑ i, w i) = 1)
    (hw : spread w ≤ w 8*(1-w 8)) :
    0 ≤ ∑ i, x i*w i := by
  have hm : 0 ≤ average x := div_nonneg
    (Finset.sum_nonneg fun i _ => h8.trans (ho (Fin.le_last i.castSucc))) (by norm_num)
  have ha := (spread_nn w).trans hw
  have hm' : 0 ≤ w 8 := by linarith only [ha,sq_nonneg (w 8)]
  have hu : w 8 ≤ 1 := by linarith only [ha,sq_nonneg (w 8-1)]
  have hc := (centered_sq x w).trans
    (mul_le_mul (spread_four ho h8 hp) hw (spread_nn w) (by positivity))
  have hcost : centered x w ^ 2 ≤ (average x*(1-w 8)+x 8*w 8)^2 := by
    linarith only [hc,sq_nonneg (average x*(1-w 8)-x 8*w 8)]
  have h := le_of_sq_le_sq (show (-centered x w)^2 ≤
      (average x*(1-w 8)+x 8*w 8)^2 by rwa [neg_sq])
    (add_nonneg (mul_nonneg hm (sub_nonneg.mpr hu)) (mul_nonneg h8 hm'))
  rw [centered_id] at h
  rw [trace_split] at ht
  linear_combination h - average x * ht

theorem wedge_valid {w : Spec} (ht : (∑ i, w i) = 1)
    (hw : (∑ i, w i^2) ≤ w 8 + (1-w 8)^2/8) :
    Valid (prefixFee w) := by
  intro x hx
  have h := wedge_list hx.1 (hx.2.1 8) hx.2.2.2 ht ((wedge_purity ht).mpr hw)
  rwa [prefix_price x ht,sub_nonneg] at h

theorem witness_excess :
    (¬ Problem) → ∃ V w, Actual V w ∧ w 8 + (1-w 8)^2/8 < ∑ i, w i^2 ∧
      ¬ Valid (prefixFee w) := by
  intro hn
  simp_rw [full_iff,← all_gaps] at hn
  push Not at hn
  obtain ⟨V,w,h,hh⟩ := hn
  exact ⟨V,w,h,lt_of_not_ge (fun he => hh (wedge_valid h.2.2.1 he)),hh⟩

#print axioms centered_id
#print axioms centered_sq
#print axioms wedge_purity
#print axioms wedge_list
#print axioms wedge_valid
#print axioms witness_excess
end Qutrit.Ranges
