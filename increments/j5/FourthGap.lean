import FivePencil

/-! With four negative roots at a joint contact the third and fourth
state eigenvalues must tie. This conclusion holds in the original frame. -/
noncomputable section
open Matrix
namespace Qutrit.FiveTail

def closeFourth (x : Spec) : Spec := fun i => if i = 3 then x 2 else x i

theorem close_order {x : Spec} (hx : Antitone x) : Antitone (closeFourth x) := by
  intro i j hij
  unfold closeFourth
  split_ifs <;> first | exact le_rfl | exact hx (by omega)

theorem close_psd {x : Spec} {i j : Fin 9} (hi : 4 ≤ i) (hj : 4 ≤ j)
    (ho : Antitone x) (hh : (H x i j).PosSemidef) :
    (H (closeFourth x) i j).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  have he : quad (H (closeFourth x) i j) z =
      quad (H x i j) z + 2*(x 2 - x 3)*z 2^2 := by
    norm_num [quad,H,closeFourth,show i ≠ 3 by omega,show j ≠ 3 by omega,
      mulVec,dotProduct,Fin.sum_univ_succ,Fin.ext_iff]
    ring!
  change 0 ≤ quad _ _
  rw [he]
  exact add_nonneg ((psd_iff hh.1).mp hh z)
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (ho (by decide)))) (sq_nonneg _))

theorem close_feasible {x : Spec} (hx : Feasible x) : Feasible (closeFourth x) :=
  ⟨close_order hx.1,fun i => by unfold closeFourth; split <;> exact hx.2.1 _,
    close_psd (by decide) (by decide) hx.1 hx.2.2.1,
    close_psd (by decide) (by decide) hx.1 hx.2.2.2⟩

theorem closed_gap {x w : Spec} (hx : Feasible x) (hs : Supports w)
    (hz : price x w = 0) (hn : w 3 < 0) : x 2 = x 3 := by
  have he : price (closeFourth x) w = price x w + (x 2-x 3)*w 3 := by
    have h (i : Fin 9) : closeFourth x i * w i = x i * w i +
        (if i = 3 then (x 2-x 3)*w 3 else 0) := by
      unfold closeFourth
      split
      · subst i; ring
      · ring
    simp only [price,h,Finset.sum_add_distrib]
    simp
  have hh := hs _ (close_feasible hx)
  rw [he,hz,zero_add] at hh
  exact le_antisymm (le_of_not_gt fun hi =>
    hh.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hi) hn)) (hx.1 (by decide))

end Qutrit.FiveTail

namespace Qutrit.Joint
open FiveTail TailSix Wick
open scoped Kronecker

theorem Exposure.fourth {V : Frame} {w x : Spec} {s : ℝ} {A : Op}
    (h : Exposure V w x s A) (hn : w 3 < 0) : x 2 = x 3 := by
  obtain ⟨c,hc,hp⟩ := h.contact
  have hx := hp.2.2.2.2.1
  have hr := hp.2.2.2.2.2.1
  have hg := hp.2.2.2.2.2.2.2.1
  obtain ⟨hs,hz⟩ := (normal_certificate_iff hx.1 hr.2.2.2.2.1 hp.1.2.2.1).mp hg
  exact closed_gap hx.1 hs hz (mul_neg_of_pos_of_neg hc
    (max_lt hn (mul_neg_of_pos_of_neg (sub_pos.mpr h.top) hn)))

def Restricted (V : Frame) (w x : Spec) (s : ℝ) (A : Op) : Prop :=
  let W := orbit V w
  let S := revA W
  Exposure V w x s A ∧ 0 ≤ w 4 ∧ loss w = negPart w 2 + negPart w 3 ∧
    (w 3 < 0 → x 2 = x 3) ∧
    (∑ i, x i * cut s w i * w i) + tr (S*S*revA A) ≤ tr ((marginalA W ⊗ₖ marginalB W)*A)

theorem restricted_iff :
    (¬ DensityQuestion) ↔ ∃ V w x s A, Restricted V w x s A := by
  rw [exposure_iff]
  constructor
  · rintro ⟨V,w,x,s,A,h⟩
    have hv := h.witness.1
    have ho := h.witness.2.1
    have hb := h.witness.2.2.2
    exact ⟨V,w,x,s,A,h,Segre.fifth hv ho hb,Segre.loss_pair hv ho hb,h.fourth,coupled h⟩
  · rintro ⟨V,w,x,s,A,h,_⟩
    exact ⟨V,w,x,s,A,h⟩

#print axioms Exposure.fourth
#print axioms restricted_iff
end Qutrit.Joint
