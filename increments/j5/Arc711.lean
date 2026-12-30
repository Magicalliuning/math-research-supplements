import BalancedPair
import FiveTail

/-! The negative two-column arc of Pei Li and Bang-Hai Wang (U711).
For two ordered nonnegative deficits, all orientations are separable
if and only if the Hildebrand condition holds. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real
namespace Qutrit.U711
open U117

def dropTwo (A B : ℝ) : Spec :=
  fun i => if i = 8 then 1-A else if i = 7 then 1-B else 1

theorem order_drop {A B : ℝ} (hab : B ≤ A) (hb : 0 ≤ B) : Antitone (dropTwo A B) := by
  apply sorted <;> norm_num [dropTwo,Fin.ext_iff] <;> linarith

theorem drop_orbit {U : Frame} (hu : Unitary U) (A B : ℝ) :
    orbit U (dropTwo A B) = 1 - mark2 A B (U.col 8) (U.col 7) := by
  rw [expansion]
  have he (i : Fin 9) : dropTwo A B i =
      1-((if i = 8 then A else 0) + (if i = 7 then B else 0)) := by
    fin_cases i <;> norm_num [dropTwo,Fin.ext_iff]
  simp_rw [he,sub_smul,one_smul,add_smul,ite_smul,zero_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [full_frame hu]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem drop_price (A B : ℝ) (w : Spec) :
    price (dropTwo A B) w = total w - (A*w 8+B*w 7) := by
  have he (i : Fin 9) : dropTwo A B i * w i =
      w i - ((if i = 8 then A*w 8 else 0) + (if i = 7 then B*w 7 else 0)) := by
    by_cases hi : i = 8
    · subst i; norm_num [dropTwo,Fin.ext_iff];ring
    by_cases hj : i = 7
    · subst i; norm_num [dropTwo,Fin.ext_iff];ring
    simp [dropTwo,hi,hj]
  simp only [price,he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [total]

theorem boundary_all {b : ℝ} (hb : 0 ≤ b) (ht : 2*b ≤ 1-b^2) :
    ASep (dropTwo (1-b^2) (2*b)) := by
  intro U hu
  rw [drop_orbit hu]
  rcases hb.eq_or_lt with he|he
  · subst b
    simpa [mark2,outer,mark] using column_complement hu 8
  have hp : Pair (U.col 8) (U.col 7) := by
    constructor
    · change overlap (U.col 8) (U.col 8) = 1
      rw [overlap_matrix,hu.1,one_apply_eq]
    · change overlap (U.col 7) (U.col 7) = 1
      rw [overlap_matrix,hu.1,one_apply_eq]
    · change overlap (U.col 8) (U.col 7) = 0
      rw [overlap_matrix,hu.1,one_apply_ne (by decide)]
  exact boundary hp he ht

theorem deficit_sep {A B : ℝ} (hb : 0 ≤ B) (hab : B ≤ A)
    (hc : A+B^2/4 ≤ 1) : ASep (dropTwo A B) := by
  have ha : A ≤ 1 := by linarith [sq_nonneg B]
  have hd : A ≤ 1-(B/2)^2 := by linarith
  have ht : 2*(B/2) ≤ 1-(B/2)^2 := by linarith
  have hs := boundary_all (by linarith : 0 ≤ B/2) ht
  rw [show 2*(B/2) = B by ring] at hs
  have ho := order_drop hab hb
  refine FiveTail.raised ⟨?_,?_⟩ ho (fun i => ?_) hs
  · intro i hi
    simp [dropTwo,show i ≠ 8 by omega,show i ≠ 7 by omega]
  · intro i _
    unfold dropTwo
    split_ifs <;> linarith
  · unfold dropTwo
    split_ifs <;> linarith

theorem necessary {A B : ℝ} (hf : (H (dropTwo A B) 5 6).PosSemidef) : A+B^2/4 ≤ 1 := by
  have he := (psd_iff hf.1).mp hf ![1,B/2,0]
  norm_num [H,dropTwo,Fin.ext_iff,mulVec,dotProduct,Fin.sum_univ_succ] at he
  linarith

theorem deficit_iff {A B : ℝ} (hb : 0 ≤ B) (hab : B ≤ A) :
    ASep (dropTwo A B) ↔ A+B^2/4 ≤ 1 := by
  refine ⟨fun hs => ?_,deficit_sep hb hab⟩
  exact necessary (necessary_tests (fun U hu => (hs U hu).ppt)).1

theorem appt_iff {A B : ℝ} (hb : 0 ≤ B) (hab : B ≤ A) :
    APPT (dropTwo A B) ↔ ASep (dropTwo A B) :=
  ⟨fun h => deficit_sep hb hab (necessary (necessary_tests h).1),fun h U hu => (h U hu).ppt⟩

theorem first_seven {x : Spec} (hx : Feasible x) (he : x 0 = x 6) : ASep x := by
  rcases (hx.2.1 0).eq_or_lt with hz|hp
  · have h0 : x = 0 := funext fun i =>
      le_antisymm ((hx.1 (Fin.zero_le _)).trans_eq hz.symm) (hx.2.1 i)
    intro U hu
    simpa [h0,orbit] using Sep.zero
  let y := (x 0)⁻¹ • x
  have hy : Feasible y := hx.scale (inv_pos.mpr hp).le
  have h0 : y 0 = 1 := inv_mul_cancel₀ hp.ne'
  have h6 : y 6 = 1 := by rw [← h0];unfold y; simp only [Pi.smul_apply,he]
  have hform : y = dropTwo (1-y 8) (1-y 7) := by
    funext i
    by_cases hi : i = 8
    · simp [hi,dropTwo]
    by_cases hj : i = 7
    · simp [hj,dropTwo]
    rw [dropTwo,if_neg hi,if_neg hj]
    exact le_antisymm ((hy.1 (Fin.zero_le i)).trans_eq h0)
      (h6.symm.trans_le (hy.1 (by omega : i ≤ (6 : Fin 9))))
  have ha : 0 ≤ 1-y 7 := sub_nonneg.mpr ((hy.1 (by decide)).trans_eq h0)
  have hb : 1-y 7 ≤ 1-y 8 := sub_le_sub_left (hy.1 (by decide)) _
  have hf : ASep y := by
    have hh := appt_iff ha hb
    rw [← hform] at hh
    exact hh.mp (sufficient_tests hy)
  simpa only [y,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] using hf.scale hp.le

theorem top_pair {b : ℝ} (hb : 0 ≤ b) (ht : 2*b ≤ 1-b^2)
    {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) (h : Block V w) :
    (1-b^2)*w 8 + 2*b*w 7 ≤ 1 := by
  have he := (boundary_all hb ht V hv).evaluate ((block_iff ..).mp h)
  rw [spectral_equal hv] at he
  change 0 ≤ price _ w at he
  rw [drop_price,hw] at he
  exact sub_nonneg.mp he

#check deficit_iff
#check first_seven
#print axioms boundary_all
#print axioms deficit_iff
#print axioms appt_iff
#print axioms first_seven
#print axioms top_pair
end Qutrit.U711
