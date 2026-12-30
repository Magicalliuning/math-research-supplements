import sextic.Bracket
import Quartic

/-! The criterion applied to the original signed mixed spectrum. -/
noncomputable section
namespace Clone2.Sextic
open Clone2.Quartic
variable {I : Type} [Fintype I] (x w : I → ℝ) (s e : ℝ)

def scaled := (e-s)*den s + ∑ i,w i * (s^2-3+s*x i+(x i)^2)
def weights (i : I) := w i * loss (x i)
def shiftedX (i : I) := s - x i
def input := data (scaled x w s e) (weights x w) (shiftedX x s)

theorem expression (a b : ℝ) :
    (input x w s e).cost a b =
      (e-s)*den s+∑ i,w i*num s (a+b*(s-x i)) (x i) := by
  rw [input,eval,scaled,add_assoc,← Finset.sum_add_distrib]
  apply congrArg ((e-s)*den s + ·)
  apply Finset.sum_congr rfl
  intro i _
  unfold weights shiftedX num
  ring

theorem schur (hs : 2 < s) (hx : ∀ i, x i ≤ 2) :
    actual (scaled x w s e) (weights x w) (shiftedX x s) =
    den s * (e + ∑ i,w i/(s-x i) - s) := by
  have h (i) : w i*(s^2-3+s*x i+(x i)^2) - weights x w i / shiftedX x s i =
      den s * (w i/(s-x i)) := by
    have ht : 0 < s-x i := sub_pos.mpr ((hx i).trans_lt hs)
    unfold weights shiftedX den loss
    field_simp
    ring
  rw [actual,scaled,add_sub_assoc,← Finset.sum_sub_distrib]
  simp only [h,← Finset.mul_sum]
  ring

theorem sufficient (hs : 2 < s) (hx : ∀ i, x i ≤ 2) (hw : ∀ i, 0 ≤ w i)
    (hp : (input x w s e).passes) : e + ∑ i,w i/(s-x i) ≤ s := by
  have ht i : 0 < shiftedX x s i := sub_pos.mpr ((hx i).trans_lt hs)
  have hu i : 0 ≤ weights x w i := mul_nonneg (hw i)
    (mul_nonneg (sub_nonneg.mpr (hx i)) (sq_nonneg _))
  obtain ⟨a,b,he⟩ := (Data.criterion _ (regular _ hu ht)).mp hp
  have h := (bound hu ht a b).trans he
  rw [schur x w s e hs hx] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h
    (show 0 < den s from mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (by linarith))))

theorem signal (hs : 2 < s) (hx : ∀ i, x i ≤ 2)
    (hd : 0 < (input x w s e).det) :
    s < e + ∑ i,w i/(s-x i) ↔
    triples (invW (weights x w) (shiftedX x s)) (shiftedX x s) < 6*(input x w s e).numerator := by
  have ht i : 0 < shiftedX x s i := sub_pos.mpr ((hx i).trans_lt hs)
  have h := gain (B:=scaled x w s e) (u:=weights x w) ht hd
  rw [schur x w s e hs hx] at h
  unfold input
  rw [← h,← sub_pos]
  have hn : 0 < den s := mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (by linarith))
  exact ⟨fun h => mul_pos hn h,fun h => pos_of_mul_pos_right h hn.le⟩

theorem strict_gap (hs : 2 < s) (hx : ∀ i, x i ≤ 2) (hw : ∀ i, 0 ≤ w i)
    (h : ¬(input x w s e).passes) (he : e + ∑ i,w i/(s-x i) ≤ s) :
    ∃ i j k, 0 < weights x w i ∧ 0 < weights x w j ∧ 0 < weights x w k ∧
      x i ≠ x j ∧ x j ≠ x k ∧ x k ≠ x i := by
  have ht i : 0 < shiftedX x s i := sub_pos.mpr ((hx i).trans_lt hs)
  have hu i : 0 ≤ weights x w i := mul_nonneg (hw i)
    (mul_nonneg (sub_nonneg.mpr (hx i)) (sq_nonneg _))
  have hr : actual (scaled x w s e) (weights x w) (shiftedX x s) ≤ 0 := by
    rw [schur x w s e hs hx]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg _))
      (sub_nonpos.mpr he)
  obtain ⟨i,j,k,hi,hj,hk,h1,h2,h3⟩ := three_atoms hu ht h hr
  exact ⟨i,j,k,hi,hj,hk,fun e => h1 (by rw [shiftedX,shiftedX,e]),
    fun e => h2 (by rw [shiftedX,shiftedX,e]),fun e => h3 (by rw [shiftedX,shiftedX,e])⟩

end Clone2.Sextic
