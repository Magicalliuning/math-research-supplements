import ShortSlack
import SevenOrder

/-! Every approximate support sample escapes the union of the three-step
regions of the root and any first child. Seven labels therefore force a
chain of five steps followed by one additional attachment. -/
open V13.Orbit
noncomputable section
namespace V13.Separation
variable {ι : Type} {X : ι → E} {r : ι} {δ : ℝ} {B : E}

theorem escapeSlack (nr : X r ≠ 0) (low : support X (δ*‖X r‖))
    (nn : 0 ≤ δ) (small : δ ≤ 1/215)
    (rad : ‖B‖ ≤ ‖X r‖) (link : weakEdge (X r) B (δ*‖X r‖^2)) :
    ∃ i, ¬walk3 (X r) (X i) (δ*‖X r‖^2) ∧ ¬walk3 B (X i) (δ*‖X r‖^2) := by
  let R := X r
  let t : ℝ := (513/1000)
  let u := R + t • B
  have tp : 0 < t := by unfold t;norm_num
  have up : ‖u‖ ≤ (1+t)*‖R‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left rad tp.le)
  have rb : ‖B‖^2 ≤ ‖R‖^2 := pow_le_pow_left₀ (norm_nonneg _) rad _
  have rp : 0 < ‖R‖^2 := sq_pos_of_pos (norm_pos_iff.mpr nr)
  have rel : ‖B‖^2 - inner ℝ R B ≤ δ*‖R‖^2 := by
    rw [real_inner_comm];exact link
  have sz := mul_le_mul_of_nonneg_right small rp.le
  have extra := mul_nonneg nn rp.le
  have uu : ‖u‖^2 = ‖R‖^2 + 2*t*inner ℝ R B + t^2*‖B‖^2 := by
    unfold u
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have ur : inner ℝ u (X r) = ‖R‖^2+t*inner ℝ R B := by
    change inner ℝ (R+t • B) R = _
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm R B]
  have ub : inner ℝ u B = inner ℝ R B+t*‖B‖^2 := by
    rw [show u=R+t • B by rfl,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  obtain ⟨i,hq⟩ := low u r
  have k : inner ℝ u (X r)+3*inner ℝ u (X i) ≤ 3*(δ*‖R‖)*((1+t)*‖R‖) :=
    hq.trans (mul_le_mul_of_nonneg_left up (by positivity))
  rw [ur] at k
  unfold t at k uu ur ub
  have bb := sq_nonneg ‖B‖
  have near := sq_nonneg ‖R-B‖
  rw [norm_sub_sq_real] at near
  refine ⟨i,?_,?_⟩
  · intro h
    have w := reach3 (x:=(13/6)) (y:=(1217/1000)) (z:=(661/1000)) (a:=(13/24)) (b:=(1/2)) (c:=(3/26)) (d:=(4443267/8104000)) (e:=(3651/8104)) (f:=(10953/52676)) (g:=(442600973/456738500)) (h:=(2413311/1826954)) (i:=(15629931/23750402)) h u
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [uu,ur] at w
    unfold R at k w rp rb rel sz extra near
    linarith only [k,w,rp,rb,rel,sz,extra,bb,near]
  · intro h
    have w := reach3 (x:=(2637/1000)) (y:=(1647/1000)) (z:=(249/250)) (a:=(2637/4000)) (b:=(1/2)) (c:=(250/2637)) (d:=(301401/439000)) (e:=(183/439)) (f:=(61000/385881)) (g:=(9072813/11320250)) (h:=(30378/45281)) (i:=(11879750/39801999)) h u
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [uu,ub] at w
    unfold R at k w rp rb rel sz extra near
    linarith only [k,w,rp,rb,rel,sz,extra,bb,near]

theorem sevenPath {Y : V7 → E} (s : Sample Y δ) (nn : 0 ≤ δ) (small : δ ≤ 1/215) :
    ∃ (f : V7 ≃ V7) (k : Fin 6), f 0 = 0 ∧
      (∀ j : Fin 5, weakEdge (Y (f ⟨j.val,by omega⟩)) (Y (f ⟨j.val+1,by omega⟩))
        (δ*‖Y 0‖^2)) ∧ weakEdge (Y (f k.castSucc)) (Y (f 6)) (δ*‖Y 0‖^2) := by
  obtain ⟨p,z,lt,move⟩ := parents s.tree (by positivity)
  have hp : orderedMap p := ⟨z,lt⟩
  have escape (b) (h : p b = 0) : ∃ j, p (p (p j)) ≠ 0 ∧ p (p (p j)) ≠ b := by
    have e := move b
    rw [h] at e
    obtain ⟨j,a,c⟩ := escapeSlack s.nz s.low nn small (s.rad b) e
    have w := backThree move j
    exact ⟨j,fun z => a (z ▸ w),fun z => c (z ▸ w)⟩
  obtain ⟨i,hi,eq⟩ := longArm hp escape
  obtain ⟨f,k,root,arrows,tail⟩ := chainLeaf hp hi eq
  refine ⟨f,k,root,fun j => ?_,?_⟩
  · rw [← arrows j];exact move _
  rw [← tail];exact move _

end V13.Separation
#print axioms V13.Separation.escapeSlack
#print axioms V13.Separation.sevenPath
