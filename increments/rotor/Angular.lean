import GreenDipole
import RotorIdentity
import Shell

/-!
Uniformly summable replacement of the actual rotor contribution by
its inverse-square angular part. The origin of the coordinates is
(m,1), one unit above the absorbing edge. Liuning Peng (@Magicalliuning)
with OpenAI Codex, Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155
open RotorLog (Ginf Ginf_zero Ginf_le_y dipoleH Ginf_dipole_err_nonneg
  dipoleH_vdiff_err dipoleH_hdiff_err)

def vert (x y : ℝ) := (x^2-y^2) / (Real.pi*(x^2+y^2)^2)
def horiz (x y : ℝ) := 2*x*y / (Real.pi*(x^2+y^2)^2)

def angular (m : ℤ) (r : ℕ) (p : Pt) : ℝ :=
  let x : ℝ := ((p.1-m:ℤ):ℝ)
  let y : ℝ := ((p.2-1:ℤ):ℝ)
  (tag 1 r - tag 3 r)*vert x y + tag 2 r*horiz x y

def remAt (m : ℤ) (r : ℕ) (p : Pt) := part m r p - angular m r p

lemma decompose (m x y : ℤ) (r : ℕ) : remAt m r (x,y+1) =
    tag 1 r * ((Ginf (x-m,y+1)-Ginf (x-m,y))-vert (x-m:ℤ) y) +
    tag 2 r * ((Ginf (x-m,y+1)-Ginf (x-m+1,y+1))-horiz (x-m:ℤ) y) -
    tag 3 r * ((Ginf (x-m,y+1+1)-Ginf (x-m,y+1))-vert (x-m:ℤ) y) := by
  simp only [remAt,part,angular,kernel,vect,Prod.mk_add_mk,add_zero,add_sub_cancel_right,
    add_neg_cancel_right,show x+1-m = x-m+1 by omega]
  ring

private lemma combine {a b u v w D : ℝ} (ha : |a-u| ≤ 800000*D)
    (hb : |b-v| ≤ 800000*D) (hw : |u-v-w| ≤ 1000*D) :
    |a-b-w| ≤ 1601000*D := by
  rw [abs_le] at ha hb hw ⊢
  constructor <;> linarith

private lemma uniform_approx {x y : ℤ} {r : ℝ} (hy : 0 ≤ y) (h : 4 ≤ r)
    (hh : r/2 ≤ max |(x:ℝ)| (y:ℝ)) :
    |Ginf (x,y) - dipoleH x y| ≤ 800000*(1/r^3) := by
  have hp : 0 < r := by linarith
  calc
    _ ≤ 100000 / (max |(x:ℝ)| (y:ℝ))^3 := Ginf_dipole_err_nonneg hy
    _ ≤ 100000 / (r/2)^3 := div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (pow_le_pow_left₀ (by positivity) hh _)
    _ = _ := by ring

private lemma three_tags (r : ℕ) {x y z C : ℝ}
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hz : |z| ≤ C) :
    |tag 1 r*x+tag 2 r*y-tag 3 r*z| ≤ 3*C := by
  have pos := (abs_nonneg _).trans hx
  have small (k : ℕ) (a : ℝ) (h : |a| ≤ C) : |tag k r*a| ≤ C := by
    unfold tag
    split
    · simpa using h
    · simpa using pos
  linarith only [abs_sub (tag 1 r*x+tag 2 r*y) (tag 3 r*z),
    abs_add_le (tag 1 r*x) (tag 2 r*y),small 1 x hx,small 2 y hy,small 3 z hz]

theorem far (m : ℤ) (r : ℕ) (p : Pt) (hy : 1 ≤ p.2) (hr : 4 ≤ rad m p) :
    |remAt m r p| ≤ 5000000/(rad m p:ℝ)^3 := by
  rcases p with ⟨a,b⟩
  let x := a-m
  let y := b-1
  have h0 : 0 ≤ y := by change 1 ≤ b at hy; unfold y; omega
  have h0' : (0:ℝ) ≤ y := by exact_mod_cast h0
  let R := max |(x:ℝ)| (y:ℝ)
  have hR : (rad m (a,b):ℝ) = R := rad_cast hy
  have hh : 4 ≤ R := by rw [← hR]; exact_mod_cast hr
  have hp : 0 < R := by linarith
  have hinc : R/2 ≤ max |((x+1:ℤ):ℝ)| ((y+1:ℤ):ℝ) := by
    push_cast
    have d : |(x:ℝ)| ≤ |(x:ℝ)+1|+1 := by
      simpa only [add_sub_cancel_right,abs_one] using abs_sub ((x:ℝ)+1) 1
    apply le_trans (show R/2 ≤ R-1 by linarith)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left |(x:ℝ)+1| ((y:ℝ)+1)])
      (by linarith [le_max_right |(x:ℝ)+1| ((y:ℝ)+1)])
  have hz (k : ℤ) (hk : y ≤ k) :
      |Ginf (x,k) - dipoleH x k| ≤ 800000*(1/R^3) := by
    apply uniform_approx (h0.trans hk) hh
    exact (show R/2 ≤ R by linarith).trans
      (max_le_max le_rfl (by exact_mod_cast hk))
  have hbase := hz y le_rfl
  have hsite := hz (y+1) (by omega)
  have hn := hz (y+1+1) (by omega)
  have he := uniform_approx (show 0 ≤ y+1 by omega) hh hinc
  have v0 : |dipoleH x ((y+1:ℤ):ℝ) - dipoleH x y - vert x y| ≤ 1000*(1/R^3) := by
    have z := dipoleH_vdiff_err h0' hh (u:=0) (v:=0) (h:=1)
      le_rfl zero_le_one le_rfl zero_le_one zero_lt_one le_rfl
    simpa only [R,vert,add_zero,div_one,Int.cast_add,Int.cast_one,mul_one_div] using z
  have v1 : |dipoleH x ((y+1+1:ℤ):ℝ) - dipoleH x ((y+1:ℤ):ℝ) - vert x y| ≤ 1000*(1/R^3) := by
    have z := dipoleH_vdiff_err h0' hh (u:=0) (v:=1) (h:=1)
      le_rfl zero_le_one zero_le_one le_rfl zero_lt_one le_rfl
    simpa only [R,vert,add_zero,div_one,Int.cast_add,Int.cast_one,mul_one_div] using z
  have e : |dipoleH x ((y+1:ℤ):ℝ) - dipoleH ((x+1:ℤ):ℝ) ((y+1:ℤ):ℝ) - horiz x y| ≤
      1000*(1/R^3) := by
    have z := dipoleH_hdiff_err h0' hh (u:=0) (v:=1) (h:=1)
      le_rfl zero_le_one zero_le_one le_rfl zero_lt_one le_rfl
    simpa only [R,horiz,add_zero,div_one,Int.cast_add,Int.cast_one,mul_one_div] using z
  rw [hR,show b=y+1 by unfold y; omega,decompose]
  exact (three_tags r (combine hsite hbase v0) (combine hsite he e)
    (combine hn hsite v1)).trans (by
      rw [← mul_assoc,mul_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity))

lemma angular_small (x y : ℤ) : |vert x y| ≤ 1 ∧ |horiz x y| ≤ 1 := by
  by_cases a : x=0 ∧ y=0
  · simp [vert,horiz,a.1,a.2]
  have d : (1:ℝ) ≤ (x:ℝ)^2 + (y:ℝ)^2 := by
    have hz : 0 < (x:ℤ)^2 + y^2 := by
      rcases not_and_or.mp a with hx|hy
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    exact_mod_cast (show (1:ℤ) ≤ x^2+y^2 by omega)
  have q : (x:ℝ)^2 + (y:ℝ)^2 ≤ Real.pi*((x:ℝ)^2 + (y:ℝ)^2)^2 := by
    have b := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (sq_nonneg ((x:ℝ)^2+(y:ℝ)^2))
    nlinarith
  have pos : 0 < Real.pi*((x:ℝ)^2+(y:ℝ)^2)^2 := by linarith
  unfold vert horiz
  rw [abs_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,div_le_iff₀ pos,abs_le,abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg ((x:ℝ)+(y:ℝ)),sq_nonneg ((x:ℝ)-(y:ℝ))]

lemma green_small (x y : ℤ) : |Ginf (x,y)| ≤ 2 := by
  by_cases h : 1 ≤ y
  · have e : (1:ℝ) ≤ y := by exact_mod_cast h
    exact (Ginf_le_y h).trans (by rw [div_le_iff₀ (by linarith : 0 < (y:ℝ))]; linarith)
  · rw [Ginf_zero (by change y ≤ 0;omega)]
    norm_num

theorem small (m : ℤ) (r : ℕ) (p : Pt) : |remAt m r p| ≤ 15 := by
  rcases p with ⟨x,y⟩
  rw [show y=y-1+1 by omega,decompose]
  have sub (i j k l : ℤ) (a : ℝ) (h : |a| ≤ 1) : |Ginf (i,j) - Ginf (k,l) - a| ≤ 5 := by
    linarith only [abs_sub (Ginf (i,j) - Ginf (k,l)) a,abs_sub (Ginf (i,j)) (Ginf (k,l)),
      green_small i j,green_small k l,h]
  have t := angular_small (x-m) (y-1)
  exact (three_tags r (sub _ _ _ _ _ t.1) (sub _ _ _ _ _ t.2) (sub _ _ _ _ _ t.1)).trans (by norm_num)

end RotorMode
end
#print axioms RotorMode.far
#print axioms RotorMode.small
