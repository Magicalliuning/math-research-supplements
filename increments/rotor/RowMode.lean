import Transfer
import RowVariation

/-!
The exact finite-difference row model. The odd component changes sign
across x=m. Each nonzero site belongs to precisely one half-row.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155
open RotorLog (dipoleH dipoleH_vdiff_err dipoleH_hdiff_err)

def flagA (r : ℕ) := tag 1 r - tag 3 r
def flagB (r : ℕ) := tag 2 r

lemma flags (r : ℕ) : (0 ≤ flagA r ∧ flagA r ≤ 1) ∧ (0 ≤ flagB r ∧ flagB r ≤ 1) := by
  unfold flagA flagB tag
  split_ifs <;> norm_num <;> omega

def rowCell (m : ℤ) (r : ℕ) (p : Pt) :=
  let t := (p.1-m).natAbs
  flagA r * jumpA p.2 t + (if p.1 < m then -flagB r else flagB r) * jumpB p.2 t

lemma row_zero (m : ℤ) (p : Pt) : rowCell m 0 p = 0 := by
  norm_num [rowCell,flagA,flagB,tag]

lemma dir_bound {r : ℕ} {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |flagA r*x + flagB r*y| ≤ 2*C := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := flags r
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg c,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg x) b).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg y) d).trans hy)

lemma model_near (m : ℤ) (r : ℕ) (p : Pt) (hy : 1 ≤ p.2) :
    |rowCell m r p - angular m r p| ≤ 7 := by
  have y : (1:ℝ) ≤ p.2 := by exact_mod_cast hy
  have small (t : ℕ) : |aRow p.2 t| ≤ 1 ∧ |bRow p.2 t| ≤ 1 := by
    rw [abs_of_nonneg (a_nonneg _ _),abs_of_nonneg (b_nonneg (by linarith : 0 ≤ (p.2:ℝ)) _)]
    have pi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos];linarith [Real.pi_gt_three]
    constructor
    · rw [aRow,dipoleH,div_le_iff₀ (by positivity),one_mul]
      have e := mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg (α:=ℝ) t)
      nlinarith [sq_nonneg ((t:ℝ)-1)]
    · rw [bRow,dipoleH,div_le_iff₀ (by positivity),one_mul]
      have e := mul_le_mul_of_nonneg_right pi (by linarith : 0 ≤ (p.2:ℝ))
      nlinarith [sq_nonneg (t:ℝ)]
  have jumps (t : ℕ) : |jumpA p.2 t| ≤ 2 ∧ |jumpB p.2 t| ≤ 2 := by
    constructor
    · exact (abs_sub _ _).trans ((add_le_add (small t).1 (small (t+1)).1).trans (by norm_num))
    · exact (abs_sub _ _).trans ((add_le_add (small t).2 (small (t+1)).2).trans (by norm_num))
  have le : |rowCell m r p| ≤ 4 := by
    have a := jumps (p.1-m).natAbs
    unfold rowCell
    dsimp only
    split
    · rw [neg_mul,← mul_neg]
      exact (dir_bound a.1 (by rw [abs_neg];exact a.2)).trans (by norm_num)
    · exact (dir_bound a.1 a.2).trans (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add le (angular_bound m r p)).trans (by norm_num))

lemma model_far (m : ℤ) (r : ℕ) (p : Pt) (hy : 1 ≤ p.2) (hr : 4 ≤ rad m p) :
    |rowCell m r p - angular m r p| ≤ 2000/(rad m p:ℝ)^3 := by
  let t := (p.1-m).natAbs
  let x : ℝ := ((p.1-m:ℤ):ℝ)
  let y : ℝ := ((p.2-1:ℤ):ℝ)
  have ypos : 0 ≤ y := by unfold y; exact_mod_cast (show 0 ≤ p.2-1 by omega)
  have ty : (t:ℝ) = |x| := by
    unfold x t
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have ay : y+1 = (p.2:ℝ) := by unfold y; push_cast;ring
  have base : (rad m p:ℝ) = max |x| y := rad_cast hy
  have turn : (rad m p:ℝ) = max |y| (t:ℝ) := by
    rw [base,ty,abs_of_nonneg ypos,max_comm]
  have height : 4 ≤ max |y| (t:ℝ) := by rw [← turn];exact_mod_cast hr
  have across : 4 ≤ max |(t:ℝ)| y := by
    rw [ty,abs_abs,← base];exact_mod_cast hr
  have v := dipoleH_vdiff_err (Nat.cast_nonneg t) height (u:=1) (v:=0) (h:=1)
    zero_le_one le_rfl le_rfl zero_le_one zero_lt_one le_rfl
  have e := dipoleH_hdiff_err ypos across (u:=0) (v:=1) (h:=1)
    le_rfl zero_le_one zero_le_one le_rfl zero_lt_one le_rfl
  simp only [add_zero,div_one,ay,← turn] at v
  have alt : max |(t:ℝ)| y = (rad m p:ℝ) := by rw [ty,abs_abs,base]
  simp only [add_zero,div_one,ay,alt] at e
  have va : |jumpA p.2 t - vert x y| ≤ 1000/(rad m p:ℝ)^3 := by
    rw [← abs_neg]
    have tx : (t:ℝ)^2 = x^2 := by rw [ty,sq_abs]
    rw [tx,add_comm (y^2) (x^2)] at v
    unfold jumpA aRow vert
    rw [Nat.cast_succ]
    convert v using 2
    ring
  have ea :
      |(if p.1 < m then -jumpB p.2 t else jumpB p.2 t) - horiz x y| ≤
        1000/(rad m p:ℝ)^3 := by
    unfold jumpB bRow horiz
    rw [Nat.cast_succ]
    split
    · rename_i neg
      have tx : (t:ℝ) = -x := by
        rw [ty,abs_of_nonpos (show x ≤ 0 from Int.cast_nonpos.mpr (show p.1-m ≤ 0 by omega))]
      have coeff : 2*(t:ℝ)*y / (Real.pi*((t:ℝ)^2+y^2)^2) =
          -(2*x*y / (Real.pi*(x^2+y^2)^2)) := by rw [tx]; ring
      rw [coeff] at e
      rw [← abs_neg]
      convert e using 2
      ring
    · rename_i pos
      have tx : (t:ℝ) = x := by
        rw [ty,abs_of_nonneg (show 0 ≤ x by unfold x; exact_mod_cast (show 0 ≤ p.1-m by omega))]
      rw [← tx]; exact e
  have expr : rowCell m r p - angular m r p =
      flagA r * (jumpA p.2 t - vert x y) +
      flagB r * ((if p.1 < m then -jumpB p.2 t else jumpB p.2 t) - horiz x y) := by
    unfold rowCell angular flagA flagB
    dsimp only [x,y,t]
    split <;> ring
  rw [expr]
  exact (dir_bound va ea).trans (by rw [← mul_div_assoc];norm_num)

theorem model_error (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) (hs : ∀ p ∈ S, 1 ≤ p.2) :
    ∑ p ∈ S, |rowCell m (d p) p - angular m (d p) p| ≤ 5196 := by
  let f (p : Pt) := rowCell m (d p) p - angular m (d p) p
  let A := S.filter (fun p => rad m p < 4)
  let B := S.filter (fun p => ¬rad m p < 4)
  have c := near_size (m:=m) (S:=A) (fun p hp =>
    ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have a : (∑ p ∈ A, |f p|) ≤ 196 := by
    calc
      _ ≤ ∑ _p ∈ A, (7:ℝ) := sum_le_sum (fun _ hp => model_near _ _ _ (hs _ (mem_filter.mp hp).1))
      _ = (A.card:ℝ)*7 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by linarith only [show (A.card:ℝ) ≤ 28 by exact_mod_cast c]
  have b := shell_tail m f (C:=2000) (by norm_num) B 4 (by decide) (by
    intro p hp
    have h := hs _ (mem_filter.mp hp).1
    have u : 4 ≤ rad m p := le_of_not_gt (mem_filter.mp hp).2
    exact ⟨h,u,model_far m _ _ h u⟩)
  have eq : (∑ p ∈ A, |f p|) + (∑ p ∈ B, |f p|) = ∑ p ∈ S, |f p| :=
    sum_filter_add_sum_filter_not _ _ _
  change ∑ p ∈ S, |f p| ≤ 5196
  norm_num at b
  linarith only [a,b,eq]

end RotorMode
end
#print axioms RotorMode.model_error
