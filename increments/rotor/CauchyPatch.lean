import Transfer
import Mathlib

/-!
A telescoping representative of the inverse-square angular term.
Horizontal shifts of the observation site act by first differences.
The correction is summable for every labeling, with no rotor assumptions.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual

def zeta (m : ℤ) (p : Pt) : ℂ := ⟨((p.1-m:ℤ):ℝ),((p.2-1:ℤ):ℝ)⟩
def mark (a : ℕ) : ℂ := ⟨tag 1 a - tag 3 a, tag 2 a⟩
def proj (a : ℕ) (z : ℂ) := (mark a*z).re / Real.pi
def prim (m : ℤ) (a : ℕ) (p : Pt) := proj a (zeta m p)⁻¹
def jump (m : ℤ) (a : ℕ) (p : Pt) := prim m a p - prim (m-1) a p

theorem complex_cell (m : ℤ) (a : ℕ) (p : Pt) :
    angular m a p = proj a ((zeta m p)^2)⁻¹ := by
  simp only [angular,proj,Complex.mul_re,Complex.inv_re,Complex.inv_im,map_pow,
    Complex.normSq_apply,vert,horiz,zeta,mark]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,div_eq_mul_inv,mul_inv_rev]
  ring

lemma norm_mark (a : ℕ) : ‖mark a‖ ≤ Real.pi := by
  have h : ‖mark a‖^2 ≤ 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    unfold mark tag
    split_ifs <;> norm_num
  nlinarith only [h,Real.pi_gt_three]

lemma proj_small (a : ℕ) (v : ℂ) : |proj a v| ≤ ‖v‖ := by
  rw [proj,abs_div,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos,mul_comm ‖v‖ Real.pi]
  exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (norm_mark a) (norm_nonneg _)))

lemma proj_sub (a : ℕ) (z w : ℂ) : proj a (z-w) = proj a z - proj a w := by
  rw [proj,proj,proj,mul_sub,Complex.sub_re,sub_div]

lemma lower_zeta (m : ℤ) (p : Pt) (hy : 1 ≤ p.2) :
    (rad m p:ℝ) ≤ ‖zeta m p‖ := by
  rcases p with ⟨x,y⟩
  rw [rad_cast hy]
  exact max_le (Complex.abs_re_le_norm (zeta m (x,y))) ((le_abs_self (zeta m (x,y)).im).trans
    (Complex.abs_im_le_norm (zeta m (x,y))))

lemma zeta_small (m : ℤ) (p : Pt) (hy : 1 ≤ p.2) : ‖(zeta m p)⁻¹‖ ≤ 1 := by
  by_cases h : rad m p = 0
  · have a := h
    unfold rad at a
    have e : p.1-m = 0 := by omega
    have f : p.2-1 = 0 := by omega
    have w : zeta m p = 0 := by apply Complex.ext <;> simp [zeta,e,f]
    simp [w]
  have v : (1:ℝ) ≤ rad m p := by exact_mod_cast (show 1 ≤ rad m p by omega)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (v.trans (lower_zeta m p hy))

lemma prim_small (m : ℤ) (a : ℕ) (p : Pt) (hy : 1 ≤ p.2) :
    |prim m a p| ≤ 1 := (proj_small _ _).trans (zeta_small m p hy)

lemma prim_decay (m : ℤ) (a : ℕ) (p : Pt) (hy : 1 ≤ p.2) (hr : 1 ≤ rad m p) :
    |prim m a p| ≤ 1/(rad m p:ℝ) := by
  refine (proj_small _ _).trans ?_
  rw [norm_inv,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (lower_zeta m p hy)

lemma inv_difference {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    v⁻¹-w⁻¹=(w-v)/(v*w) := by field_simp

lemma zeta_diff (p : Pt) (m j : ℤ) : zeta m p - zeta j p = ((j-m:ℤ):ℂ) := by
  apply Complex.ext <;> simp [zeta] <;> ring

lemma prim_diff (m j : ℤ) (a : ℕ) (p : Pt) (hy : 1 ≤ p.2)
    (h : 1 ≤ rad m p) (g : 1 ≤ rad j p) :
    |prim m a p - prim j a p| ≤ |((m-j:ℤ):ℝ)|/((rad m p:ℝ)*(rad j p:ℝ)) := by
  have v := lower_zeta m p hy
  have w := lower_zeta j p hy
  have pm : 0 < (rad m p:ℝ) := by positivity
  have pj : 0 < (rad j p:ℝ) := by positivity
  rw [prim,prim,← proj_sub]
  refine (proj_small _ _).trans ?_
  rw [inv_difference (norm_pos_iff.mp (pm.trans_le v)) (norm_pos_iff.mp (pj.trans_le w)),
    zeta_diff,norm_div,norm_mul,Complex.norm_intCast]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos pm pj)
    (mul_le_mul v w pj.le (norm_nonneg _))

lemma jump_far (m : ℤ) (a : ℕ) (p : Pt) (hy : 1 ≤ p.2) (h : 4 ≤ rad m p) :
    |angular m a p - jump m a p| ≤ 2/(rad m p:ℝ)^3 := by
  let r : ℝ := rad m p
  have hr : (4:ℝ) ≤ r := by unfold r; exact_mod_cast h
  have hp : 0 < r := by linarith
  let v := zeta m p
  let w := zeta (m-1) p
  have l : r ≤ ‖v‖ := lower_zeta m p hy
  have sub : w-v=1 := by unfold w v;rw [zeta_diff,sub_sub_cancel,Int.cast_one]
  have tri : ‖v‖ ≤ ‖w‖ + 1 := by
    have q := norm_sub_le w (w-v)
    rw [sub_sub_cancel,sub,norm_one] at q
    exact q
  have u : r/2 ≤ ‖w‖ := by linarith
  have vn := norm_pos_iff.mp (hp.trans_le l)
  have wn := norm_pos_iff.mp ((half_pos hp).trans_le u)
  have alg : (v^2)⁻¹ - (v⁻¹ - w⁻¹) = 1/(v^2*w) := by
    rw [inv_difference vn wn,sub]
    field_simp
    linear_combination sub
  rw [complex_cell,jump,prim,prim,← proj_sub,← proj_sub]
  refine (proj_small _ _).trans ?_
  change ‖(v^2)⁻¹ - (v⁻¹ - w⁻¹)‖ ≤ 2/r^3
  rw [alg,norm_div,norm_one,norm_mul,norm_pow]
  calc
    _ ≤ 1/(r^2*(r/2)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hp.le l 2) u (by positivity) (by positivity))
    _ = _ := by field_simp

theorem jump_error (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) (hs : ∀ p ∈ S, 1 ≤ p.2) :
    ∑ p ∈ S, |angular m (d p) p - jump m (d p) p| ≤ 145 := by
  let f (p : Pt) := angular m (d p) p - jump m (d p) p
  let A := S.filter (fun p => rad m p < 4)
  let B := S.filter (fun p => ¬rad m p < 4)
  have c := near_size (m:=m) (S:=A) fun p hp =>
    ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have small (p : Pt) (hp : p ∈ A) : |f p| ≤ 5 := by
    have y := hs p (mem_filter.mp hp).1
    exact (abs_sub _ _).trans ((add_le_add (angular_bound _ _ _)
      ((abs_sub _ _).trans (add_le_add (prim_small _ _ p y) (prim_small _ _ p y)))).trans
         (by norm_num))
  have x := sum_le_sum small
  rw [sum_const,nsmul_eq_mul] at x
  have y := shell_tail m f (by norm_num : (0:ℝ) ≤ 2) B 4 (by decide) (by
    intro p hp
    have z := hs _ (mem_filter.mp hp).1
    have w := le_of_not_gt (mem_filter.mp hp).2
    exact ⟨z,w,jump_far m (d p) p z w⟩)
  have t : (∑ p ∈ A, |f p|) + (∑ p ∈ B, |f p|) = ∑ p ∈ S, |f p| :=
    sum_filter_add_sum_filter_not _ _ _
  change ∑ p ∈ S, |f p| ≤ 145
  norm_num at y
  linarith only [x,y,t,show (A.card:ℝ) ≤ 28 by exact_mod_cast c]

end RotorMode
end
#print axioms RotorMode.complex_cell
#print axioms RotorMode.prim_diff
#print axioms RotorMode.jump_error
