import RowsBound
import Cone

/-!
Sharpness for the larger class of unconditioned phase arrays.
The explicit arrays are proved inadmissible and do not refute H4.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual RotorCycles
open RotorLog (dipoleH)

def sector (p : Pt) : ℕ :=
  if p.1 < 0 then (if p.2 ≤ -p.1 then 1 else 0)
  else if p.2 ≤ p.1 then 2 else 3

def polar (N : ℕ) (p : Pt) : ℤ :=
  if 1 ≤ p.2 ∧ p.2 ≤ N ∧ |p.1| ≤ N then (sector p:ℤ) else 0

lemma sector_pair {y : ℕ} (hy : 1 ≤ y) (t : ℕ) :
    rowCell 0 (sector ((t:ℤ),y)) (t,y) +
       (if t=0 then 0 else rowCell 0 (sector (-(t:ℤ),y)) (-(t:ℤ),y)) =
       (if y ≤ t then 2*jumpA y t else 0) + jumpB y t := by
  by_cases e : t=0
  · subst t
    have h : ¬(y:ℤ) ≤ 0 := by omega
    norm_num [rowCell,sector,h,flagA,flagB,tag,show ¬ y ≤ 0 by omega,show y ≠ 0 by omega]
  by_cases le : y ≤ t
  · have a : (y:ℤ) ≤ t := by exact_mod_cast le
    norm_num [rowCell,sector,le,a,e,show 0<t by omega,show ¬(t:ℤ)<0 by omega,flagA,flagB,tag]
    ring
  · have a : ¬(y:ℤ) ≤ t := by omega
    norm_num [rowCell,sector,le,a,e,show 0<t by omega,show ¬(t:ℤ)<0 by omega,flagA,flagB,tag]

lemma outer_telescope {y L : ℕ} (h : y ≤ L) :
    (∑ t ∈ range L, if y ≤ t then 2*jumpA y t else 0) =
      2*(aRow y y - aRow y L) := by
  induction L,h using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (by
      intro t ht
      rw [if_neg (not_le.mpr (mem_range.mp ht))]),sub_self,mul_zero]
  | succ L le ih => rw [sum_range_succ,if_pos le,ih,jumpA];ring

theorem sector_row {y N : ℕ} (hy : 1 ≤ y) (h : y ≤ N) :
    ∑ x ∈ Icc (-(N:ℤ)) N, rowCell 0 (sector (x,y)) (x,y) =
      (2/Real.pi)/y - (2*aRow y (N+1) + bRow y (N+1)) := by
  have a := row_split 0 (fun x => rowCell 0 (sector (x,y)) (x,y)) N
  simp only [zero_sub,zero_add] at a
  rw [a]
  simp only [sector_pair hy,sum_add_distrib]
  have e : (∑ t ∈ range (N+1), jumpB y t) = (1/Real.pi)/(y:ℝ) - bRow y (N+1) := by
    unfold jumpB
    rw [telescope,b_zero (by exact_mod_cast (show 0 < y from hy))]
  rw [outer_telescope (by omega),e,mul_sub,a_peak y hy]
  ring

lemma end_cost {y N : ℕ} (h : y ≤ N) :
    2*aRow y (N+1) + bRow y (N+1) ≤ 1/((N:ℝ)+1) := by
  have u : (y:ℝ) ≤ N := by exact_mod_cast h
  have t : (0:ℝ) < N+1 := by positivity
  have a : aRow y (N+1) ≤ (1/Real.pi)/((N:ℝ)+1) := by
    unfold aRow dipoleH
    rw [Nat.cast_succ]
    calc
      _ ≤ 1/Real.pi * (N+1:ℝ) / ((N:ℝ)+1)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      _ = _ := by field_simp
  have b : bRow y (N+1) ≤ (1/Real.pi)/((N:ℝ)+1) := by
    unfold bRow dipoleH
    rw [Nat.cast_succ]
    calc
      _ ≤ 1/Real.pi * (N+1:ℝ) / ((N:ℝ)+1)^2 :=
        le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/Real.pi*(y:ℝ))
            (by positivity : 0 < ((N:ℝ)+1)^2)
            (le_add_of_nonneg_right (sq_nonneg (y:ℝ))))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show (y:ℝ) ≤ (N:ℝ)+1 by linarith) (by positivity)) (by positivity))
      _ = _ := by field_simp
  have c : (3/Real.pi)/((N:ℝ)+1) ≤ 1/((N:ℝ)+1) :=
    div_le_div_of_nonneg_right ((div_le_one Real.pi_pos).mpr Real.pi_gt_three.le) t.le
  rw [show 3/Real.pi/((N:ℝ)+1) = 3*(1/Real.pi/((N:ℝ)+1)) by ring] at c
  linarith only [a,b,c]

lemma harmonic_below (N : ℕ) :
    Real.log ((N:ℝ)+1) ≤ ∑ y ∈ Icc 1 N, (1/(y:ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have x : (0:ℝ) < N+1 := by positivity
    have y : (0:ℝ) < N+1+1 := by positivity
    have t := Real.log_le_sub_one_of_pos (div_pos y x)
    rw [Real.log_div y.ne' x.ne',
      show ((N:ℝ)+1+1)/((N:ℝ)+1)-1 = 1/((N:ℝ)+1) by field_simp;ring] at t
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [t,ih]

theorem sectors (N : ℕ) :
    2/Real.pi*Real.log ((N:ℝ)+1) - 1 ≤
      ∑ y ∈ Icc 1 N, ∑ x ∈ Icc (-(N:ℤ)) N, rowCell 0 (sector (x,y)) (x,y) := by
  have a := mul_le_mul_of_nonneg_left (harmonic_below N) (show 0 ≤ 2/Real.pi by positivity)
  have c : (∑ _y ∈ Icc 1 N, 1/((N:ℝ)+1)) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show N+1-1=N by omega,mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine (sub_le_sub a c).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro y hy
  rw [sector_row (mem_Icc.mp hy).1 (mem_Icc.mp hy).2,mul_one_div]
  exact sub_le_sub_left (end_cost (mem_Icc.mp hy).2) _

theorem no_sectors {n H N : ℕ} (hN : 1 ≤ N) : ¬ Decode n H (polar N) := by
  intro h
  let z := guess H (polar N)
  have b : Balanced n z := decode_balanced h
  have res (p : Pt) : z p % 4 = polar N p := by
    have a := h.1.1 p
    unfold z guess
    omega
  have d : polar N (N,1) = 2 := by
    simp [polar,sector,show (1:ℤ) ≤ N by omega]
  have z2 : 2 ≤ z (N,1) := by
    have e := res (N,1)
    have a := RotorCone.nonnegative b (N,1)
    omega
  obtain ⟨S,hs⟩ := b.1
  let A := S.filter (fun p => p.2=1 ∧ (N:ℤ) < p.1 ∧ 0 < z p)
  have r := RotorCone.east_forced b (le_refl 1) z2
  have ne : A.Nonempty := ⟨(N+1,1),mem_filter.mpr ⟨hs _ r.ne',rfl,by dsimp;omega,r⟩⟩
  obtain ⟨⟨x,y⟩,m,g⟩ := exists_max_image A Prod.fst ne
  obtain ⟨e,gt,a⟩ := (mem_filter.mp m).2
  change y=1 at e
  subst y
  change (N:ℤ) < x at gt
  have full := res (x,1)
  have pm : polar N (x,1)=0 := by
    simp [polar,show ¬ |x| ≤ (N:ℤ) from not_le.mpr (gt.trans_le (le_abs_self x))]
  have next := RotorCone.east_forced b (x:=x) (y:=1) le_rfl (by omega)
  have t : x+1 ≤ x := g (x+1,1) (mem_filter.mpr ⟨hs _ next.ne',rfl,by dsimp;omega,next⟩)
  omega

end RotorMode
end
#print axioms RotorMode.sectors
#print axioms RotorMode.no_sectors
