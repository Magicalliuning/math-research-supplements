import Truncated

/-!
A parabolic moment bound on every time window of the all-south walk.
The integer R is arbitrary. No relation to the starting time is required.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorWindow
open Finset RotorDual RotorMode OMA.S_oeis_a402155

def receipt (a h : ℕ) (x : ℤ) : ℝ := (c (a+h) x:ℝ) - c a x

lemma positive (a h : ℕ) (x : ℤ) : 0 ≤ receipt a h x := by
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  rcases mem_filter.mp hi with ⟨t,e⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp t).1,by have := (mem_Icc.mp t).2;omega⟩,e⟩

def band (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) R

def bill (R : ℕ) (p : Pt) : ℝ :=
  if 1 ≤ p.2 ∧ active R p then ((4*((R:ℤ)-p.2):ℤ):ℝ) else 0

lemma row_sum (R : ℕ) (A : Finset ℤ) (y : ℤ) :
    ∑ x ∈ A, bill R (x,y) ≤
    if 1 ≤ y ∧ y ≤ R then (2*((R:ℝ)-y)+1)* (4*((R:ℝ)-y)) else 0 := by
  let S := A.filter fun x => 1 ≤ y ∧ |x| < (R:ℤ)-y
  have eq : ∑ x ∈ A, bill R (x,y) = (S.card:ℝ)*(4*((R:ℝ)-y)) := by
    have sum : ∑ _x ∈ S, 4*((R:ℝ)-y) = (S.card:ℝ)*(4*((R:ℝ)-y)) := by
      rw [sum_const,nsmul_eq_mul]
    rw [← sum]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    simp only [bill,active]
    push_cast
    rfl
  rw [eq]
  split
  · rename_i h
    have sub : S ⊆ Icc (y-(R:ℤ)) ((R:ℤ)-y) := by
      intro x hx
      have u := abs_lt.mp (mem_filter.mp hx).2.2
      rw [mem_Icc];omega
    have a := card_le_card sub
    rw [Int.card_Icc] at a
    have b : (S.card:ℤ) ≤ 2*((R:ℤ)-y)+1 := by omega
    have d : (S.card:ℝ) ≤ 2*((R:ℝ)-y)+1 := by exact_mod_cast b
    exact mul_le_mul_of_nonneg_right d (by linarith [show (y:ℝ) ≤ R by exact_mod_cast h.2])
  · rename_i h
    have e : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have a := (mem_filter.mp hx).2
      have t := abs_nonneg x
      omega
    rw [e,card_empty,Nat.cast_zero,zero_mul]

lemma cone_sum {R : ℕ} {B : ℤ} (le : (R:ℤ) ≤ B) :
    ∑ p ∈ faces B, bill R p ≤ (8/3:ℝ)*(R:ℝ)^3 := by
  let g (i : ℕ) := (8/3:ℝ)*(i:ℝ)^3
  let W (y : ℤ) := (2*((R:ℝ)-y)+1) * (4*((R:ℝ)-y))
  rw [faces,sum_product_right]
  calc
    _ ≤ ∑ y ∈ Icc (0:ℤ) B, if 1 ≤ y ∧ y ≤ (R:ℤ) then W y else 0 :=
      sum_le_sum (fun y _ => row_sum R _ y)
    _ = ∑ y ∈ Icc (1:ℤ) R, W y := by
      rw [← sum_filter]
      congr 1
      ext y
      simp only [mem_filter,mem_Icc]
      omega
    _ = ∑ i ∈ range R, W ((R:ℤ)-i) := by
      symm
      apply sum_bij' (fun (i : ℕ) _ => (R:ℤ)-i) (fun (y : ℤ) _ => ((R:ℤ)-y).toNat)
      · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
      · intro y hy;rw [mem_Icc] at hy;rw [mem_range];omega
      · intro i _;omega
      · intro y hy;rw [mem_Icc] at hy;omega
      · intro i _;rfl
    _ ≤ ∑ i ∈ range R, (g (i+1) - g i) := by
      apply sum_le_sum
      intro i _
      unfold g W
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    _ = _ := by rw [sum_range_sub];simp [g]

lemma at_floor (R : ℕ) (x : ℤ) (h : x ∈ band R) :
    roof R (x,0) = (R:ℝ)^2-(x:ℝ)^2 := by
  have : |x| ≤ (R:ℤ)-0 := by rw [sub_zero,abs_le];exact mem_Icc.mp h
  rw [roof,on this]
  push_cast
  ring

theorem test_interval (a h R : ℕ) (hr : 1 ≤ R) :
    (h:ℝ)*((R:ℝ)-1)^2 - (8/3:ℝ)*(R:ℝ)^3 ≤
      ∑ x ∈ band R, receipt a h x * ((R:ℝ)^2-(x:ℝ)^2) := by
  obtain ⟨X,u⟩ := large a
  obtain ⟨Y,v⟩ := large (a+h)
  let B := max (max X Y) (R:ℤ)
  have bx : X ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have by' : Y ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have br : (R:ℤ) ≤ B := le_max_right _ _
  have z := general_test (u B bx) (roof R)
  have t := general_test (v B by') (roof R)
  have s : roof R (0,1) = ((R:ℝ)-1)^2 := by
    rw [roof,on (show |(0:ℤ)| ≤ (R:ℤ)-1 by rw [abs_zero];omega)]
    push_cast
    ring
  rw [s] at z t
  rw [Nat.cast_add] at t
  have eq : ∑ x ∈ band R, receipt a h x * ((R:ℝ)^2-(x:ℝ)^2) =
      ∑ x ∈ Icc (-B) B, receipt a h x * roof R (x,0) := by
    calc
      _ = ∑ x ∈ band R, receipt a h x * roof R (x,0) :=
        sum_congr rfl (fun x hx => by rw [at_floor _ _ hx])
      _ = _ := by
        apply sum_subset
        · intro x hx
          have := mem_Icc.mp hx
          rw [mem_Icc];omega
        · intro x _ no
          have a : (R:ℤ)-0 ≤ |x| := by
            simp only [band,mem_Icc] at no
            rw [sub_zero,le_abs]
            omega
          rw [roof,off a,Int.cast_zero,mul_zero]
  have bound : ∑ p ∈ faces B, (site (a+h) (roof R) p - site a (roof R) p) ≤
      (8/3:ℝ)*(R:ℝ)^3 :=
    (sum_le_sum (s:=faces B) (fun p hp =>
      site_upper R a h p (mem_Icc.mp (mem_product.mp hp).2).1)).trans (cone_sum br)
  rw [sum_sub_distrib] at bound
  rw [eq]
  simp only [receipt,sub_mul,sum_sub_distrib]
  linarith only [z,t,bound]

/-- The first term charges every landing outside the band exactly R².
Inside the band the charge is its squared location. -/
theorem truncated_moment (a h R : ℕ) (hr : 1 ≤ R) :
    ((h:ℝ) - ∑ x ∈ band R, receipt a h x)*(R:ℝ)^2 +
      ∑ x ∈ band R, receipt a h x * (x:ℝ)^2 ≤
    (2*(R:ℝ)-1)*h + (8/3:ℝ)*(R:ℝ)^3 := by
  have s := test_interval a h R hr
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at s
  linarith only [s]

theorem missed (a h R : ℕ) (hr : 1 ≤ R) :
    (h:ℝ) - ∑ x ∈ band R, receipt a h x ≤
      2*h/(R:ℝ)+(8/3:ℝ)*R := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have c := truncated_moment a h R hr
  have p := sum_nonneg (s:=band R)
    (f:=fun x => receipt a h x*(x:ℝ)^2) (fun x _ => mul_nonneg (positive _ _ _) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hR)
  rw [add_mul,div_mul_eq_mul_div]
  have e : 2*(h:ℝ)*(R:ℝ)^2/(R:ℝ) = 2*h*R := by field_simp
  rw [e]
  linarith only [p,c,Nat.cast_nonneg (α:=ℝ) h]

end RotorWindow
end
#print axioms RotorWindow.test_interval
#print axioms RotorWindow.truncated_moment
#print axioms RotorWindow.missed
