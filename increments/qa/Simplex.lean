import Axial

noncomputable section
namespace Paired.Simplex
open Module Submodule Finset
open scoped RealInnerProductSpace
variable {d : ℕ}
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
def unit (i : Fin (d+1)) : Ambient d := EuclideanSpace.single i 1
def w (d : ℕ) : Ambient d := ∑ i, unit i
def n (d : ℕ) := ((d:ℝ) + 1)
def H (d : ℕ) : Submodule ℝ (Ambient d) := (ℝ ∙ w d)ᗮ

theorem unit_inner (i j : Fin (d+1)) : ⟪unit i,unit j⟫ = if i = j then 1 else 0 := by
  simp [unit,EuclideanSpace.inner_single_left]
theorem unit_w (i : Fin (d+1)) : ⟪unit i,w d⟫ = 1 := by
  rw [w,inner_sum]; simp only [unit_inner,sum_ite_eq,mem_univ,if_true]
theorem w_unit (i : Fin (d+1)) : ⟪w d,unit i⟫ = 1 := by rw [real_inner_comm,unit_w]
theorem w_self (d : ℕ) : ⟪w d,w d⟫ = n d := by
  change ⟪∑ i : Fin (d+1), unit i,w d⟫ = _
  rw [sum_inner];simp [unit_w,n]
theorem nz (d : ℕ) : n d ≠ 0 := by unfold n; positivity
theorem dim (d : ℕ) : finrank ℝ (H d) = d := by
  have nw : w d ≠ 0 := by intro q; have h := w_unit (0 : Fin (d+1)); simp [q] at h
  have u := (ℝ ∙ w d).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton nw,finrank_euclideanSpace_fin] at u
  unfold H; omega

def vertex (i : Fin (d+1)) : H d :=
  ⟨unit i - (n d)⁻¹ • w d,by
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,w_unit,inner_smul_right,w_self,inv_mul_cancel₀ (nz d),sub_self]⟩

theorem gram (i j : Fin (d+1)) :
    ⟪vertex i,vertex j⟫ = (if i = j then 1 else 0) - (n d)⁻¹ := by
  change ⟪unit i - (n d)⁻¹ • w d,unit j - (n d)⁻¹ • w d⟫ = _
  rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,inner_smul_right,
    inner_smul_right,unit_w,w_self,w_unit,unit_inner,inv_mul_cancel₀ (nz d)]
  ring

theorem centered (d : ℕ) : ∑ i : Fin (d+1), vertex i = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change (∑ i, (unit i - (n d)⁻¹ • w d)) = (0 : Ambient d)
  rw [sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_add,Nat.cast_one]
  change w d - n d • (n d)⁻¹ • w d = 0
  rw [smul_inv_smul₀ (nz d), sub_self]

abbrev Sites (d : ℕ) := Fin (d+1) × Bool
def scale (b : Bool) : ℝ := if b then 2 else 1
def X (i : Sites d) : H d := scale i.2 • vertex i.1
def p (d : ℕ) : Equiv.Perm (Sites d) := Equiv.prodCongr (Equiv.refl _) High.flipBool
def c (i : Sites d) : ℝ := if i.2 then -3 else 3
def r (d : ℕ) := 1 - (n d)⁻¹

theorem r_pos (hd : 1 ≤ d) : 0 < r d := by
  have h : 1 < n d := by
    unfold n
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem length (i : Sites d) : ‖X i‖^2 = scale i.2 ^ 2 * r d := by
  rw [X,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq,gram,if_pos rfl,r]

theorem tab (i j : Sites d) :
    dist2 X i j = (scale i.2 ^ 2 + scale j.2 ^ 2) * r d -
    2 * scale i.2 * scale j.2 * ((if i.1 = j.1 then 1 else 0) - (n d)⁻¹) := by
  rw [dist2,norm_sub_sq_real,length,length,X,X]
  have h : ⟪scale i.2 • vertex i.1, scale j.2 • vertex j.1⟫ =
      scale i.2 * (scale j.2 * ⟪vertex i.1,vertex j.1⟫) :=
    (real_inner_smul_left (vertex i.1) (scale j.2 • vertex j.1) (scale i.2)).trans
      (congrArg (scale i.2 * ·) (inner_smul_right (vertex i.1) (vertex j.1) (scale j.2)))
  rw [h,gram]
  ring

theorem within {i j : Fin (d+1)} (ij : i ≠ j) (b : Bool) :
    dist2 X (i,b) (j,b) = 2 * scale b ^ 2 := by
  rw [tab, r, if_neg (show (i,b).1 ≠ (j,b).1 from ij)]
  ring

theorem inj (hd : 1 ≤ d) : Function.Injective (X (d:=d)) := by
  rintro ⟨i,b⟩ ⟨j,t⟩ eq
  have h := congrArg (fun x : H d => ‖x‖^2) eq
  rw [length,length] at h
  have u : b = t := by
    have rp := r_pos hd
    cases b <;> cases t <;> first | rfl | (norm_num [scale] at h; linarith)
  subst t
  by_cases ij : i = j
  · rw [ij]
  have q := within ij b
  rw [dist2,eq,sub_self,norm_zero] at q
  cases b <;> norm_num [scale] at q

theorem changeEdges (i j : Sites d) (ne : i ≠ j) :
    dist2 X (p d i) (p d j) - dist2 X i j = c i + c j := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,t⟩
  by_cases ij : i = j
  · subst j
    cases b <;> cases t <;> first | exact (ne rfl).elim |
      (rw [tab,tab];simp [p,High.flipBool,scale,c];ring)
  cases b <;> cases t <;> rw [tab,tab] <;> simp [p,High.flipBool,scale,c,ij,r] <;> ring

theorem total (d : ℕ) : ∑ i : Sites d, X i = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,X,sum_add_distrib,← Finset.smul_sum,centered,smul_zero,add_zero]

theorem rowX (i : Sites d) :
    row (dist2 X) i = sz (Sites d) * (scale i.2 ^ 2 * r d) + ∑ j : Sites d, ‖X j‖^2 := by
  rw [High.raw_row,total,inner_zero_right,mul_zero,sub_zero,length]

theorem doubled (d : ℕ) (hd : 1 ≤ d) [LinearOrder (Sites d)] :
    finrank ℝ (H d) = d ∧ Fintype.card (Sites d) = 2*d + 2 ∧
    Function.Injective (X (d:=d)) ∧ ¬ AddTable (dist2 (X (d:=d))) ∧
    Uneven (dist2 (X (d:=d))) ∧ varied (X (d:=d)) ∧ Compensation (dist2 X) (p d) := by
  have card : Fintype.card (Sites d) = 2*d + 2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
  have m : 4 ≤ Fintype.card (Sites d) := by omega
  have a := distGood (X (d:=d))
  have na := nonadditive (inj hd) (by rw [dim,card]; omega)
  have ua : Uneven (dist2 (X (d:=d))) := by
    refine ⟨(0,false),(0,true),?_⟩
    rw [rowX,rowX]
    have h := mul_pos (show 0 < sz (Sites d) by linarith [size m]) (r_pos hd)
    change sz (Sites d) * (1^2 * r d) + _ ≠ sz (Sites d) * (2^2 * r d) + _
    intro q; linarith
  have bad : ¬Fix (dist2 X) (p d) := by
    intro q
    let i : Fin (d+1) := ⟨1,by omega⟩
    have t := changeEdges ((0,false) : Sites d) (i,false) (by simp [i,Fin.ext_iff])
    rw [q,sub_self] at t
    norm_num [c] at t
  refine ⟨dim d,card,inj hd,na,ua,(uneven_dist m _).mp ua,genuine m a na ua bad ?_⟩
  apply together m a c changeEdges (sz (Sites d) * (5 * r d) + 2 * ∑ j : Sites d, ‖X j‖^2)
  rintro ⟨i,b⟩
  rw [rowX,rowX]
  cases b <;> simp [p,High.flipBool,scale] <;> ring
end Paired.Simplex
#check @Paired.Simplex.doubled
#print axioms Paired.Simplex.doubled
#print axioms Paired.Simplex.within
