import GapAudit
open Set
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

omit [Fintype ι] in
theorem diameterSq (b : box v r) (i j) : ‖v i-v j‖^2 ≤ 12 := by
  have e (k : Fin 3) : ‖(v i-v j) k‖^2 ≤ (2:ℝ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖v i k-v j k‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith only [b.2.2 i k,b.2.2 j k])
  rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)).trans (by norm_num)

theorem radiusSq (b : box v r) (i) : 4*‖spoke v i‖^2 ≤ 27 := by
  obtain ⟨j,q⟩ := opposite (fullBox b) (spoke v i) i
  change inner ℝ (spoke v i) (spoke v i) ≤ -3 * inner ℝ (spoke v i) (spoke v j) at q
  rw [real_inner_self_eq_norm_sq] at q
  have e : v i-v j = spoke v i-spoke v j := by unfold spoke;abel
  have s := diameterSq b i j
  rw [e,norm_sub_sq_real] at s
  have pos := sq_nonneg ‖spoke v i + (3:ℝ) • spoke v j‖
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3),
    real_inner_smul_right] at pos
  linarith only [q,s,pos]

theorem lossLower (b : box v r) (p : ι → ι) (u : E) (i : ι) :
    -(27/16)*‖u‖^2 ≤ loss v p u i := by
  have q := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (spoke v (p i))) 2
  rw [sq_abs,mul_pow] at q
  have bd := mul_le_mul_of_nonneg_left (radiusSq b (p i)) (sq_nonneg ‖u‖)
  rw [loss,show v i-v (p i) = spoke v i-spoke v (p i) by unfold spoke;abel,
    inner_sub_right]
  linarith only [sq_nonneg (2*inner ℝ u (spoke v i)-inner ℝ u (spoke v (p i))),q,bd]

theorem remainder (b : box v r) (tree : rooted r p) (u : E) {J : Type} [Fintype J]
    (a : J → E) (ok : ∀ i, i ≠ r → loss v p u i + ∑ j, loss v p (a j) i ≤ 0) :
    ‖u‖^2 ≤ 162*((Fintype.card ι - 1 : ℕ):ℝ)*(∑ j, ‖a j‖^2) := by
  have le (i) (n : i ≠ r) : loss v p u i ≤ (27/16) * ∑ j, ‖a j‖^2 := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lossLower b p (a j) i)
    rw [← Finset.mul_sum] at t
    linarith only [t,ok i n]
  have e := rankBound b tree u (by positivity) le
  linarith only [e]

theorem nearLine13 {v : Fin 13 → E} {p : Fin 13 → Fin 13} {r : Fin 13}
    (b : box v r) (tree : rooted r p) (u w z : E)
    (ok : ∀ i, i ≠ r → loss v p u i + loss v p w i + loss v p z i ≤ 0) :
    ‖u‖^2 ≤ 1944*(‖w‖^2+‖z‖^2) := by
  have e := remainder b tree u (J:=Fin 2) ![w,z] (by
    intro i n;simpa [Fin.sum_univ_succ,add_assoc] using ok i n)
  norm_num [Fin.sum_univ_succ] at e
  exact e

end V13.Orbit
