import FiveCount

open Matrix
noncomputable section
namespace V13.Orbit

def rowVec (A : Sq) (i : Fin 3) : E := WithLp.toLp 2 (A i)

theorem component (A : Sq) (x : E) (i : Fin 3) :
    inner ℝ (rowVec A i) x = action A x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

def wedge (y z : E) : E := Tet.pt
  (y 1*z 2 - y 2*z 1) (y 2*z 0 - y 0*z 2) (y 0*z 1 - y 1*z 0)

theorem wedgeNorm (y z : E) :
    ‖wedge y z‖^2 = ‖y‖^2*‖z‖^2 - (inner ℝ y z)^2 := by
  simp [wedge,Tet.pt,EuclideanSpace.norm_sq_eq,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_succ,Real.norm_eq_abs]
  ring

theorem detProduct (A : Sq) :
    A.det = inner ℝ (rowVec A 0) (wedge (rowVec A 1) (rowVec A 2)) := by
  simp [Matrix.det_fin_three,wedge,Tet.pt,rowVec,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_succ]
  ring

theorem threeRows (A : Sq) :
    A.det^2 ≤ ‖rowVec A 0‖^2 * ‖rowVec A 1‖^2 * ‖rowVec A 2‖^2 := by
  rw [detProduct]
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (rowVec A 0) (wedge (rowVec A 1) (rowVec A 2))) 2
  rw [sq_abs,mul_pow,wedgeNorm] at b
  apply b.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

theorem threeAM {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c ≤ 3) : a*b*c ≤ 1 := by
  have eq : 4*(1-a*b*c) = (1-a)^2*(4-a)+a*(b-c)^2+a*(3-a-b-c)*(3-a+b+c) := by ring
  have h₁ : 0 ≤ 4-a := by linarith
  have h₂ : 0 ≤ 3-a-b-c := by linarith
  have h₃ : 0 ≤ 3-a+b+c := by linarith
  have nn : 0 ≤ 4*(1-a*b*c) := by rw [eq];positivity
  linarith

theorem determinantBound (A : Sq) (h : ∑ i, ‖rowVec A i‖^2 ≤ 3) : |A.det| ≤ 1 := by
  have add : ‖rowVec A 0‖^2 + ‖rowVec A 1‖^2 + ‖rowVec A 2‖^2 ≤ 3 := by
    simpa [Fin.sum_univ_succ,add_assoc] using h
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (threeRows A).trans (threeAM (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) add)

theorem rowExpansion (A : Sq) (x y : E) :
    (∑ j, inner ℝ (rowVec A j) x * inner ℝ (rowVec A j) y) =
      inner ℝ (action A x) (action A y) := by
  simp only [component]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm];rfl

end V13.Orbit
