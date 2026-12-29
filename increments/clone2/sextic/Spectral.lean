import sextic.Optimize

noncomputable section
namespace Clone2.Sextic
open Finset
variable {I : Type} [Fintype I]

def mom (u t : I → ℝ) (k : ℕ) := ∑ i, u i * t i ^ k
def data (B : ℝ) (u t : I → ℝ) : Data :=
  ⟨B,mom u t 0,mom u t 1,mom u t 2,mom u t 3⟩

def pairs (u t : I → ℝ) (j : ℕ) :=
  ∑ i, ∑ k, (u i * u k) * (t i * t k)^j * (t i - t k)^2

theorem pair_identity (u t : I → ℝ) (j : ℕ) :
    pairs u t j = 2*(mom u t j * mom u t (j+2) - mom u t (j+1)^2) := by
  have h (i k : I) :
      u i * u k * (t i*t k)^j * (t i-t k)^2 =
        u i*t i^(j+2)*(u k*t k^j) + u i*t i^j*(u k*t k^(j+2)) -
        2*(u i*t i^(j+1)*(u k*t k^(j+1))) := by rw [mul_pow];ring
  simp only [pairs,h,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,mom]
  ring

theorem pair_pos {u t : I → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i) (j : ℕ) :
    0 ≤ pairs u t j := by
  refine sum_nonneg fun i _ => sum_nonneg fun k _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hu i) (hu k))
    (pow_nonneg (mul_pos (ht i) (ht k)).le _)) (sq_nonneg _)

theorem flat {u t : I → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i) (hz : pairs u t 1 = 0) :
    pairs u t 0 = 0 := by
  have nn (i k) : 0 ≤ u i * u k * (t i*t k)^1 * (t i-t k)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hu i) (hu k)) (pow_nonneg (mul_pos (ht i) (ht k)).le _))
      (sq_nonneg _)
  have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun k _ => nn i k)).mp hz
  refine sum_eq_zero fun i hi => sum_eq_zero fun k hk => ?_
  have e := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp (eq i hi) k hk
  apply (mul_left_cancel₀ (mul_pos (ht i) (ht k)).ne')
  rw [pow_zero, mul_one,mul_zero]
  rw [pow_one] at e
  linarith only [e]

theorem regular (B : ℝ) {u t : I → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 < t i) :
    (data B u t).regular := by
  have nn (i) : 0 ≤ u i * t i ^ 1 := mul_nonneg (hu i) (pow_nonneg (ht i).le _)
  refine ⟨sum_nonneg (fun i _ => nn i),?_,?_,?_,?_⟩
  · change 0 ≤ mom u t 1 * mom u t (1+2) - mom u t (1+1)^2
    linarith only [pair_pos hu ht 1,pair_identity u t 1]
  · change 0 ≤ mom u t 0 * mom u t (0+2) - mom u t (0+1)^2
    linarith only [pair_pos hu ht 0,pair_identity u t 0]
  · intro h
    have e (i) : u i = 0 := by
      have e := (sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp h i (mem_univ _)
      exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (ht i).ne')
    simp [data,mom,e]
  · intro h
    have hz : pairs u t 1 = 0 := by rw [pair_identity,show mom u t 1*mom u t (1+2)
      - mom u t (1+1)^2 = 0 from h,mul_zero]
    have he := flat hu ht hz
    rw [pair_identity] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem eval (B : ℝ) (u t : I → ℝ) (a b : ℝ) :
    (data B u t).cost a b = B+∑ i, u i*(t i*(a+b*t i)^2 - 2*(a+b*t i)) := by
  have h (i) : u i*(t i*(a+b*t i)^2 - 2*(a+b*t i)) =
    a^2*(u i*t i^1)+2*a*b*(u i*t i^2)+b^2*(u i*t i^3) -
    2*(a*(u i*t i^0)+b*(u i*t i^1)) := by ring
  simp only [Data.cost,data,mom,h,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  ring

end Clone2.Sextic
