import Moments
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

theorem entry_square_bound {x y T : ℝ} (hx : -1/2 ≤ x) (hy : x ≤ y)
    (ht : 1/2 ≤ T) (he : y^2 ≤ T/2) : x^2 ≤ T/2 := by
  by_cases hz : 0 ≤ x
  · exact ((sq_le_sq₀ hz (hz.trans hy)).mpr hy).trans he
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (le_of_not_ge hz),ht,
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1/2-x by linarith)]

theorem small_head (w : Fin (n+1) → ℝ) (hw : Antitone w) (hl : ∀ i, -1/2 ≤ w i)
    (ht : 1/2 ≤ p2 w) (he : w 0 ^ 2 ≤ p2 w/2) (q : ℝ) :
    p4 w ≤ q^4+(p2 w-q^2)^2 := by
  have hh : p4 w ≤ p2 w * (p2 w/2) := by
    rw [p4,p2,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show w i ^ 4 = w i^2 * w i^2 by ring]
    exact mul_le_mul_of_nonneg_left
      (entry_square_bound (hl i) (hw (Fin.zero_le i)) ht he) (sq_nonneg _)
  linarith only [hh,sq_nonneg (p2 w-2*q^2)]

theorem large_head (w : Fin (n+1) → ℝ) (he : p2 w/2 ≤ w 0 ^ 2) (q : ℝ)
    (hq : w 0 ^ 2 ≤ q^2) : p4 w ≤ q^4+(p2 w-q^2)^2 := by
  have t : p4 w = w 0 ^ 4 + p4 (fun j : Fin n => w j.succ) := by
    rw [p4,Fin.sum_univ_succ]; rfl
  have e : p2 w = w 0 ^ 2 + p2 (fun j : Fin n => w j.succ) := by
    rw [p2,Fin.sum_univ_succ]; rfl
  have hh := fourth_easy (fun j : Fin n => w j.succ)
  rw [show p2 (fun j : Fin n => w j.succ) = p2 w-w 0^2 by linarith only [e]] at hh
  rw [t]
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ q^2+w 0^2-p2 w by linarith only [hq,he])]

theorem global_G (w : Fin (n+1) → ℝ) (hw : Antitone w) (hl : ∀ i, -1/2 ≤ w i)
    (ht : 1/2 ≤ p2 w) {q : ℝ} (hq : 1/2 ≤ q) (h : w 0 ≤ q) :
    p4 w ≤ q^4+(p2 w-q^2)^2 := by
  rcases le_total (w 0 ^ 2) (p2 w/2) with he|he
  · exact small_head w hw hl ht he q
  apply large_head w he
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ q+w 0 by linarith only [hq,hl 0])]

end
end Wave.Mom

#print axioms Wave.Mom.global_G
