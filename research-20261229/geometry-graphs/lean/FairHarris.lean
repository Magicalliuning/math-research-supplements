import CubeLevels

/-! Harris correlation on a fair cube, including a prescribed open set.
The scalar inequality is the sharp one-bit reverse moment inequality. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {f g : Finset E → ℝ}

theorem harris (R W : Finset E) (hf : Monotone f ∧ Monotone g ∨
    Antitone f ∧ Antitone g) :
    avg R W f * avg R W g ≤ avg R W (fun x => f x*g x) := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    have hp : 0 ≤ (avg R (insert e W) f-avg R W f)*(avg R (insert e W) g-avg R W g) := by
      have hi (x : Finset E) : W ∪ x ≤ insert e W ∪ x :=
        union_subset_union (subset_insert _ _) Subset.rfl
      rcases hf with ⟨hf,hg⟩|⟨hf,hg⟩
      · exact mul_nonneg (sub_nonneg.mpr (show avg R W f ≤ avg R (insert e W) f from
          div_le_div_of_nonneg_right (sum_le_sum fun x _ => hf (hi x)) (by positivity)))
          (sub_nonneg.mpr (show avg R W g ≤ avg R (insert e W) g from
          div_le_div_of_nonneg_right (sum_le_sum fun x _ => hg (hi x)) (by positivity)))
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (show avg R (insert e W) f ≤ avg R W f from
          div_le_div_of_nonneg_right (sum_le_sum fun x _ => hf (hi x)) (by positivity)))
        (sub_nonpos.mpr (show avg R (insert e W) g ≤ avg R W g from
          div_le_div_of_nonneg_right (sum_le_sum fun x _ => hg (hi x)) (by positivity)))
    have hd (a : Finset E → ℝ) : avg (insert e R) W a =
        (avg R W a+avg R (insert e W) a)/2 := by linarith only [bit_add W a he]
    rw [hd,hd,hd]
    linarith only [ih W,ih (insert e W),hp]

theorem avg_shift (W R : Finset E) (e : E) (f : Finset E → ℝ) :
    avg R W (fun x => f (insert e x)) = avg R (insert e W) f := by
  simp only [avg,insert_union]

def reverseBase (j : ℕ) : ℝ := 2*(2:ℝ)^j-1

lemma reverse_ge (j : ℕ) : 1 ≤ reverseBase j := by
  unfold reverseBase
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

lemma sharp_one (j : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : 2*p ≤ 1) :
    1 ≤ (1-p)^j * (1+(reverseBase j-1)*p) := by
  induction j with
  | zero => norm_num [reverseBase]
  | succ j ih =>
    have hw := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1-p) j)
      (mul_nonneg (mul_nonneg hp (by linarith : 0 ≤ 1-2*p))
        (by linarith only [reverse_ge j] : 0 ≤ reverseBase j))
    unfold reverseBase at *
    rw [pow_succ,pow_succ (2:ℝ)]
    linarith only [ih,hw]

#print axioms harris
#print axioms sharp_one
end FairCube
