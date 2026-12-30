import FairHarris
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Force one edge. Both the event of doing as well as the fully
open graph and the exponential weight can be bounded in product form. -/
noncomputable section
open Finset Real
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {R W : Finset E} {e : E}

lemma Law.anti (hf : Law f) : Antitone f := by
  intro X Y h
  have h₁ (B : Finset E) : f (B ∪ X) ≤ f X := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert e B _ ih =>
      rw [insert_union]
      exact (sub_nonneg.mp (hf.range (B ∪ X) e).1).trans ih
  simpa only [union_eq_left.mpr h] using h₁ Y

omit [DecidableEq E] in
lemma level_nn (f : Finset E → ℝ) (t : ℝ) (X : Finset E) :
    0 ≤ level f t X := by unfold level mark; split <;> norm_num

lemma Law.up_level (hf : Law f) (t : ℝ) : Monotone (level f t) := by
  intro X Y h
  by_cases hx : f X ≤ t
  · simp only [level,mark,if_pos hx,if_pos ((hf.anti h).trans hx),le_refl]
  simpa only [level,mark,if_neg hx] using level_nn f t Y

lemma Law.level_force (hf : Law f)
    (hd : ∀ x a, drop f x a = 0 ∨ drop f x a = 1) (R W : Finset E) (e : E) (t : ℝ) :
    avg R (insert e W) (level f t) * (1-jump R W f e) ≤ avg R W (level f t) := by
  have hm : Monotone (fun x => level f t (insert e x)) := fun _ _ h =>
    hf.up_level t (insert_subset_insert e h)
  have hn : Monotone (fun x => 1-drop f x e) := fun _ _ h =>
    sub_le_sub_left (hf.diminish h e) 1
  have hi := harris R W (Or.inl ⟨hm,hn⟩)
  rw [avg_shift,← difference,avg_const, ] at hi
  rw [jump_value]
  apply hi.trans
  apply mono
  intro x _
  rcases hd (W ∪ x) e with hx|hx
  · have he := sub_eq_zero.mp hx
    simp only [hx,sub_zero,mul_one,level,mark,he,le_refl]
  rw [hx,sub_self,mul_zero]
  exact level_nn _ _ _

def expo (f : Finset E → ℝ) (j : ℕ) (x : Finset E) :=
  exp (log (reverseBase j)*f x)

lemma Law.expo_force (hf : Law f)
    (hd : ∀ x a, drop f x a = 0 ∨ drop f x a = 1) (R W : Finset E) (e : E) (j : ℕ) :
    avg R (insert e W) (expo f j) * (1+(reverseBase j-1)*jump R W f e) ≤
      avg R W (expo f j) := by
  have hq := reverse_ge j
  have hm : Antitone (fun x => expo f j (insert e x)) := fun _ _ h =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf.anti (insert_subset_insert e h))
      (log_nonneg hq))
  have hn : Antitone (fun x => 1+(reverseBase j-1)*drop f x e) := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonneg_left (hf.diminish h e) (sub_nonneg.mpr hq)) _
  have hi := harris R W (Or.inr ⟨hm,hn⟩)
  rw [avg_shift,avg_add,avg_const,avg_scale, ] at hi
  rw [jump_value]
  apply hi.trans
  apply mono
  intro x _
  rcases hd (W ∪ x) e with hx|hx
  · simp only [hx,mul_zero,add_zero,mul_one,expo,sub_eq_zero.mp hx,le_refl]
  rw [hx,mul_one,add_sub_cancel,expo,expo]
  have he : f (W ∪ x) = f (insert e (W ∪ x)) + 1 := by unfold drop at hx; linarith
  rw [he,mul_add,mul_one,exp_add,exp_log (by linarith : 0 < reverseBase j)]

#print axioms Law.level_force
#print axioms Law.expo_force
end FairCube
