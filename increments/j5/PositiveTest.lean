import TopPencil

/-! A positive test vector gives an exact check of a Hildebrand pencil
by weighted sums of squares. -/
noncomputable section
open Matrix
namespace Qutrit.Cubic

theorem positive_test {x : Spec} (ho : Antitone x) {d e : Fin 9} (hd : 1 ≤ d)
    (p : Qutrit.V) (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 ≤ (H x d e *ᵥ p) i) :
    (H x d e).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro u
  let v : Qutrit.V := fun i => u i / p i
  have he : u = p * v := by
    funext i
    exact (mul_div_cancel₀ (u i) (hp i).ne').symm
  rw [he]
  have h1 (i : Fin 3) : 0 ≤ p i * (H x d e *ᵥ p) i * v i ^ 2 :=
    mul_nonneg (mul_nonneg (hp i).le (hr i)) (sq_nonneg _)
  have h2 (a b : Fin 9) (hab : a ≤ b) (i j : Fin 3) :
      0 ≤ (x a - x b) * p i * p j * (v i - v j)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (ho hab)) (hp i).le)
      (hp j).le) (sq_nonneg _)
  have h := add_nonneg (add_nonneg (add_nonneg (h1 0) (h1 1)) (h1 2))
    (add_nonneg (add_nonneg (h2 0 7 (by decide) 0 1) (h2 1 d hd 0 2))
      (h2 2 4 (by decide) 1 2))
  apply h.trans_eq
  simp [H,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

def direction : Qutrit.V := ![4093559844,3140701000,2753143000]

theorem cap_first : Feasible (reflected first (97062/100000)) := by
  have ho : Antitone (reflected first (97062/100000)) :=
    fun _ _ h => sub_le_sub_left (first_laws.1 h) _
  have hp : ∀ i, 0 < direction i := by intro i; fin_cases i <;> norm_num [direction]
  refine ⟨ho,fun i => le_trans ?_ (ho (Fin.le_last i)),
    positive_test ho (by decide) direction hp ?_,positive_test ho (by decide) direction hp ?_⟩
  · norm_num [reflected,first,Fin.last]
  all_goals
    intro i
    fin_cases i <;> norm_num [H, Matrix.mulVec, dotProduct, direction, reflected, first, Fin.sum_univ_succ]

#print axioms positive_test
#print axioms cap_first
end Qutrit.Cubic
