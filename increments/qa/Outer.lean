import Split
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Paired
open Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Tab I} {B : Tab J} {g : Equiv.Perm I} {h : Equiv.Perm J}

theorem rect_scale (n : 4 ≤ Fintype.card I) (a : Good A) (g : Equiv.Perm I) (u v : ℝ)
    (prod : ∀ i j k l, i ≠ j → k ≠ l → Apart i j k l →
      rect A (g i) (g j) (g k) (g l) * u = rect A i j k l * v) :
    ∀ i j, res A (g i) (g j) * u = res A i j * v := by
  let C : Tab I := fun i j => res A (g i) (g j) * u - res A i j * v
  have c : Good C := by
    constructor
    · intro i j
      simp only [C, a.residual.sym i j, a.residual.sym (g i) (g j)]
    · intro i
      simp [C, a.residual.diag]
  have r (i) : row C i = 0 := by
    unfold row
    simp only [C, sum_sub_distrib, ← sum_mul, Equiv.sum_comp g (res A (g i)),
      ← row_def, zero_res n a, zero_mul, sub_zero]
  have t : Vanish C := by
    intro i j k l ij kl s
    have gs : Apart (g i) (g j) (g k) (g l) :=
      ⟨g.injective.ne s.1,g.injective.ne s.2.1,g.injective.ne s.2.2.1,g.injective.ne s.2.2.2⟩
    have p := prod i j k l ij kl s
    rw [← res_rect A gs, ← res_rect A s] at p
    unfold rect at *
    unfold C
    linear_combination p
  exact fun i j => sub_eq_zero.mp (kernel_zero n c r t i j)

theorem res_outer (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (p : Hold A B g h) (i j : I) (x y : J) :
    res A (g i) (g j) * res B (h x) (h y) = res A i j * res B x y := by
  classical
  have m : 4 ≤ Fintype.card J := by rw [← Fintype.card_congr e]; exact n
  rw [mul_comm, mul_comm (res A i j)]
  apply rect_scale m b h _ _ _ x y
  intro x y z w xy zw d
  rw [mul_comm, mul_comm _ (res A i j)]
  apply rect_scale n a g _ _ _ i j
  intro i j k l ij kl s
  exact compare_rect e (pull A g) A (pull B h) B (fun _ _ => a.sym _ _) a.sym
    (fun _ _ => b.sym _ _) b.sym (hold_iff.mp p) i j k l x y z w ij kl s xy zw d

def Sign (t : ℝ) := t = 1 ∨ t = -1
def Signs (u : I → ℝ) (v : J → ℝ) (g : Equiv.Perm I) (h : Equiv.Perm J) : Prop :=
  (∀ i, u i = 0) ∨ (∀ j, v j = 0) ∨
    ∃ t, Sign t ∧ (∀ i, u (g i) = t * u i) ∧ (∀ j, v (h j) = t * v j)

omit [Fintype J] in
theorem outer_iff (u : I → ℝ) (v : J → ℝ) :
    (∀ i j, u (g i) * v (h j) = u i * v j) ↔ Signs u v g h := by
  constructor
  · intro p
    by_cases a : ∀ i, u i = 0
    · exact Or.inl a
    by_cases b : ∀ j, v j = 0
    · exact Or.inr (Or.inl b)
    push Not at a b
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    have hv : v (h j) ≠ 0 := right_ne_zero_of_mul (by rw [p]; exact mul_ne_zero hi hj :
      u (g i) * v (h j) ≠ 0)
    let t := v j / v (h j)
    have hu (k) : u (g k) = t * u k := by
      apply mul_right_cancel₀ hv
      rw [p, mul_right_comm, show t * v (h j) = v j from div_mul_cancel₀ _ hv, mul_comm]
    have hs : (∑ k, u k ^ 2) ≠ 0 :=
      ne_of_gt (sum_pos' (fun k _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩)
    have ht : t^2 = 1 := by
      apply mul_right_cancel₀ hs
      rw [one_mul, mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp g (fun k => u k ^ 2))
      apply sum_congr rfl
      intro k _
      rw [hu, mul_pow]
    refine Or.inr (Or.inr ⟨t, sq_eq_one_iff.mp ht,hu,?_⟩)
    intro k
    apply mul_left_cancel₀ hi
    have q := p i k
    rw [hu] at q
    rcases sq_eq_one_iff.mp ht with H|H <;> rw [H] at q ⊢ <;> nlinarith
  · rintro (a|b|⟨t,ht,a,b⟩) i j
    · simp [a]
    · simp [b]
    · rw [a,b]
      rcases ht with rfl|rfl <;> ring

def flat (A : Tab I) (p : I × I) := A p.1 p.2
def both (g : Equiv.Perm I) : Equiv.Perm (I × I) := Equiv.prodCongr g g

theorem res_sign (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (p : Hold A B g h) (na : ¬ AddTable A) (nb : ¬ AddTable B) :
    ∃ t, Sign t ∧ (∀ i j, res A (g i) (g j) = t * res A i j) ∧
      (∀ i j, res B (h i) (h j) = t * res B i j) := by
  have m : 4 ≤ Fintype.card J := by rw [← Fintype.card_congr e]; exact n
  have u : Signs (flat (res A)) (flat (res B)) (both g) (both h) :=
    (outer_iff _ _).mp (fun i j => res_outer n e a b p i.1 i.2 j.1 j.2)
  rcases u with c|c|⟨t,ht,c,d⟩
  · exact (na ((additive_iff n a).mpr (fun i j => c (i,j)))).elim
  · exact (nb ((additive_iff m b).mpr (fun i j => c (i,j)))).elim
  · exact ⟨t,ht,fun i j => c (i,j),fun i j => d (i,j)⟩
end Paired
