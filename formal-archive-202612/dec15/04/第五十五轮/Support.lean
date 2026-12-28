import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Support55
variable {K I : Type} [Field K] [Fintype I]

theorem paired (w : I → I → K) (B f g : I → K) (n : K) (hn : n ≠ 0)
    (hb : ∀ j, ∑ i, B i * w i j = n * B j)
    (hg : ∀ i, ∑ j, w i j * f j = n * g i) :
    ∑ i, B i * g i = ∑ j, B j * f j := by
  apply mul_left_cancel₀ hn
  calc
    n * ∑ i, B i * g i = ∑ i, B i * (n * g i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, ∑ j, B i * w i j * f j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hg i, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j, (n * B j) * f j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hb j, Finset.sum_mul]
    _ = n * ∑ j, B j * f j := by
      simp only [Finset.mul_sum, mul_assoc]

theorem no_orthogonal_witness (w : I → I → K) (B f g : I → K) (n : K) (o : I)
    (hn : n ≠ 0) (hb : ∀ j, ∑ i, B i * w i j = n * B j)
    (hg : ∀ i, ∑ j, w i j * f j = n * g i)
    (ho : B o = 1) (hfo : f o ≠ 0)
    (hf : ∀ i, i ≠ o → B i * f i = 0) (hz : ∀ i, B i * g i = 0) : False := by
  have h := paired w B f g n hn hb hg
  rw [Finset.sum_eq_zero (fun i _ => hz i), Finset.sum_eq_single o, ho, one_mul] at h
  · exact hfo h.symm
  · exact fun i _ he => hf i he
  · simp

theorem slice_sign (n plus minus : ℕ) (hn : n % 2 = 1)
    (hp : 2 * plus ≤ n+1) (hm : 2 * minus < n+1)
    (hneq : 2 * plus ≠ n+1) :
    2 * plus + 1 ≤ n ∧ 2 * minus + 1 ≤ n := by omega

theorem cross_ratio (x y z : K) (h : x*y ≠ 0) :
    (y*z)/(x*y)=z/x := by
  have hx : x ≠ 0 := left_ne_zero_of_mul h
  rw [div_eq_div_iff h hx]
  ring

theorem two_axes (r : ℕ) (h : 5 ≤ r^2) (hr : r ≤ 2) : False := by
  have h1 := Nat.pow_le_pow_left hr 2
  omega

theorem triangular (a b c u v w x y z : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₃ : c*z = 0) (h₂ : b*y + w*z = 0) (h₁ : a*x + u*y + v*z = 0) :
    z = 0 ∧ y = 0 ∧ x = 0 := by
  have hz := (mul_eq_zero.mp h₃).resolve_left hc
  rw [hz, mul_zero, add_zero] at h₂
  have hy := (mul_eq_zero.mp h₂).resolve_left hb
  rw [hy, hz, mul_zero, mul_zero, add_zero, add_zero] at h₁
  exact ⟨hz, hy, (mul_eq_zero.mp h₁).resolve_left ha⟩

#print axioms paired
#print axioms no_orthogonal_witness
#print axioms slice_sign
#print axioms cross_ratio
#print axioms two_axes
#print axioms triangular

end Support55
