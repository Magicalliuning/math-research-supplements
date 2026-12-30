import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CATail

theorem elimination {K : Type*} [Field K] {x B S T U V : K}
    (h : V*S = 1-x*U) (hv : V ≠ 0) (hx : x=B) :
    S=T ↔ 1-B*U-V*T=0 := by
  rw [← hx, ← h, ← mul_sub]
  exact ⟨fun e => by rw [e,sub_self,mul_zero],
    fun e => sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hv)⟩

theorem rowStep {M j a b c : ℝ}
    (hM : 1<M) (hj : 0≤j) (hb : 0≤b) (hc : (M-1)*b<c)
    (he : (M+j)*a=c+(j+1)*b) : 0<a ∧ b<a ∧ (M-1)*a<c := by
  have d : 0 < M+j := by linarith
  have h : b<a := by
    apply (mul_lt_mul_iff_right₀ d).mp
    nlinarith
  exact ⟨lt_of_le_of_lt hb h,h,by nlinarith [mul_pos (by linarith : 0<j+1) (sub_pos.mpr h)]⟩

theorem monotoneRow {M : ℝ} (hM : 1<M) {a c : ℕ → ℝ} {w : ℕ}
    (ht : a (w+1)=0) (hc : 0<c w)
    (hd : ∀ j, j<w → c (j+1)≤c j)
    (h : ∀ j, j≤w → (M+j)*a j=c j+(j+1:ℝ)*a (j+1))
    (j : ℕ) (hj : j≤w) : 0<a j ∧ a (j+1)<a j ∧ (M-1)*a j<c j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact rowStep hM (Nat.cast_nonneg _) ht.ge (by rw [ht,mul_zero]; exact hc) (h w le_rfl)
  | of_succ j hj ih =>
    exact rowStep hM (Nat.cast_nonneg _) ih.1.le
      (lt_of_lt_of_le ih.2.2 (hd j hj)) (h j (by omega))

theorem successorBinomial (l m : ℕ) :
    (m+l+1).choose (l+1) * (l+1) = (m+l+1)*(m+l).choose l := by
  exact (Nat.add_one_mul_choose_eq (m+l) l).symm

theorem degreeBound (m v : ℕ) (hm : 2≤m) (hv : 1≤v) :
    (v-1)+(m-1) = m+v-2 ∧ (2≤v → m+(v-2) = m+v-2) := by omega

theorem tailCancellation {x B : ℝ} {w v : ℕ}
    (hx : 1<x) (h : x^(w+v) ≤ B*x^(v-1)) (hv : 1≤v) :
    x^(w+1) ≤ B := by
  rw [show w+v = w+1+(v-1) by omega, pow_add] at h
  exact (mul_le_mul_iff_left₀ (pow_pos (show 0<x by linarith) _)).mp h

theorem torsionSpecialization {K : Type*} [Field K] (m r : K) (ζ : K) (h : ζ ≠ 0)
    (s : ℕ) : (m+(-m))*r-ζ^s ≠ 0 := by
  simpa using pow_ne_zero s h

theorem vandermondeExponent {p D : ℕ} (hp : p < 8*D) :
    (2*D-1)*(p+1) ≤ 16*D^2 := by
  calc
    _ ≤ (2*D)*(8*D) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

#print axioms elimination
#print axioms rowStep
#print axioms monotoneRow
#print axioms successorBinomial
#print axioms degreeBound
#print axioms tailCancellation
#print axioms torsionSpecialization
#print axioms vandermondeExponent
end CATail
