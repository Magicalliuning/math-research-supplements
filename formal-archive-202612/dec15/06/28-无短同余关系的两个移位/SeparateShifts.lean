import Mathlib

/-!
Local calculations for the proof with two shifts. The Laurent divisibility
argument, determinant bounds and the full asymptotic result remain on paper.
-/
namespace A402459.SeparateShifts

theorem productInput {R : Type} [CommRing R] (M N Q U V : R)
    (h : 2 * N^2 = 2 * M^2 + M * Q) :
    V^2 * ((2*U) * M)^2 - (2*U)^2 * (V*N)^2 =
    Q * (-2 * U^2 * V^2 * M) := by
  linear_combination -2*U^2*V^2*h

theorem exactRelation (D L a b u v w z : ℤ)
    (h : u*(D*a-L*w)+v*(D*b-L*z)=0) :
    L ∣ (D*u)*a+(D*v)*b := by
  refine ⟨u*w+v*z, ?_⟩
  linear_combination h

theorem relationSize (D K u : ℤ) (hd : |D| ≤ K) (hu : |u| ≤ K) :
    |D*u| ≤ K^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul hd hu (abs_nonneg _) ((abs_nonneg _).trans hd)

theorem quotientTerm {R : Type} [CommRing R] (U V A : R)
    (h : U*V = 1) (m : ℕ) :
    (U-1) * (A * ∑ j ∈ Finset.range m, V^(j+1)) = A - A*V^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rw [pow_succ V m]
    linear_combination ih + (A*V^m)*h

theorem groupLift (Q T a b : ℤ) (h : Q ∣ T*(a-b)) :
    Q ∣ (Q.gcd T : ℤ) * (a-b) := by
  rw [Int.gcd_eq_gcd_ab]
  obtain ⟨k, hk⟩ := h
  refine ⟨Q.gcdA T * (a-b) + Q.gcdB T * k, ?_⟩
  linear_combination (Q.gcdB T) * hk

theorem segment (a b e m j : ℚ) (hm : m ≠ 0) :
    a-j*e = (1-j/m)*a + (j/m)*b + (j/m)*(a-b-m*e) := by
  field_simp
  ring

theorem constantCase (d k j t : ℚ) (hd : 0 < d) 
    (hj : |j| ≤ d) (ht : |t| ≤ k/d) : |j*t| ≤ k := by
  rw [abs_mul]
  exact (mul_le_mul hj ht (abs_nonneg _) hd.le).trans
    (le_of_eq (by field_simp))

theorem shiftedProduct (M N T V Q : ℤ)
    (hq : 2*N^2 = 2*M^2 + M*Q) :
    (4*V*(T*M)+T*V*Q-4*T*(V*N)) *
    (4*V*(T*M)+T*V*Q+4*T*(V*N)) = (T*V)^2*Q^2 := by
  linear_combination -8*T^2*V^2*hq

theorem positiveEndpoint (a b S : ZMod 3) (ha : a = 2*S) (hb : b = 2*S) :
    a+b-2*S = 8*S := by
  rw [ha, hb]
  exact (by decide : ∀ z : ZMod 3, 2*z+2*z-2*z=8*z) S

theorem commonPowers (g n t k L : ℕ) (hl : L=g*n)
    (hn : n ≤ g*t) (hg : g ≤ k) : L ≤ k^2*t := by
  rw [hl, sq, mul_assoc]
  gcongr
  exact hn.trans (Nat.mul_le_mul_right _ hg)

theorem eliminateSecond (L a b u v s t : ℤ)
    (h : L ∣ u*a+v*b) (k : L ∣ s*a+t*b) :
    L ∣ (u*t-s*v)*a := by
  rw [show (u*t-s*v)*a = t*(u*a+v*b)-v*(s*a+t*b) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h t) (dvd_mul_of_dvd_right k v)

theorem lcmTransfer (L a b u v : ℤ) (h : L ∣ u*a+v*b)
    (g : ℤ) (h1 : g ∣ L) (h2 : g ∣ b) : g ∣ u*a := by
  exact (dvd_add_left (dvd_mul_of_dvd_right h2 v)).mp (dvd_trans h1 h)

#print axioms eliminateSecond
#print axioms lcmTransfer
#print axioms productInput
#print axioms exactRelation
#print axioms relationSize
#print axioms quotientTerm
#print axioms groupLift
#print axioms segment
#print axioms constantCase
#print axioms shiftedProduct
#print axioms positiveEndpoint
#print axioms commonPowers
end A402459.SeparateShifts
