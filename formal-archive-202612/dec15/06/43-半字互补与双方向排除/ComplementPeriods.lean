import Mathlib

/-! Local verification of the complementary half-word obstruction. -/
namespace A402459.ComplementPeriods

theorem paired_digits (d e : ℕ) (hd : d ≤ 1) (he : e ≤ 1) :
    d+1-e ≤ 2 ∧ d+e ≤ 2 ∧ (d+1-e = 1 ↔ d+e ≠ 1) := by omega

theorem periodic_extension {α : Type*} (f g : ℕ → α) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ i, f (i+p)=f i) (hg : ∀ i, g (i+q)=g i)
    (init : ∀ i, i < p+q → f i=g i) (i : ℕ) : f i=g i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < p+q
    · exact init i hi
    let j := i-(p+q)
    have eq : i=j+q+p := by dsimp [j]; omega
    have e₁ := ih (j+q) (by omega)
    have e₂ := ih j (by omega)
    have e₃ := ih (j+p) (by omega)
    calc
      f i = f (j+q) := by rw [eq,hf]
      _ = g (j+q) := e₁
      _ = g j := hg j
      _ = f j := e₂.symm
      _ = f (j+p) := (hf j).symm
      _ = g (j+p) := e₃
      _ = g i := by rw [eq,show j+q+p=j+p+q by omega,hg]

theorem incompatible_periods (f g : ℕ → ℕ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ i, f (i+p)=f i) (hg : ∀ i, g (i+q)=g i)
    (init : ∀ i, i < p+q → (f i = 1 ↔ g i ≠ 1))
    (hb : ∀ i, f i ≤ 2 ∧ g i ≤ 2)
    (last : ∀ i, p ∣ i+1 → q ∣ i+1 → (f i + g i)%3 = 2) : False := by
  let i := p*q-1
  have e : i+1=p*q := Nat.sub_add_cancel (by exact Nat.mul_pos hp hq)
  have hz := last i (by rw [e]; exact dvd_mul_right _ _) (by rw [e]; exact dvd_mul_left _ _)
  have hi : (f i = 1) = (g i ≠ 1) :=
    periodic_extension (fun t => f t = 1) (fun t => g t ≠ 1) p q hp hq
      (fun t => by rw [hf]) (fun t => by rw [hg]) (fun t ht => propext (init t ht)) i
  have h := Iff.of_eq hi
  have ht := hb i
  omega

theorem boundary_one (M n d : ℕ) (hm : 0 < M) (hd : 0 < d)
    (h : n < M*d) (hl : M*d < n+d) : n/d=M-1 := by
  have hh : n/d < M := (Nat.div_lt_iff_lt_mul hd).mpr h
  have hj : (M-1) * d ≤ n := by
    rw [Nat.sub_mul,one_mul]
    omega
  have hk := (Nat.le_div_iff_mul_le hd).mpr hj
  omega

theorem rounding_interior (a b U P r t : ℤ) (hr : 0 < r) (ht : 0 < t)
    (hu₁ : a*r+1 ≤ U) (hu₂ : U+1 ≤ (a+1)*r)
    (hp₁ : b*t ≤ P) (hp₂ : P < (b+1)*t)
    (he : |U*t-P*r| < t) : a=b := by
  obtain ⟨hl,hh⟩ := abs_lt.mp he
  rcases lt_trichotomy a b with h | h | h
  · have h₁ : U+1 ≤ b*r := le_trans hu₂ (mul_le_mul_of_nonneg_right (by omega) hr.le)
    nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le,mul_le_mul_of_nonneg_right hp₁ hr.le]
  · exact h
  · have h₁ : P ≤ a*t := le_trans hp₂.le (mul_le_mul_of_nonneg_right (by omega) ht.le)
    nlinarith [mul_le_mul_of_nonneg_right h₁ hr.le,mul_le_mul_of_nonneg_right hu₁ ht.le]

theorem seam_square (T c b σ W H C w : ℚ)
    (hσ : σ^2=1) (hd : b^2-c^2=1/2) (hT : T ≠ 0)
    (hm : (T*c+σ*b)^2=T*H+C) (hc : C=(T-1)/2-W)
    (hw : T*w=W+1+c^2) : T*c^2=H+1/2-w-2*σ*c*b := by
  apply mul_left_cancel₀ hT
  linear_combination hm - b^2*hσ - hd + hc + hw

theorem seam_sum (T z w H W ε : ℚ) (hw : T*w=W+1+z) (hz : T*z=H+ε) :
    T*(z+w)-(H+W)=ε+1+z := by linear_combination hz+hw

theorem seam_difference (T z w H W C ε : ℚ) (hw : T*w=W+1+z) (hz : T*z=H+ε)
    (hc : C=(T-1)/2-W) :
    T*(z-w+1/2)-(H+C)=ε-1-z+1/2 := by linear_combination hz-hw-hc

theorem sum_mod_three (z w : ZMod 3) (h : z=1) :
    (z+w)+(z-w+1/2)=1 := by
  rw [h]
  have h' : (1:ZMod 3)/2=2 := by
    apply (div_eq_iff (show (2:ZMod 3) ≠ 0 by decide)).mpr
    decide
  rw [h']
  have hh : (1:ZMod 3)+1+2=1 := by decide
  linear_combination hh

theorem last_digit (u v : ZMod 3) (h : u+v=1) :
    (-u)+(-v)=2 := by
  rw [← neg_add,h]
  decide

theorem signs (T w z W : ℚ) (h : T*w=W+1+z) :
    z+w=(T+1)*w-(W+1) ∧ z-w+1/2=(T-1)*w-(W+1)+1/2 := by
  constructor <;> linear_combination -h

theorem split_overlap (d t u a b r : ℕ) (hd : min d t ≤ a)
    (h : 2*d ≤ r+a+b) (h₁ : 2*d ≤ r+min a b+t+u) :
    2*d-min (2*d) u ≤ 2*(r+min a b)+a := by omega

theorem two_signs (d t u : ℕ) (h : d ≤ t+u) :
    d ≤ min d t + min d u := by omega

theorem multiple_eight (x : ℤ) (h : 2 ∣ x-1) :
    8 ∣ 1+x+x^2+x^3+x^4+x^5+x^6+x^7 := by
  obtain ⟨m,hm⟩ := h
  have hx : x=2*m+1 := by linarith
  rw [hx]
  refine ⟨16*m^7+64*m^6+112*m^5+112*m^4+70*m^3+28*m^2+7*m+1,?_⟩
  ring

#print axioms paired_digits
#print axioms periodic_extension
#print axioms incompatible_periods
#print axioms boundary_one
#print axioms rounding_interior
#print axioms seam_square
#print axioms seam_sum
#print axioms seam_difference
#print axioms sum_mod_three
#print axioms last_digit
#print axioms signs
#print axioms split_overlap
#print axioms two_signs
#print axioms multiple_eight
end A402459.ComplementPeriods
