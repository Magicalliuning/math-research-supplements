import Mathlib

namespace E86Odd

theorem rotate_eq {G : Type*} [AddCommGroup G] (a b c d e h : G)
    (hp : a+c-(b+d)=e) : (a-b=h ↔ d-c=h-e) := by
  rw [← hp]
  constructor
  · rintro rfl
    abel
  · intro H
    have k : h = (d-c)+(a+c-(b+d)) := (eq_sub_iff_add_eq.mp H).symm
    rw [k]
    abel

theorem align_support (n t : ℕ) (hn : 3 ≤ n) (ht : t < n)
    (h₀ : t = 0 ∨ t = 1) (h₁ : (t+1)%n = 0 ∨ (t+1)%n = 1) : t=0 := by
  rw [Nat.mod_eq_of_lt (by omega : t+1 < n)] at h₁
  omega

theorem small_delta (n a b : ℕ) (hn : 3 ≤ n) (ha : a ≤ 2) (hb : b ≤ 2)
    (h : a%n = b%n) : a=b := by
  rw [Nat.mod_eq_of_lt (by omega : a < n), Nat.mod_eq_of_lt (by omega : b < n)] at h
  exact h

theorem equal_parallel (n a b c d : ℕ) (hn : 3 ≤ n)
    (h₁ : a+c ≤ 2) (h₂ : b+d ≤ 2) (h₃ : a+c+(b+d) < 4)
    (h : (a+c)%n = (b+d)%n) : a+c ≤ 1 ∧ b+d ≤ 1 := by
  have := small_delta n (a+c) (b+d) hn h₁ h₂ h
  omega

theorem totals (A B C D : ℝ) :
    (B+A-2*C)+(C+D-2*B)=(A-B)+(D-C) := by ring

theorem binary_gap (n a b c d : ℕ) (hn : 3 ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (h : (a+d)%n=(b+c)%n) :
    (a : ℤ)-b=(c : ℤ)-d := by
  have := small_delta n (a+d) (b+c) hn (by omega) (by omega) h
  omega

theorem no_two_cases (n a b c d : ℕ) (hn : 3 ≤ n)
    (h : (a+d)%n=(b+c)%n) (hab : a+b ≤ 1) (hcd : c+d ≤ 1) :
    a=0 ∨ d=0 := by
  have := binary_gap n a b c d hn (by omega) (by omega) (by omega) (by omega) h
  omega

theorem direction_pair {ι : Type*} (a b : ι → ℝ)
    (h : ∀ i j, 1 < a i → 1 < b j → False) :
    (∀ i, a i ≤ 1) ∨ (∀ j, b j ≤ 1) := by
  by_cases ha : ∀ i, a i ≤ 1
  · exact Or.inl ha
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    exact Or.inr (fun j => le_of_not_gt (h i j hi))

theorem law_gap {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f g : Ω → ℕ)
    (ha : 0 < ∑ x, P x * (f x:ℝ)) (hb : 0 < ∑ x, P x * (g x:ℝ))
    (h : ∀ x y, f x = 0 ∨ g y = 0) : False := by
  by_cases hf : ∀ x, f x = 0
  · simp [hf] at ha
  · push Not at hf
    obtain ⟨x,hx⟩ := hf
    have hg : ∀ y, g y = 0 := fun y => (h x y).resolve_left hx
    simp [hg] at hb

theorem upper_bound (x y : ℕ → ℝ) (m : ℕ) (h₀ : 0 ≤ x 0) (hm : x m ≤ 1)
    (h : ∀ i < m, y i+x i ≤ 1) :
    ∑ i ∈ Finset.range m, (y i+x (i+1)-1) ≤ 1 := by
  have h₁ : ∑ i ∈ Finset.range m, (y i+x (i+1)-1) ≤
      ∑ i ∈ Finset.range m, (x (i+1)-x i) :=
    Finset.sum_le_sum (fun i hi => by linarith [h i (Finset.mem_range.mp hi)])
  rw [Finset.sum_range_sub] at h₁
  linarith

theorem mod_cut (k j a b : ℕ) (h : j < a ∨ k-j < b) :
    j ≤ a+b-1 ∨ k-j ≤ a+b-1 := by omega

theorem primer (z : ℝ) (h : z*(1-z)=0) : z=0 ∨ z=1 := by
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith)

end E86Odd

#print axioms E86Odd.rotate_eq
#print axioms E86Odd.align_support
#print axioms E86Odd.small_delta
#print axioms E86Odd.equal_parallel
#print axioms E86Odd.totals
#print axioms E86Odd.binary_gap
#print axioms E86Odd.no_two_cases
#print axioms E86Odd.direction_pair
#print axioms E86Odd.law_gap
#print axioms E86Odd.upper_bound
#print axioms E86Odd.mod_cut
#print axioms E86Odd.primer
