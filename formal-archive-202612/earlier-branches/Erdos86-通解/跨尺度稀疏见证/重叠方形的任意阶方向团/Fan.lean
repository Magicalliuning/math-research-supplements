import Mathlib.Tactic

/- An abstract two-sided common-neighbor recursion. States may be laws
   on finite sets, so that the hypotheses only use first moments. -/
namespace E86Fan
noncomputable section

def iter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => fun x => iter f n (iter f n x / 2)

theorem increasing (f : ℝ → ℝ) (hf : Monotone f) (n : ℕ) :
    Monotone (iter f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x y h
    exact ih (div_le_div_of_nonneg_right (ih h) (by norm_num : (0:ℝ) ≤ 2))

theorem bounded (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ x)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ iter f n x ∧ iter f n x ≤ x := by
  induction n generalizing x with
  | zero => exact hf x hx
  | succ n ih =>
    obtain ⟨a,b⟩ := ih x hx
    obtain ⟨c,d⟩ := ih (iter f n x / 2) (by linarith)
    exact ⟨c, d.trans (by linarith)⟩

theorem positive (f : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x)
    (n : ℕ) (x : ℝ) (hx : 0 < x) : 0 < iter f n x := by
  induction n generalizing x with
  | zero => exact hf x hx
  | succ n ih => exact ih _ (half_pos (ih x hx))

theorem step (f : ℝ → ℝ) (hf : Monotone f)
    (h : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ x)
    (n : ℕ) (u a b v c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (h₁ : iter f n u ≤ a+b) (h₂ : a ≤ v) (h₃ : iter f n v ≤ c+b) :
    iter f (n+1) u ≤ c+b := by
  rw [iter]
  by_cases hb : iter f n u / 2 ≤ b
  · have z := (bounded f h n u hu).1
    exact ((bounded f h n _ (div_nonneg z (by norm_num : (0:ℝ) ≤ 2))).2.trans hb).trans (by linarith)
  · exact (increasing f hf n (show iter f n u / 2 ≤ v by linarith)).trans h₃

/-- Index zero means a pair of directions. L and R take a random
    common-neighbor restriction at just one parity. -/
theorem two_sided {S : Type*} (D : S → ℝ) (A B : ℕ → S → ℝ) (L R : S → S)
    (d0 : ∀ x, 0 ≤ D x) (a0 : ∀ i x, 0 ≤ A i x) (b0 : ∀ i x, 0 ≤ B i x)
    (ad : ∀ i x, A i x ≤ D (L x)) (bd : ∀ j x, B j x ≤ D (R x))
    (al : ∀ i x, A i (L x) = A (i+1) x) (br : ∀ j x, B j (R x) = B (j+1) x)
    (ar : ∀ i x, A i (R x) ≤ A i x) (bl : ∀ j x, B j (L x) ≤ B j x)
    (f : ℝ → ℝ) (hf : Monotone f) (h : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ x)
    (base : ∀ x, f (D x) ≤ A 0 x + B 0 x)
    (i j : ℕ) (x : S) : iter f (i+j) (D x) ≤ A i x + B j x := by
  induction i generalizing x with
  | zero =>
    rw [zero_add]
    induction j generalizing x with
    | zero => exact base x
    | succ j ih =>
      rw [add_comm (A 0 x)]
      apply step f hf h j (D x) (B j x) (A 0 x) (D (R x)) (B (j+1) x)
        (d0 x) (b0 _ _) (by simpa only [add_comm (B j x)] using ih x) (bd _ _)
      have t := ih (R x)
      rw [br] at t
      linarith [ar 0 x]
  | succ i ih =>
    rw [Nat.succ_add]
    apply step f hf h (i+j) (D x) (A i x) (B j x) (D (L x)) (A (i+1) x)
      (d0 x) (a0 _ _) (ih x) (ad _ _)
    have t := ih (L x)
    rw [al] at t
    exact t.trans (add_le_add le_rfl (bl _ _))

theorem charge (u w a b L g : ℝ) (hL : 0 < L)
    (h : u/2 ≤ g + L*(w/2+(a+b)/8)) :
    4*(u-2*g)/L-4*w ≤ a+b := by
  rw [sub_le_iff_le_add, div_le_iff₀ hL]
  linarith

theorem rooted (u c v z : ℝ) (hc : c ≤ v) (h : v ≤ 2*z*u)
    (hu : u ≤ 1) (hz : 0 ≤ z) : c ≤ 2*z := by
  exact (hc.trans h).trans (mul_le_of_le_one_right (by linarith) hu)

theorem no_opposite (x : Bool) (a b c d : Prop)
    (ha : a → x = true) (hb : b → x = false)
    (hc : c → x = true) (hd : d → x = false) :
    ¬ (a ∧ b) ∧ ¬ (c ∧ d) := by
  constructor
  · rintro ⟨p,q⟩
    exact Bool.noConfusion ((ha p).symm.trans (hb q))
  · rintro ⟨p,q⟩
    exact Bool.noConfusion ((hc p).symm.trans (hd q))

end
end E86Fan

#print axioms E86Fan.increasing
#print axioms E86Fan.bounded
#print axioms E86Fan.positive
#print axioms E86Fan.step
#print axioms E86Fan.two_sided
#print axioms E86Fan.charge
#print axioms E86Fan.rooted
#print axioms E86Fan.no_opposite
