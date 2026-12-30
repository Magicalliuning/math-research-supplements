import Mathlib.Tactic
namespace Erdos564OnlineStable

/-- Descent before projection, after absorbing the chosen sign in c. -/
theorem correction (D P e m c n : ℝ) (he : 0 < e) (hm : 0 < m)
    (gap : e ≤ c) (norm : n ≤ m)
    (proj : P ≤ D - 2*(e/m)*c + (e/m)^2*n) :
    P + e^2/m ≤ D := by
  have h1 := mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*(e/m) by positivity)
  have h2 := mul_le_mul_of_nonneg_left norm (sq_nonneg (e/m))
  have hi : 2*(e/m)*e - (e/m)^2*m = e^2/m := by
    field_simp
    ring
  linarith

/-- A finite correction schedule suffices. -/
theorem count {n : ℕ} (E : ℕ → ℝ) (b : ℕ → ℝ) (cost : ℝ)
    (step : ∀ i < n, E (i+1) + b i * cost ≤ E i)
    (last : 0 ≤ E n) : (∑ i ∈ Finset.range n, b i) * cost ≤ E 0 := by
  have h : E n + (∑ i ∈ Finset.range n, b i) * cost ≤ E 0 := by
    clear last
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := step k (by omega)
      have hp := ih (fun i hi => step i (by omega))
      rw [Finset.sum_range_succ, add_mul]
      linarith
  linarith

/-- Weighted scores are charged before the rules are updated. -/
theorem update {I : Type*} (S : Finset I) (w g : I → ℝ) (p : ℝ)
    (score : (∑ i ∈ S, w i * g i) ≤ (∑ i ∈ S, w i) * (p / 16)) :
    (∑ i ∈ S, w i * (1 + g i)) ≤ (∑ i ∈ S, w i) * (1 + p/16) := by
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  exact add_le_add le_rfl score

/-- No extra freedom in one-old two-new triples once stability is imposed. -/
theorem inside {X : Type*} (F : X → X → X → Bool)
    (G : X → X → Bool) (W : X → Bool) (A Y : Set X)
    (before : X → X → Prop)
    (stable : ∀ x ∈ A, ∀ y ∈ Y, ∀ z ∈ Y, before y z → F x y z = G x y)
    (label : ∀ x ∈ A, ∀ y ∈ Y, G x y = W x) :
    ∀ x ∈ A, ∀ y ∈ Y, ∀ z ∈ Y, before y z → F x y z = W x := by
  intro x hx y hy z hz h
  exact (stable x hx y hy z hz h).trans (label x hx y hy)

#print axioms correction
#print axioms count
#print axioms update
#print axioms inside
end Erdos564OnlineStable
