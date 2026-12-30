import Mathlib

namespace E86Common

theorem cost_slack (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    δ+δ^2+2*(δ/16) ≤ 2*δ-6*(δ/16) := by nlinarith

theorem cap (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    0 ≤ 2*δ-5*(δ/16) ∧ 2*δ-5*(δ/16) ≤ 1 := by constructor <;> linarith

theorem separation (q u s f : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (havg : u+3*f ≤ s) (h : s ≤ (1-q)*u+q) : 3*f ≤ q := by
  nlinarith [mul_nonneg hq hu]

theorem caught (p C f : ℝ) (hc : 0 < C) (h : 3*f ≤ C*p) :
    3*f/C ≤ p := (div_le_iff₀ hc).2 (by linarith)

theorem pair_count (M : ℕ) (hm : 2 ≤ M) :
    M.choose 2 * 2^(M-2) * 4 = M.choose 2 * 2^M := by
  rw [mul_assoc, show (4:ℕ) = 2^2 from rfl, ← pow_add, Nat.sub_add_cancel hm]

theorem mass_one (a b p k t : ℝ) (ha : 1+a ≤ 2*(1-p))
    (hb : 1+b ≤ 2*(1-p)) (hk : k ≤ p) (ht : t < k)
    (h : 2*t < max (1+a) (1+b)) : t < p ∧ t < 1-p := by
  rcases lt_max_iff.mp h with h|h <;> constructor <;> linarith

theorem mass_three (W p δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (ha : 2+δ/8 < W) (hb : W < 3-δ^2/128)
    (hp : 3*p ≤ W) (hp' : W ≤ 2+p) :
    δ^2/384 < p ∧ δ^2/384 < 1-p := by constructor <;> nlinarith

theorem power_tangent (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hy
    have g := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
      (pow_nonneg hx n)) (sq_nonneg (y-x))
    simp only [pow_succ] at h ⊢
    linarith

theorem avg_power {ι : Type*} (I : Finset ι) (u w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hw1 : ∑ i ∈ I, w i = 1) (n : ℕ) :
    (∑ i ∈ I, w i*u i)^n ≤ ∑ i ∈ I, w i*(u i)^n := by
  cases n with
  | zero => simp [hw1]
  | succ n =>
    let x := ∑ i ∈ I, w i*u i
    have hx : 0 ≤ x :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hu i hi)
    let c := ((n:ℝ)+1)*x^n
    calc
      x^(n+1) = ∑ i ∈ I, (c*(w i*u i)+(x^(n+1)-c*x)*w i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
        change x^(n+1) = c*x+(x^(n+1)-c*x)*1
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_le_mul_of_nonneg_left (power_tangent n x (u i) hx (hu i hi)) (hw i hi)
        dsimp [c]
        linarith

theorem same_steps {X : Type*} [Fintype X] (A B : Equiv.Perm X)
    (ha : ∀ x, A (A x) = x) (F : X → ℝ) :
    (∑ x : X, F x * F (B (A x))) = ∑ x : X, F (A x)*F (B x) := by
  simpa only [ha] using (Equiv.sum_comp A (fun x => F x * F (B (A x)))).symm

theorem square_moment {X ι : Type*} [Fintype X] (I : Finset ι)
    (A : ι → Equiv.Perm X) (ha : ∀ i x, A i (A i x) = x) (F : X → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ x : X, F x*F (A j (A i x))) =
      ∑ x : X, (∑ i ∈ I, F (A i x))^2 := by
  simp_rw [same_steps _ _ (ha _) F]
  simp_rw [show ∀ i, (∑ j ∈ I, ∑ x : X, F (A i x)*F (A j x)) =
    ∑ x : X, ∑ j ∈ I, F (A i x)*F (A j x) from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

theorem common_neighbors (z a b : ℝ) (r : ℕ) (hz : 0 ≤ z)
    (ha : z^r ≤ a) (hb : a^r ≤ b) : z^(r^2) ≤ b := by
  rw [sq, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hz r) ha r).trans hb

theorem recurrence (a : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d) (h0 : d ≤ a 0)
    (h : ∀ k, (a k)^2 ≤ a (k+1)) (k : ℕ) : d^(2^k) ≤ a k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hd _) ih 2).trans (h k)

theorem alternating (b : Bool) : ¬ (b = true ∧ (!b) = true) := by
  cases b <;> decide

theorem bipartite_cut (a b c : Bool) : ¬(a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  revert a b c
  decide

end E86Common

#print axioms E86Common.cost_slack
#print axioms E86Common.cap
#print axioms E86Common.separation
#print axioms E86Common.caught
#print axioms E86Common.pair_count
#print axioms E86Common.mass_one
#print axioms E86Common.mass_three
#print axioms E86Common.power_tangent
#print axioms E86Common.avg_power
#print axioms E86Common.same_steps
#print axioms E86Common.square_moment
#print axioms E86Common.common_neighbors
#print axioms E86Common.recurrence
#print axioms E86Common.alternating
#print axioms E86Common.bipartite_cut
