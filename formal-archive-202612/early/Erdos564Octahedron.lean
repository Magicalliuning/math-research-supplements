import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

namespace Erdos564Octahedron

open Finset
open scoped BigOperators

variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z]

private theorem weighted_square (u g : X → ℚ) (hu : ∀ x, u x ^ 2 ≤ 1) :
    (𝔼 x, u x * g x)^2 ≤ 𝔼 x, (g x)^2 := by
  have h : (𝔼 x, u x ^ 2) ≤ 1 := by
    simpa using (expect_le_expect (s := univ) (g := fun _ => (1 : ℚ)) (fun x _ => hu x))
  exact (expect_mul_sq_le_sq_mul_sq univ u g).trans <|
    mul_le_of_le_one_left (expect_nonneg fun x _ => sq_nonneg (g x)) h

private theorem square_mean (g : X → ℚ) : (𝔼 x, g x)^2 ≤ 𝔼 x, g x ^ 2 := by
  simpa using weighted_square (fun _ => 1) g (by simp)

private theorem fourth_mean (g : X → ℚ) : (𝔼 x, g x)^4 ≤ 𝔼 x, g x ^ 4 := by
  calc
    _ = ((𝔼 x, g x)^2)^2 := by ring
    _ ≤ (𝔼 x, g x ^ 2)^2 := pow_le_pow_left₀ (sq_nonneg _) (square_mean g) _
    _ ≤ 𝔼 x, (g x ^ 2)^2 := square_mean (fun x => g x ^ 2)
    _ = _ := expect_congr rfl fun x _ => by ring

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
private theorem swap_to_front (g : X → Y → Z → ℚ) :
    (𝔼 x, 𝔼 y, 𝔼 z, g x y z) = 𝔼 y, 𝔼 z, 𝔼 x, g x y z := by
  rw [expect_comm univ univ (fun x y => 𝔼 z, g x y z)]
  exact expect_congr rfl fun y _ => expect_comm univ univ (fun x z => g x y z)

/-- Four signed matrix entries form the rectangle controlling every cut. -/
private theorem rectangle (u : Y → ℚ) (v : Z → ℚ) (h : Y → Z → ℚ)
    (hu : ∀ y, u y ^ 2 ≤ 1) (hv : ∀ z, v z ^ 2 ≤ 1) :
    (𝔼 y, u y * (𝔼 z, v z * h y z))^4 ≤
      𝔼 z, 𝔼 t, (𝔼 y, h y z * h y t)^2 := by
  let g := fun z t => 𝔼 y, h y z * h y t
  have hs : (𝔼 y, u y * (𝔼 z, v z * h y z))^2 ≤
      𝔼 z, v z * (𝔼 t, v t * g z t) := by
    refine (weighted_square u _ hu).trans_eq ?_
    simp_rw [sq, Fintype.expect_mul_expect]
    rw [swap_to_front (fun y z t => (v z * h y z) * (v t * h y t))]
    simp only [g, mul_expect]
    apply expect_congr rfl
    intro z _
    apply expect_congr rfl
    intro t _
    apply expect_congr rfl
    intro y _
    ring
  calc
    _ = ((𝔼 y, u y * (𝔼 z, v z * h y z))^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hs 2
    _ ≤ _ := (weighted_square v _ hv).trans <|
      expect_le_expect fun z _ => weighted_square v (g z) hv

/-- Three bipartite test functions are controlled by the signed octahedron.
Its last pair of vertices is written as the square of a conditional mean. -/
theorem triad_eighth (f : X → Y → Z → ℚ) (u : X → Y → ℚ)
    (v : X → Z → ℚ) (w : Y → Z → ℚ)
    (hu : ∀ x y, (u x y)^2 ≤ 1) (hv : ∀ x z, (v x z)^2 ≤ 1)
    (hw : ∀ y z, (w y z)^2 ≤ 1) :
    (𝔼 y, 𝔼 z, w y z * (𝔼 x, u x y * v x z * f x y z))^8 ≤
      𝔼 x, 𝔼 t, 𝔼 z, 𝔼 b, (𝔼 y, (f x y z * f t y z) * (f x y b * f t y b))^2 := by
  let g := fun x t => 𝔼 y, (u x y * u t y) *
    (𝔼 z, (v x z * v t z) * (f x y z * f t y z))
  have hs : (𝔼 y, 𝔼 z, w y z * (𝔼 x, u x y * v x z * f x y z))^2 ≤ 𝔼 x, 𝔼 t, g x t := by
    refine (square_mean _).trans ((expect_le_expect fun y _ =>
      weighted_square (w y) (fun z => 𝔼 x, u x y * v x z * f x y z) (hw y)).trans_eq ?_)
    simp_rw [sq, Fintype.expect_mul_expect]
    conv_lhs =>
      enter [2, y]
      rw [swap_to_front (fun z x t => (u x y * v x z * f x y z) * (u t y * v t z * f t y z))]
    rw [swap_to_front (fun y x t => 𝔼 z,
      (u x y * v x z * f x y z) * (u t y * v t z * f t y z))]
    simp only [g, mul_expect]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro t _
    apply expect_congr rfl
    intro y _
    apply expect_congr rfl
    intro z _
    ring
  have prodBound {a b : ℚ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) : (a*b)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg b) ha).trans hb
  calc
    _ = ((𝔼 y, 𝔼 z, w y z * (𝔼 x, u x y * v x z * f x y z))^2)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hs 4
    _ ≤ _ := fourth_mean _
    _ ≤ _ := expect_le_expect fun x _ => fourth_mean (g x)
    _ ≤ _ := expect_le_expect fun x _ => expect_le_expect fun t _ =>
      rectangle _ _ _ (fun y => prodBound (hu x y) (hu t y))
        (fun z => prodBound (hv x z) (hv t z))

/-- A deletion compares patterns with the same sampling baseline. The count
controlling the error may belong to a smaller set of variables and have a
different baseline. -/
theorem count_error {I : Type*} (edges : I → ℕ) (count baseline : I → ℚ) (u : ℚ)
    (hu : 0 ≤ u) (hp : ∀ i, baseline i ≤ 1)
    (hzero : ∀ i, edges i = 0 → count i = baseline i)
    (hstep : ∀ i, 0 < edges i → ∃ j l,
      edges j + 1 = edges i ∧ edges l < edges i ∧ baseline j = baseline i ∧
      |count i - count j| ≤ u * count l) (i : I) :
    |count i - baseline i| ≤ (1 + u)^(edges i) - 1 := by
  suffices allCounts : ∀ n j, edges j = n → |count j - baseline j| ≤ (1+u)^n-1 from
    allCounts (edges i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    cases n with
    | zero => simp [hzero x hx]
    | succ m =>
      obtain ⟨y, z, hy, hz, hb, hxy⟩ := hstep x (by omega)
      have hy' : edges y = m := by omega
      have hY := ih m (by omega) y hy'
      have hZ := ih (edges z) (by omega) z rfl
      have hpower : (1+u)^(edges z) ≤ (1+u)^m :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hZ' : count z ≤ (1+u)^m := by
        linarith [le_abs_self (count z - baseline z), hp z]
      calc
        _ ≤ |count x - count y| + |count y - baseline x| := abs_sub_le .. 
        _ ≤ u * (1+u)^m + ((1+u)^m-1) :=
          add_le_add (hxy.trans (mul_le_mul_of_nonneg_left hZ' hu)) (hb ▸ hY)
        _ = _ := by rw [pow_succ]; ring

theorem signed_offdiag {V : Type*} [DecidableEq V] (s : Finset V) (f : V → ℤ)
    (hf : ∀ x ∈ s, f x ^ 2 = 1) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, f x * f y) = (∑ x ∈ s, f x)^2 - s.card := by
  have h (x) (hx : x ∈ s) :
      (∑ y ∈ s.erase x, f x * f y) = f x * (∑ y ∈ s, f y) - 1 := by
    have he := Finset.sum_erase_add (s := s) (fun y => f x * f y) hx
    rw [← sq, hf x hx] at he
    rw [Finset.mul_sum]
    linarith
  simp_rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [sq]

theorem trace_argument {K : Type*} [Field K] (x u y v z w : K) :
    x*y*z + x*y*w + x*v*z + x*v*w + u*y*z + u*y*w + u*v*z + u*v*w =
      (x+u)*(y+v)*(z+w) := by ring

end Erdos564Octahedron
