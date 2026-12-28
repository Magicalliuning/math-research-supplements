import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-! The finite cube-density inequality for a nonnegative function on a finite
abelian group. For an indicator, `density k f` is the average product of f on
the vertices of an ordered affine k-cube, including degenerate cubes. -/
namespace Erdos564AffineCubes
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [AddCommGroup V]

/-- Each further direction replaces a vertex weight by the product of the
weights at its two children. The direction and the initial vertex are uniform. -/
def density : ℕ → (V → ℚ) → ℚ
  | 0, f => 𝔼 x, f x
  | k+1, f => 𝔼 h, density k (fun x => f x * f (x+h))

private theorem expect_pow_two {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℚ)
    (hf : ∀ x, 0 ≤ f x) (k : ℕ) : (𝔼 x, f x)^(2^k) ≤ 𝔼 x, (f x)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 2 k]
    simp only [pow_mul]
    calc
      _ ≤ (𝔼 x, f x ^ (2^k))^2 := pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun x _ => hf x)) _) ih 2
      _ ≤ _ := by simpa using (expect_mul_sq_le_sq_mul_sq univ (fun x => f x ^ (2^k)) (fun _ => (1 : ℚ)))

private theorem correlation_mean (f : V → ℚ) :
    (𝔼 h, 𝔼 x, f x * f (x+h)) = (𝔼 x, f x)^2 := by
  rw [expect_comm, sq, Fintype.expect_mul_expect f f]
  apply Finset.expect_congr rfl
  intro x _
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y => f x * f y)

theorem density_lower_bound (f : V → ℚ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (𝔼 x, f x)^(2^k) ≤ density k f := by
  induction k generalizing f with
  | zero => simp [density]
  | succ k ih =>
    let C := fun h => 𝔼 x, f x * f (x+h)
    have hC (h : V) : 0 ≤ C h := expect_nonneg fun x _ => mul_nonneg (hf x) (hf _)
    calc
      _ = (𝔼 h, C h)^(2^k) := by
        rw [show (𝔼 h, C h) = _ from correlation_mean f, ← pow_mul, pow_succ, Nat.mul_comm (2^k)]
      _ ≤ 𝔼 h, (C h)^(2^k) := expect_pow_two C hC k
      _ ≤ _ := expect_le_expect fun h _ => ih _ (fun x => mul_nonneg (hf x) (hf (x+h)))

/-- Ordered k-cubes, with the step directions followed recursively by the anchor. -/
abbrev Frame (V : Type*) : ℕ → Type _
  | 0 => V
  | k+1 => V × Frame V k

@[instance_reducible] private def frameFintype : (k : ℕ) → Fintype (Frame V k)
  | 0 => (inferInstance : Fintype V)
  | k+1 => letI : Fintype (Frame V k) := frameFintype k; (inferInstance : Fintype (V × Frame V k))

instance {k : ℕ} : Fintype (Frame V k) := frameFintype k

/-- All vertices of the frame lie in the specified set. -/
def good : (k : ℕ) → Frame V k → Set V → Prop
  | 0, x, A => x ∈ A
  | k+1, (h,t), A => good k t {x | x ∈ A ∧ x+h ∈ A}

omit [AddCommGroup V] in
theorem frame_card (k : ℕ) : Fintype.card (Frame V k) = (Fintype.card V)^(k+1) := by
  induction k with
  | zero => change Fintype.card V = (Fintype.card V)^1; rw [pow_one]
  | succ k ih =>
    change Fintype.card (V × Frame V k) = _
    rw [Fintype.card_prod, ih, pow_succ _ (k+1), Nat.mul_comm]

/-- The recursively averaged density is exactly the proportion of good frames. -/
theorem density_eq_proportion (k : ℕ) (A : Set V) :
    density k (A.indicator (fun _ => (1 : ℚ))) =
      𝔼 t : Frame V k, ({t : Frame V k | good k t A} : Set (Frame V k)).indicator (fun _ => (1 : ℚ)) t := by
  classical
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [density]
    have h (v : V) : (fun x => A.indicator (fun _ => (1 : ℚ)) x * A.indicator (fun _ => (1 : ℚ)) (x+v)) =
        ({x | x ∈ A ∧ x+v ∈ A} : Set V).indicator (fun _ => (1 : ℚ)) := by
      funext x; by_cases hx : x ∈ A <;> by_cases hy : x+v ∈ A <;> simp [Set.indicator,hx,hy]
    simp_rw [h, ih]
    simp only [Fintype.expect_eq_sum_div_card]
    change _ = (∑ t : V × Frame V k, ({t : V × Frame V k | good (k+1) t A} : Set (V × Frame V k)).indicator (fun _ => (1 : ℚ)) t) / (Fintype.card (V × Frame V k) : ℚ)
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]
    rfl

/-- Fraction of ordered affine cubes lying inside A, expressed as a cardinal ratio. -/
theorem cube_count_bound (k : ℕ) (A : Finset V) :
    ((A.card : ℚ) / Fintype.card V)^(2^k) ≤
      (({t : Frame V k | good k t (A : Set V)}.toFinite.toFinset.card : ℕ) : ℚ) /
      (Fintype.card V : ℚ)^(k+1) := by
  classical
  let T := ({t : Frame V k | good k t (A : Set V)} : Set (Frame V k)).toFinite.toFinset
  have h := density_lower_bound ((A : Set V).indicator (fun _ => (1 : ℚ)))
    (fun x => by by_cases hx : x ∈ A <;> simp [Set.indicator,hx]) k
  rw [density_eq_proportion] at h
  have ht : (T : Set (Frame V k)) = {t | good k t (A : Set V)} := by ext t; simp [T]
  rw [← ht] at h
  simp only [Fintype.expect_eq_sum_div_card, Set.indicator_apply] at h
  simpa [T, frame_card] using h

end Erdos564AffineCubes
