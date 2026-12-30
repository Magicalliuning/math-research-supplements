import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A positive-coefficient cubic comparison for the first eight
order statistics. Finite coefficient checks use kernel reduction.
The first part of the argument applies to any finite family. -/
noncomputable section
namespace Qutrit.Ranges
variable {ι : Type*} [Fintype ι]

def lin (g a : ι → ℝ) := ∑ i, g i * a i
def bil (g : ι → ℝ) (a : ι → ι → ℝ) := ∑ i, ∑ j, g i*g j*a i j
def cub (g : ι → ℝ) (a : ι → ι → ι → ℝ) := ∑ i, ∑ j, ∑ k, g i*g j*g k*a i j k

def cyclic (a : ι → ι → ι → ℝ) (i j k : ι) := a i j k + a j k i + a k i j

theorem pair_product (g a b : ι → ℝ) :
    bil g (fun i j => a i*b j) = lin g a * lin g b := by
  unfold bil lin
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tri_product (g a : ι → ℝ) (b : ι → ι → ℝ) :
    cub g (fun i j k => a i*b j k) = lin g a * bil g b := by
  unfold cub lin bil
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rotate (g : ι → ℝ) (a : ι → ι → ι → ℝ) :
    cub g (fun i j k => a j k i) = cub g a := by
  unfold cub
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_cyclic (g : ι → ℝ) (a : ι → ι → ι → ℝ) :
    cub g (cyclic a) = 3 * cub g a := by
  have he : cub g (cyclic a) =
      cub g a + cub g (fun i j k => a j k i) + cub g (fun i j k => a k i j) := by
    simp only [cub,cyclic,mul_add,Finset.sum_add_distrib]
  have h := rotate g (fun i j k => a j k i)
  rw [he,h,rotate g a]
  ring

theorem average_cubic {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    {a b : ι → ι → ι → ℝ} (h : ∀ i j k, cyclic a i j k ≤ cyclic b i j k) :
    cub g a ≤ cub g b := by
  have he : cub g (cyclic a) ≤ cub g (cyclic b) := by
    unfold cub
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left (h i j k) (mul_nonneg (mul_nonneg (hg i) (hg j)) (hg k))
  rw [sum_cyclic,sum_cyclic] at he
  linarith only [he]

def weight (i : Fin 8) : ℕ := i.val+1
def side (i : Fin 8) : ℕ := (if 3 ≤ i.val then 1 else 0) + (if 5 ≤ i.val then 1 else 0)
def span1 (i : Fin 8) : ℕ := if i.val < 7 then 1 else 0
def span2 (i : Fin 8) : ℕ := if 1 ≤ i.val ∧ i.val < 6 then 1 else 0
def overlapN (i j : Fin 8) : ℕ := min (weight i) (weight j)
def bothN (i j : Fin 8) : ℕ := span1 i*span1 j + span2 i*span2 j
def lhsN (i j k : Fin 8) : ℕ := 8*side i*overlapN j k
def rhsN (i j k : Fin 8) : ℕ :=
  2*weight i*bothN j k + side i*(weight j*weight k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked : ∀ i j k : Fin 8,
    lhsN i j k + lhsN j k i + lhsN k i j ≤ rhsN i j k + rhsN j k i + rhsN k i j := by
  decide +kernel

def lift (a : Fin 8 → ℕ) (i : Fin 8) : ℝ := a i
def wSum (g : Fin 8 → ℝ) := lin g (lift weight)
def second (g : Fin 8 → ℝ) := bil g (fun i j => (overlapN i j : ℝ))
def radii (g : Fin 8 → ℝ) := lin g (lift span1)^2 + lin g (lift span2)^2

theorem cubic_layer {g : Fin 8 → ℝ} (hg : ∀ i, 0 ≤ g i) :
    lin g (lift side) * (8*second g-wSum g^2) ≤ 2*wSum g*radii g := by
  let a := fun i j k => (lhsN i j k : ℝ)
  let b := fun i j k => (rhsN i j k : ℝ)
  have he : ∀ i j k, cyclic a i j k ≤ cyclic b i j k := by
    intro i j k
    simp only [cyclic,a,b]
    exact_mod_cast checked i j k
  have hi := average_cubic hg he
  have h₁ : cub g a = 8 * (lin g (lift side) * second g) := by
    rw [second,← tri_product]
    simp only [cub,a,lhsN,lift,Nat.cast_mul,Nat.cast_ofNat,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : cub g b = 2*(wSum g*radii g) + lin g (lift side) * wSum g^2 := by
    have id₁ (x : Fin 8 → ℕ) :
        cub g (fun i j k => lift weight i * (lift x j * lift x k)) =
        wSum g * lin g (lift x)^2 := by
      rw [tri_product,pair_product,pow_two];rfl
    have id₂ :
        cub g (fun i j k => lift side i * (lift weight j * lift weight k)) =
        lin g (lift side) * wSum g^2 := by
      rw [tri_product,pair_product,pow_two];rfl
    rw [radii,mul_add,← id₁,← id₁,← id₂]
    simp only [cub,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [b,rhsN,bothN,lift,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [h₁,h₂] at hi
  linarith only [hi]

#print axioms average_cubic
#print axioms checked
#print axioms cubic_layer
end Qutrit.Ranges
