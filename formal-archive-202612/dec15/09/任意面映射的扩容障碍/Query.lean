import Mathlib.Tactic
namespace Erdos564FaceMap
open Finset

theorem deficit {V : Type*} (K : Finset V) (a : V → ℝ) (D : ℝ)
    (h : ∀ i ∈ K, a i ≤ D) :
    ∑ i ∈ K, a i * (D - a i) ≤ D * ((K.card : ℝ)*D - ∑ i ∈ K, a i) := by
  calc
    _ ≤ ∑ i ∈ K, D * (D - a i) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (h i hi) (sub_nonneg.mpr (h i hi))
    _ = _ := by rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]

theorem no_heavy_common {V : Type*} (S : Finset V) (p : V → ℝ) (q : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ q) :
    ∑ i ∈ S, p i ^ 2 ≤ q * ∑ i ∈ S, p i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := hp i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right hb ha

/-- Quantify the deficit when no member of the face carries a given
label, and only a single member may have a large conditional frequency. -/
theorem star_defect {V : Type*} [DecidableEq V] (S : Finset V)
    (p : V → ℝ) (x : V) (hx : x ∈ S)
    (d v eps b : ℝ) (hb : 0 ≤ b)
    (hm : p x ≤ 1 - eps) (ho : ∀ y ∈ S, y ≠ x → p y ≤ b)
    (hs : S.card * b ≤ eps / 4) (hv : v ≤ eps / 4)
    (hd : d ≤ v + ∑ y ∈ S, p y) : eps / 2 ≤ 1 - d := by
  have H : ∑ y ∈ S.erase x, p y ≤ ∑ _y ∈ S.erase x, b := by
    apply sum_le_sum
    intro y hy
    exact ho y (mem_erase.mp hy).2 (mem_erase.mp hy).1
  rw [sum_const, nsmul_eq_mul] at H
  have H' := H.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset x S))) hb)
  rw [← add_sum_erase S p hx] at hd
  linarith

theorem recover {U V : Type*} [DecidableEq V]
    (E : Finset U) (F : Finset V) (g : U → V) (h : E.card = F.card)
    (cover : ∀ v ∈ F, ∃ x ∈ E, g x = v) : F = E.image g := by
  apply eq_of_subset_of_card_le
  · intro v hv
    exact mem_image.mpr (cover v hv)
  · exact card_image_le.trans h.le

theorem paired_likelihood {I : Type*} (S : Finset I) (p q : I → ℝ)
    (L : ℝ) (h : ∀ i ∈ S, p i ≤ L * q i) (hp : 1 / 2 ≤ ∑ i ∈ S, p i) :
    1 / 2 ≤ L * ∑ i ∈ S, q i := by
  rw [mul_sum]
  exact hp.trans (sum_le_sum h)

theorem gap (k t B : ℕ) (hk : 1 ≤ k) (ht : k ≤ t) (h : t ≤ k+B) :
    t.choose 3 ≤ (k-1).choose 3 + (B+1)*(t-1).choose 2 := by
  have aux : ∀ s : ℕ, k-1 ≤ s → s ≤ t →
      s.choose 3 ≤ (k-1).choose 3 + (s-(k-1))*(t-1).choose 2 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      intro hst
      have step := Nat.choose_le_choose 2 (by omega : s ≤ t-1)
      rw [Nat.choose_succ_succ, show s+1-(k-1) = s-(k-1)+1 by omega, Nat.add_mul, one_mul]
      have := ih (by omega)
      change s.choose 2 + s.choose 3 ≤ _
      omega
  exact (aux t (by omega) le_rfl).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

theorem reserve (T K F D B : ℕ) (hT : T ≤ K + (B+1)*D)
    (hF : F + (B+3)*D ≤ T) : F + 2*D ≤ K := by
  rw [Nat.add_mul] at hT hF
  omega

theorem glue (p q k : ℕ) (hp : p+2 ≤ k) (hq : q+2 ≤ k)
    (cross : 2 ≤ p → 2 ≤ q → False) : p+q < k := by
  by_cases h : 2 ≤ p
  · have hq' : ¬ 2 ≤ q := cross h
    omega
  · omega

#print axioms deficit
#print axioms no_heavy_common
#print axioms star_defect
#print axioms recover
#print axioms paired_likelihood
#print axioms gap
#print axioms reserve
#print axioms glue
end Erdos564FaceMap
