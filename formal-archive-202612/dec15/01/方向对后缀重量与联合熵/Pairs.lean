import Mathlib

namespace E86Pairs
open Finset

theorem projection_energy {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ)
    (hm : (∑ i, w i * (X i * Y i)) = ∑ i, w i * (Y i)^2) :
    (∑ i, w i * (X i-Y i)^2) =
    (∑ i, w i * (X i)^2) - ∑ i, w i * (Y i)^2 := by
  have h : (∑ i, w i * (X i-Y i)^2) =
      (∑ i, w i * (X i)^2) - 2*(∑ i, w i * (X i * Y i)) +
      ∑ i, w i * (Y i)^2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, hm]
  ring

theorem bin_gap (a b c η : ℝ) (h₁ : b-a ≤ η) (h₂ : c-b ≤ η) :
    c-a ≤ 2*η := by linarith

theorem forced_change (a b c d α β : ℝ) (hα : 0 ≤ α)
    (h₁ : 1+2*α < a+b) (h₂ : c+d ≤ 1+β) (h₃ : β ≤ α) :
    α^2 < 2*((a-c)^2+(b-d)^2) := by
  have hs : α < a+b-c-d := by linarith
  have h := mul_pos (sub_pos.mpr hs) (show 0 < a+b-c-d+α by linarith)
  nlinarith [sq_nonneg ((a-c)-(b-d))]

theorem exceptional_mass (α η prob energy : ℝ) (hα : 0 < α)
    (h : prob*α^2 ≤ 2*energy) (h' : energy ≤ 4*η) :
    prob ≤ 8*η/α^2 := by
  rw [le_div_iff₀ (by positivity : 0 < α^2)]
  linarith

theorem two_point_fee (u₀ u₁ v₀ v₁ c β : ℝ)
    (h : c*(u₀+v₁-1) ≤ β) :
    c*(u₀+v₀-1)+c*(u₁+v₁-1) ≤ -c*(u₀-v₀)+c*(u₁-v₁)+2*β := by
  linarith

theorem tail_fee (a b z α : ℝ) (hz : z ≤ 1) (hz' : 0 ≤ z) (ha : 0 ≤ α)
    (h : a+b ≤ 1+2*α) : (1-z)*(a+b-1) ≤ 2*α := by
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz)]

theorem fees_disjoint (u v α : ℝ) (hv : 0 ≤ v) (ha : 0 < α) (hb : α ≤ 1) :
    u/α+v ≤ (u+v)/α := by
  rw [add_div]
  exact add_le_add le_rfl ((le_div_iff₀ ha).mpr (mul_le_of_le_one_right hv hb))

theorem layer_zero (d t : ℕ) :
    d.choose t * (d+1) = (d+1).choose t * (d+1-t) :=
  Nat.choose_mul_succ_eq d t

theorem layer_one (d t : ℕ) :
    d.choose (t+1) * (d+1) * (t+1) =
      (d+1).choose t * (d+1-t) * (d-t) := by
  calc
    _ = d.choose (t+1) * (t+1) * (d+1) := by ring
    _ = d.choose t * (d-t) * (d+1) := by rw [Nat.choose_succ_right_eq]
    _ = d.choose t * (d+1) * (d-t) := by ring
    _ = _ := by rw [layer_zero]

theorem ratio (a b A B s t u v : ℝ)
    (ha : a * t = A * s) (hb : b * v = B * u)
    (hA : A ≠ 0) (hb' : b ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) :
    (a/b)/(A/B) = (s/t)*(v/u) := by
  field_simp
  linear_combination B * u * ha - A * s * hb

theorem overlap_loss (r p : ℝ) (hp : 0 ≤ p) :
    p - min p (p*r) = p*max (1-r) 0 := by
  rcases le_total r 1 with hr|hr
  · rw [min_eq_right (mul_le_of_le_one_right hp hr), max_eq_left (sub_nonneg.mpr hr)]
    ring
  · rw [min_eq_left (le_mul_of_one_le_right hp hr), max_eq_right (sub_nonpos.mpr hr)]
    ring

theorem period_after {M : Type*} [Monoid M] (x : M) (b p : ℕ)
    (h : x^(b+p) = x^b) (n : ℕ) (hn : b ≤ n) :
    x^(n+p) = x^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show b+k+p = b+p+k by omega, pow_add x (b+p) k, h, ← pow_add]

theorem keep_residue {M : Type*} [Monoid M] (x : M) (b p : ℕ)
    (h : x^(b+p) = x^b) (n r : ℕ) (hn : b ≤ n) :
    x^(n+r) = x^(n+r%p) := by
  have aux (k : ℕ) : x^(n+r%p+p*k) = x^(n+r%p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period_after _ _ _ h _ (by omega)).trans ih
  have he : n+r%p+p*(r/p) = n+r := by
    rw [Nat.add_assoc, Nat.mod_add_div]
  exact he ▸ aux (r/p)

theorem half_mixture (n k : ℕ) :
    n.choose k + n.choose (k+1) = (n+1).choose (k+1) :=
  (Nat.choose_succ_succ' n k).symm

end E86Pairs

#print axioms E86Pairs.projection_energy
#print axioms E86Pairs.bin_gap
#print axioms E86Pairs.forced_change
#print axioms E86Pairs.exceptional_mass
#print axioms E86Pairs.two_point_fee
#print axioms E86Pairs.tail_fee
#print axioms E86Pairs.fees_disjoint
#print axioms E86Pairs.layer_zero
#print axioms E86Pairs.layer_one
#print axioms E86Pairs.ratio
#print axioms E86Pairs.overlap_loss
#print axioms E86Pairs.period_after
#print axioms E86Pairs.keep_residue
#print axioms E86Pairs.half_mixture
