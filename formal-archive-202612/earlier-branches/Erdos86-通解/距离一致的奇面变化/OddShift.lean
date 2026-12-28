import Mathlib.Tactic

/- Local algebra and the finite pivot sum. The full cube theorem is in the note. -/
namespace E86OddShift
open Finset
noncomputable section

theorem hot_pair (r e o q u w b c : ℝ)
    (corr : r = e-o) (odd : q = u+w) (balance : b+c = u-w-2*e)
    (nonneg : 0 ≤ o ∧ 0 ≤ w) (cool : e+q ≤ 1) (hot : 0 ≤ b+c) :
    r ≤ q/2 ∧ r ≤ 1-q := by constructor <;> linarith [nonneg.1, nonneg.2]

theorem triple (b r u a single : ℝ) (h : b + r = u-2*a-single)
    (ha : 0 ≤ a) (hs : 0 ≤ single) : b+r ≤ u := by linarith

theorem mass_error (u : ℝ) (h : 0 ≤ u ∧ u ≤ 1) :
    min u (1-u) ≤ 2*u*(1-u) := by
  rcases le_total u (1-u) with a|a
  · rw [min_eq_left a]
    nlinarith [mul_le_mul_of_nonneg_left a h.1]
  · rw [min_eq_right a]
    nlinarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr h.2)]

theorem pair_flip_gap (m a : ℝ) (h : 1 ≤ a) (k : a ≤ m-1) :
    2*(m-1) ≤ 2*a*(m-a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem spectrum {X : Type*} [Fintype X] (w rate : X → ℝ) (N : ℝ)
    (nw : ∀ i, 0 ≤ w i) (gap : ∀ i, 2 ≤ N*rate i) :
    2 * ∑ i, w i ≤ N * ∑ i, rate i * w i := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gap i) (nw i)

theorem nearest (d residual N D : ℝ) (h : 2*d ≤ residual)
    (p : 2*residual ≤ N*D) : 4*d ≤ N*D := by linarith

theorem three_faces (a b c u v w : ℤ) (ha : a = u) (hb : b = v)
    (hc : c = w) (cocycle : a*b*c = 1) : u*v*w = 1 := by
  rwa [← ha, ← hb, ← hc]

theorem pivot_pair (r dij dip djp : ℝ) (a b c : ℤ)
    (cost : 0 ≤ dij ∧ 0 ≤ dip ∧ 0 ≤ djp)
    (labels : a = 1 ∨ a = -1) (labelb : b = 1 ∨ b = -1)
    (cheap : a = 1 → r ≤ dij) (bound : r ≤ 1)
    (wrong : a*b*c ≠ 1 → 1 ≤ 2*(dij+dip+djp)) :
    (if b=c then r else 0) ≤ 3*dij+2*dip+2*djp := by
  rcases cost with ⟨x,y,z⟩
  split_ifs with h
  · rcases labels with e|e
    · linarith [cheap e]
    · have ne : a*b*c ≠ 1 := by
        subst c
        rcases labelb with m|m <;> norm_num [e,m]
      linarith [wrong ne]
  · linarith

/-- An ordered sum over the same-color off-diagonal correlations. Put zero
    on the diagonal of r, and choose a pivot in a column of at most mean cost. -/
theorem pivot_sum {I : Type*} [Fintype I] (r d : I → I → ℝ) (p : I)
    (rp : ∀ i j, r i j ≤ 3*d i j + 2*d i p + 2*d j p)
    (hp : (Fintype.card I : ℝ) * (∑ i, d i p) ≤ ∑ i, ∑ j, d i j) :
    ∑ i, ∑ j, r i j ≤ 7 * ∑ i, ∑ j, d i j := by
  calc
    _ ≤ ∑ i, ∑ j, (3*d i j + 2*d i p + 2*d j p) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => rp i j
    _ = 3*(∑ i, ∑ j, d i j) + 4*(Fintype.card I : ℝ)*(∑ i, d i p) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith

theorem two_groups (x y r s m a b : ℝ)
    (one : x^2 ≤ a+r) (two : y^2 ≤ b+s) (size : a+b ≤ m) :
    (x+y)^2 ≤ 2*m+2*(r+s) := by nlinarith [sq_nonneg (x-y)]

theorem face_bound (b m r d D : ℝ) (gram : b^2 ≤ 2*m+2*r)
    (pivot : r ≤ 7*d) (err : 4*d ≤ m*(m-1)*(m-2)*D) :
    2*b^2 ≤ 4*m+7*m*(m-1)*(m-2)*D := by linarith

theorem scale (t m D : ℝ) (hm : 0 < m) (hd : 0 ≤ D)
    (big : 4 ≤ m*t^2) (small : m*t^2 ≤ 5)
    (bound : 2*m*t^2 ≤ 4 + 7*m^2*D) : t^4 ≤ 35*D := by
  have h : m*t^2 ≤ 7*m^2*D := by linarith
  have j : t^2 ≤ 7*m*D := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  have k := mul_le_mul_of_nonneg_right j (sq_nonneg t)
  have l := mul_le_mul_of_nonneg_right small hd
  linarith

theorem bridge (x y z : Bool) (h : x ≠ y) : x ≠ z ∨ y ≠ z := by
  by_cases e : x = z
  · exact .inr fun f => h (e.trans f.symm)
  · exact .inl e

theorem pair_witness (i j : ℤ) (h : i+j > 0) (a : i ≤ 1) (b : j ≤ 1) :
    (i = 1 ∧ 0 ≤ j) ∨ (j = 1 ∧ 0 ≤ i) := by omega

theorem alignment (m x s : ℝ) (h : s ≤ m) (p : 0 ≤ s) (bad : x < s^2/2) :
    s^2/2 < m^2-x := by nlinarith

theorem increment (u v c w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (h : c < w*u+(1-w)*v) : c < u ∨ c < v := by
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn.1 hw.1,
    mul_le_mul_of_nonneg_left hn.2 (sub_nonneg.mpr hw.2)]

theorem common_pairs (D g l b : ℝ) (h : l ≤ D) (guard : D ≤ g + l/2 + b)
    (few : b ≤ l/4) : l/4 ≤ g := by linarith

theorem dilution (D2 Dr d a l : ℝ) (q : l/2 ≤ d)
    (outside : a^2/4*d ≤ D2) (route : D2 ≤ 2*Dr) :
    l*a^2/16 ≤ Dr := by
  linarith [mul_le_mul_of_nonneg_right q (sq_nonneg a)]

end
end E86OddShift

#print axioms E86OddShift.hot_pair
#print axioms E86OddShift.triple
#print axioms E86OddShift.mass_error
#print axioms E86OddShift.pair_flip_gap
#print axioms E86OddShift.spectrum
#print axioms E86OddShift.nearest
#print axioms E86OddShift.three_faces
#print axioms E86OddShift.pivot_pair
#print axioms E86OddShift.pivot_sum
#print axioms E86OddShift.two_groups
#print axioms E86OddShift.face_bound
#print axioms E86OddShift.scale
#print axioms E86OddShift.bridge
#print axioms E86OddShift.pair_witness
#print axioms E86OddShift.alignment
#print axioms E86OddShift.increment
#print axioms E86OddShift.common_pairs
#print axioms E86OddShift.dilution
