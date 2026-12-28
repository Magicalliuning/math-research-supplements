import Mathlib

namespace E86Suffix
open Finset

-- x,y,z are the mismatch probabilities for ab,bc,ac.
theorem flip_triangle (x y z : ℝ) (h : z ≤ x + y)
    (h' : x ≤ y + z) (h'' : y ≤ x + z) (h3 : x+y+z ≤ 2) :
    min z (1-z) ≤ min x (1-x) + min y (1-y) := by
  by_cases hx : x ≤ 1-x
  · rw [min_eq_left hx]
    by_cases hy : y ≤ 1-y
    · rw [min_eq_left hy]
      exact le_trans (min_le_left _ _) h
    · rw [min_eq_right (le_of_not_ge hy)]
      exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right (le_of_not_ge hx)]
    by_cases hy : y ≤ 1-y
    · rw [min_eq_left hy]
      exact le_trans (min_le_right _ _) (by linarith)
    · rw [min_eq_right (le_of_not_ge hy)]
      exact le_trans (min_le_left _ _) (by linarith)

theorem triple_disagree (a b c : Bool) :
    (if a = b then 0 else 1) + (if b = c then 0 else 1) +
      (if a = c then 0 else 1) ≤ (2:ℕ) := by
  revert a b c
  decide

theorem gap_zero (x : ℝ) (h : 3*x ≤ 2) (h' : min x (1-x)=0) : x=0 := by
  rcases le_total x (1-x) with h₁ | h₁
  · rwa [min_eq_left h₁] at h'
  · rw [min_eq_right h₁] at h'
    linarith

theorem two_point (c u₀ u₁ v₀ v₁ : ℝ) :
    (c*(u₀+v₀-1) + c*(u₁+v₁-1))/2 -
    (-c*(u₀-v₀) + c*(u₁-v₁))/2 = c*(u₀+v₁-1) := by ring

theorem face_cost (c b u v : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hu : u ≤ 1) (hv : v ≤ 1) (hu' : 0 ≤ u) (hv' : 0 ≤ v) :
    c*(u+v-1) ≤ b*u*v := by
  have h₁ := mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
  have h₂ := mul_nonneg (sub_nonneg.mpr hcb) (mul_nonneg hu' hv')
  linarith

theorem cancelled_cross {ι : Type*} (s : Finset ι) (f : ι → ι) (a : ι → ℝ)
    (hs : ∀ i ∈ s, f i ∈ s) (hf : ∀ i ∈ s, f (f i)=i)
    (ha : ∀ i ∈ s, a (f i) = -a i) : ∑ i ∈ s, a i = 0 := by
  have he : ∑ i ∈ s, a i = ∑ i ∈ s, -a i := by
    symm
    refine sum_bij (fun i _ => f i) hs ?_ ?_ ?_
    · intro i hi j hj hij
      exact (hf i hi).symm.trans ((congrArg f hij).trans (hf j hj))
    · intro j hj
      exact ⟨f j,hs j hj,hf j hj⟩
    · intro i hi
      exact (ha i hi).symm
  rw [Finset.sum_neg_distrib] at he
  linarith

theorem martingale_budget {ι : Type*} (s : Finset ι)
    (X : ℕ → ι → ℝ) (L : ℝ) (n : ℕ)
    (h : ∀ j < n, ∑ w ∈ s, ((∑ i ∈ range j, X i w) * X j w) = 0)
    (hl : ∀ w ∈ s, ∑ i ∈ range n, (X i w)^2 ≤ L) :
    ∑ w ∈ s, (∑ i ∈ range n, X i w)^2 ≤ s.card * L := by
  have ident : ∀ j ≤ n, ∑ w ∈ s, (∑ i ∈ range j, X i w)^2 =
      ∑ w ∈ s, ∑ i ∈ range j, (X i w)^2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hx := h j hj
      have hi := ih (Nat.le_of_succ_le hj)
      simp_rw [sum_range_succ, add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      rw [hx,hi]
      ring
  rw [ident n le_rfl]
  exact (sum_le_sum hl).trans (by simp)

theorem stop_cost (b z c : ℝ) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (hc : z=1 ∧ c=0 ∨ c=max b 0) :
    (1-z)*b ≤ c := by
  rcases hc with ⟨rfl,rfl⟩ | rfl
  · simp
  · by_cases h : 0 ≤ b
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz') (le_of_not_ge h)

theorem price_gap (δ bad score : ℝ) (hd : 0 < δ) (hb : bad ≤ δ/8)
    (hu : score ≤ δ + bad) (hl : 2*δ - δ/4 ≤ score) : False := by linarith

theorem geo_pairs (m : ℕ) :
    ∑ s ∈ range m, ((1:ℝ)/4)^(s+1) = (1-(1/4:ℝ)^m)/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ _ m]
    ring

theorem split_noise (r q : ℝ) (hr : r ≤ 1/3) (hq : (1-r)/2 ≤ q) :
    1/3 ≤ q := by linarith

theorem after_before (e : Bool → Bool → ℝ)
    (h : ∀ i j, e i j = if i=j then 0 else 1/2) :
    ((min (e false false) (e false true) + min (e true false) (e true true))/2 = 0) ∧
    (min ((e false false + e true false)/2)
      ((e false true + e true true)/2) = 1/4) := by
  norm_num [h]

end E86Suffix

#print axioms E86Suffix.flip_triangle
#print axioms E86Suffix.triple_disagree
#print axioms E86Suffix.gap_zero
#print axioms E86Suffix.two_point
#print axioms E86Suffix.face_cost
#print axioms E86Suffix.cancelled_cross
#print axioms E86Suffix.martingale_budget
#print axioms E86Suffix.stop_cost
#print axioms E86Suffix.price_gap
#print axioms E86Suffix.geo_pairs
#print axioms E86Suffix.split_noise
#print axioms E86Suffix.after_before
